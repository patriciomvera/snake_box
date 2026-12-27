import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 127556503011396) (lf 57349)) (node (lf 128104447402121) (lf 1144037459983581280) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 963880284305670208) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 891820487486259268) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 122891) (lf 3408255) (lf 990899678751719492) (lf 122891)) (node (lf 11216124826914795126824) (lf 8486258964412544385052) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1108007568553951430) (lf 1144050653250650224) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 8191147079233580695564) (lf 2023651) (lf 2023651))) (node (node (lf 14429642887) (lf 878296496611885096) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 7822194193255813709854) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664186910) (lf 999897533902471194) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 70926889492573) (lf 9530507278) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362313753) (lf 1026922978950807610) (lf 4362313753) (lf 4362313753)) (node (lf 4228341791) (lf 9150368781461153497132) (lf 4228341791) (lf 4228341791)) (node (lf 128108474179749) (lf 693631317556019212) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 8781532969282489057306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3342685) (lf 129757271130206) (lf 1335431)) (node (lf 33538393350181) (lf 136348770959472) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794187) (lf 1035933474928508992) (lf 1794187) (lf 1794187)) (node (lf 138554371768492) (lf 1071977666720940124) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9961593105864873598986) (lf 1116976279800709144) (lf 8707863110767084290118) (lf 9961593105864873598986)) (node (lf 417827) (lf 8264952078723155656732) (lf 417827) (lf 417827)) (node (lf 1549291054145634328) (lf 120955406614579) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566549) (lf 882782501369053196) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539877081226) (lf 783720902490964012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 109961766895646) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 14764703795) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703836) (lf 8117459183229922230286) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894308389) (lf 105562445316160) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592305) (lf 864785693971841068) (lf 4362592305) (lf 4362592305)) (node (lf 128108608643271) (lf 990869992474640398) (lf 128108608643271) (lf 128108608643271)) (node (lf 3277089) (lf 8707908122574102265882) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155205) (lf 3309929) (lf 8117459201921619902512) (lf 1155205)) (node (lf 103915460010125) (lf 7895918115857467949080) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1035953272043389028) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 6493947545257412608012) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1728659) (lf 1008892087766876188) (lf 8781713150650979549278) (lf 1728659)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 12013633548) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 8707908114877520871436) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186381) (lf 107213927350316) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570810925) (lf 774711502401011752) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 1112516663121346608) (lf 1859683) (lf 1859683)) (node (lf 9408965512754617893054) (lf 8781713106670514438158) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 126457260105830) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 9150548925446248644652) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 792723703497883684) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391797) (lf 8781442902787499622436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 8781532987974186729532) (lf 13355901063)) (node (lf 855780697969049742) (lf 9150593950447406153752) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241820741) (lf 1144030862041284692) (lf 6241820741) (lf 6241820741)) (node (lf 70926084186217) (lf 8707601870102859120652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295670941) (lf 810734803673841694) (lf 14295670941) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 9298185919634883772444) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709890928797) (lf 882803942785318926) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056315) (lf 6493992582353198022670) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 1135002772938129454) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 7896161319033439420456) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 990900781685899334) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 8117360110635189665818) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745419427) (lf 1135023667417153620) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 15838806124) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3350935) (lf 107763951239216) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 120959567364166) (lf 548871)) (node (lf 128105521160357) (lf 125353654616164) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012041) (lf 1144024269400817728) (lf 15638012041) (lf 15638012041)) (node (lf 13429734148749317144620) (lf 1062957273326649412) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1269899) (lf 711652313336627224) (lf 999906878006476868) (lf 1269899)) (node (lf 106114751783085) (lf 6641602571436743295004) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 98415687041036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 7231970430594467725324) (lf 2056403) (lf 2056403))) (node (node (lf 12416393353) (lf 878307491728326696) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091634) (lf 774706004842872862) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123710025195679) (lf 11006271524) (lf 123710025195679) (lf 123710025195679)) (node (lf 68726792364093) (lf 8191147080333092323342) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297071879068287000) (lf 1144021520219095098) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 134705543946405) (lf 846753704886894604) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 8560181047596826542106) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3277151) (lf 130857453863016) (lf 1597579)) (node (lf 59927477755949) (lf 139647305891952) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574823) (lf 1071978766232567902) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7600842271574514024582) (lf 1143997877564981272) (lf 8781713137456840015942) (lf 7600842271574514024582)) (node (lf 1466531) (lf 7822257242551085383708) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 122057804283998) (lf 6241869907) (lf 6241869907)) (node (lf 7852433461) (lf 8707754992490189996044) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241361947) (lf 837764098019508268) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504349) (lf 8412724190796216795166) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 16577790056) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 891790800135438350) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88255274414894044026257412) (lf 1135012668542779456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 954873083708735532) (lf 4362543153) (lf 4362543153)) (node (lf 131407143526599) (lf 738675010411200538) (lf 131407143526599) (lf 131407143526599)) (node (lf 3309861) (lf 96768029491236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3309933) (lf 8781541988576371720240) (lf 1613957)) (node (lf 846773498580074636) (lf 7084324427007554584600) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695945) (lf 126457259884646) (lf 1695945) (lf 1695945)) (node (lf 1144045712696983758) (lf 8117261023746805940236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12147957907) (lf 85771236016156) (lf 12147957907) (lf 12147957907)) (node (lf 1515687) (lf 109961632677916) (lf 1515687) (lf 1515687)) (node (lf 68725718605909) (lf 891811141905858572) (lf 68725718605909) (lf 68725718605909)) (node (lf 2089207) (lf 1062926486464200716) (lf 2089207) (lf 2089207))) (node (node (lf 14832345229) (lf 1144021519279570988) (lf 14832345229) (lf 14832345229)) (node (lf 95509714830349899919622172) (lf 8264925063722461151272) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789603) (lf 990895284127760444) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 7231862351899992031258) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412490009117514285188) (lf 136352865214584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9150611975841031946284) (lf 1613893) (lf 1613893)) (node (lf 66527500738601) (lf 990882087102545956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522869) (lf 7305793448880598712356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490004103) (lf 3449251) (lf 8560280145480326545468) (lf 13490004103)) (node (lf 1450033) (lf 900806797361922076) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 1035945569556414550) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279995991999184944) (lf 103363488743436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 954862087250788484) (lf 109961767116830) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639541) (lf 1134992876326748188) (lf 8120639541) (lf 8120639541)) (node (lf 1008927827197329564) (lf 1112511163281424398) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17114833147) (lf 8707601871202370748430) (lf 17114833147) (lf 17114833147))) (node (node (lf 855771350710796430) (lf 109963243511860) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971885) (lf 9150548923247225389096) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304034852) (lf 135802974634054) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926084087873) (lf 8781442897289941483546) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15503515783) (lf 117660831318102) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 954858786031042606) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020815994978472) (lf 891809492369981488) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3522881) (lf 129754184122416) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 130855172161606) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 1135032459752079460) (lf 128105521160329) (lf 128105521160329)) (node (lf 12175328519692063621130) (lf 9371900858127027437632) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104127639781) (lf 999907978054975558) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1206988891270258698) (lf 109964250251288) (lf 8781713136357328388164) (lf 1206988891270258698)) (node (lf 12953460911) (lf 8264916049926136627228) (lf 12953460911) (lf 12953460911)) (node (lf 8120967255) (lf 1466504) (lf 8120967255) (lf 8120967255)) (node (lf 1728691) (lf 8707709956493916209164) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 1026913083346157608) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138001394393243) (lf 8264925058224903012382) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862863) (lf 11811577904) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852675792886373586534460) (lf 8560136005003482988558) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11208532131) (lf 954870336271843392) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 8264979109117012951084) (lf 17114341567) (lf 17114341567)) (node (lf 9003056068993060733092) (lf 999876092217769996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 8191345245313766752282) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 8707709976285125509168) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1144050654123114616) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 1144030867007455316) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 127552476676200) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1450127) (lf 774704907143184412) (lf 999920072146010204) (lf 1450127)) (node (lf 11363716799950966136882) (lf 9297996768450533867548) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255135771) (lf 130853897306222) (lf 8255135771) (lf 8255135771)) (node (lf 16712114357) (lf 8560280119092047478796) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093878285) (lf 109962706640940) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 9298194927933650157598) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 15973376110) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 990869991937769486) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413499043) (lf 116561655455828) (lf 99517413499043) (lf 99517413499043)) (node (lf 869299194305118384) (lf 1144024268058640428) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076843046387410583718) (lf 882790198487318554) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 127554355527716) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3309935) (lf 8781641067768174051376) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 8265006119719660945432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 138551887888496) (lf 1728595) (lf 1728595)) (node (lf 1144045712428351662) (lf 8781343810401557757964) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14295670931) (lf 1116978477548462108) (lf 14295670931) (lf 14295670931)) (node (lf 1466535) (lf 9150539909450900865052) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 1071955127001006092) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8121131113) (lf 6936669404126758780942) (lf 8121131113) (lf 8121131113))) (node (node (lf 1302559) (lf 109964250431534) (lf 1302559) (lf 1302559)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 8634112179769926238370) (lf 999906881429028932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743073) (lf 107762474844186) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1368103) (lf 139651400097918) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1135001672419770412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608659657) (lf 90169081331748) (lf 128108608659657) (lf 128108608659657)) (node (lf 3473719) (lf 8781532974780047196196) (lf 3473719) (lf 3473719)))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 8191246189211708604484) (lf 92919001325701)) (node (lf 35737416622121) (lf 9150296715071022415900) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 1144037459111051360) (lf 16443416773) (lf 16443416773)) (node (lf 1007699) (lf 122055186694156) (lf 1007699) (lf 1007699))) (node (node (lf 10268893331) (lf 1026907585788018718) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 6641584558137745408030) (lf 8120639513) (lf 8120639513)) (node (lf 1826911) (lf 1112519959374577678) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 103363622961166) (lf 17114816747) (lf 17114816747))) (node (node (lf 999903581552427150) (lf 1026919680415924276) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697964) (lf 9150611973642008690728) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 130307497681093) (lf 1071977669606621276) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162371) (lf 8560136011600552755226) (lf 3162371) (lf 3162371))) (node (node (lf 57728186064937) (lf 1026943869671735392) (lf 57728186064937) (lf 57728186064937)) (node (lf 7896134315035445444742) (lf 9298023803242437673012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726115) (lf 1062946278210371632) (lf 15906726115) (lf 15906726115)) (node (lf 3227973) (lf 108864268189756) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 129757136912476) (lf 1335429)) (node (lf 8560118005452542083208) (lf 126456924340326) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1695883) (lf 9150593972437638709312) (lf 1695883) (lf 1695883)) (node (lf 138554371817700) (lf 108860779003974) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 1008889888743620632) (lf 8707854103567829532742) (lf 1171471)) (node (lf 12953460905) (lf 8264925057125391384604) (lf 12953460905) (lf 12953460905)) (node (lf 6510256153) (lf 107764153122884) (lf 6510256153) (lf 6510256153)) (node (lf 8121131109) (lf 8191237151226128269324) (lf 8121131109) (lf 8121131109))) (node (node (lf 6862900449933387776138) (lf 107213658914856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126003273486450842) (lf 8265006123018195828766) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699612319) (lf 12617932860) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527069) (lf 8560172033800502018062) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371783753541599313964) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 76974941798412) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277083) (lf 8560289133987883630618) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 8560172052492199690288) (lf 9463472261)) (node (lf 103915728511141) (lf 5829873772398985314328) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695887) (lf 1144031966519083094) (lf 1695887) (lf 1695887)) (node (lf 110620845065368920025317422) (lf 6493893502061884063756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96766553849992) (lf 864776899690758172) (lf 8781713149551467921500) (lf 96766553849992)) (node (lf 12416622757) (lf 8265006121918684200988) (lf 12416622757) (lf 12416622757)) (node (lf 14832853147) (lf 9127854199) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 8560289126291302236172) (lf 16443547861) (lf 16443547861))) (node (node (lf 10478164998020038606860) (lf 1026915282369413164) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 6862963506918730334248) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838173) (lf 1112496871911751728) (lf 8657838173) (lf 8657838173)) (node (lf 1148555360443678942) (lf 999877191192526862) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 125905692598437) (lf 123158725222496) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624272048) (lf 9298113870836938735660) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129454243941) (lf 1062934183582466074) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 7305703376888051138596) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 8781713125362212110384) (lf 13355786375)) (node (lf 131403519221927) (lf 8265096191712208519192) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 7231862344203410636812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147957893) (lf 1144000076588236828) (lf 12147957893) (lf 12147957893)) (node (lf 2023615) (lf 9150593952646429409308) (lf 2023615) (lf 2023615)) (node (lf 123709890977949) (lf 806229005224329230) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 8559982882616152113166) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596047) (lf 95666840666158) (lf 6375596047) (lf 6375596047)) (node (lf 139100906021037) (lf 1035937876733116456) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971973) (lf 1112519962998456388) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 130852219371546) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 11342766243) (lf 1026937272601968724) (lf 11342766243) (lf 11342766243)) (node (lf 954873085387358340) (lf 9372080991117006307372) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608430249) (lf 13288669254) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473723) (lf 999889285820432420) (lf 3473723) (lf 3473723)))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 8191345268403510935620) (lf 110512261243017)) (node (lf 62125695672361) (lf 6862945485923151052828) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976631495) (lf 9150621013826612281444) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 9396289548) (lf 2007267) (lf 2007267))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 756691606333358110) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938719) (lf 1112485875318915098) (lf 52232909938719) (lf 52232909938719)) (node (lf 16846119099) (lf 122055320911886) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509813789) (lf 1135014320561684532) (lf 6509813789) (lf 6509813789)) (node (lf 4362592315) (lf 7084333445201925619756) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132933) (lf 1112516666208354398) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 8117450182627737239578) (lf 3547567) (lf 3547567))) (node (node (lf 92919941079177) (lf 1117015862219309152) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9298023806540972556346) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764565946594) (lf 990895281242079292) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162439) (lf 12617515068) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 129755526299716) (lf 155653)) (node (lf 101716705222821) (lf 1144037463741677664) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638012101) (lf 109964048597056) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 990899679288590404) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 221195) (lf 3441023) (lf 8560289157077627813956) (lf 221195)) (node (lf 11216124835161333678124) (lf 756690506821730332) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1108007568553951382) (lf 1144052852273938544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 8560081960708442816524) (lf 2023635) (lf 2023635))) (node (node (lf 7895918115861830975622) (lf 783718703467708456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 7895981169550786134046) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 1062934181702950938) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 7231916388498450808846) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6509797401) (lf 107214866874426) (lf 6509797401) (lf 6509797401)) (node (lf 8523341883) (lf 6862999537914772619308) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079493) (lf 738667313829806092) (lf 134706081079493) (lf 134706081079493)) (node (lf 3260685) (lf 882790197950447642) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3162463) (lf 130856782774366) (lf 1597575)) (node (lf 26941055082509) (lf 136352529055856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 1116998268758130752) (lf 1925259) (lf 1925259)) (node (lf 1957999) (lf 120955406909532) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 1116999920173121560) (lf 8781650087062056714310) (lf 11745222791)) (node (lf 417811) (lf 9297969746852769595420) (lf 417811) (lf 417811)) (node (lf 12691900407449786155032) (lf 120958292656220) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8389566517) (lf 8117459182130410602508) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 878297596391964716) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 1117002669354844190) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 16577691740) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1139548161054703804) (lf 8191246159524894654478) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528894341157) (lf 107215269527616) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575929) (lf 9150449846254446313516) (lf 4362575929) (lf 4362575929)) (node (lf 131407277777095) (lf 999877191729397774) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326241) (lf 8781713113267584204826) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 8191246178216592326704) (lf 11074117765)) (node (lf 130304812884133) (lf 8264852997332330070040) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972559) (lf 125357748256868) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485231) (lf 6936669403027247153164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403111059) (lf 1008913529384468508) (lf 1071978765695696990) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 9371810766343270563868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 16577036300) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 8781695091172493295628) (lf 974951) (lf 974951))) (node (node (lf 121506572230797) (lf 1116999921515298860) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570810909) (lf 9297933724652820332584) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 1112518862144634928) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841401) (lf 1062927585975828494) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125906229436549) (lf 13422911600) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 9298122878036193493036) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 846766899026427940) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424565) (lf 7231970443788607258660) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 882808889648119868) (lf 13356032135)) (node (lf 1071961176731410598) (lf 6346391615862070296604) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879364) (lf 9372081013107238862932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 62129722695729) (lf 8781388846397831544844) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 810733705035399300) (lf 837756401438113822) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1515577) (lf 1035913683719208988) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 1112496869630050318) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849851) (lf 7231862345302922264590) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592731) (lf 1135014320159031342) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472877) (lf 8265096200508301541416) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280644) (lf 990900777659367494) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926621089889) (lf 8191147086930162090010) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503515811) (lf 1008923973604081750) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854511682) (lf 864786793483468846) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1117020816129425576) (lf 15973023854) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3375425) (lf 108863462883376) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3260747) (lf 122059079008326) (lf 155659)) (node (lf 128104447385737) (lf 125357412712548) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 8265096213702441074752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314407980) (lf 1071964472581406788) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 864774700667502616) (lf 8707908145663846449220) (lf 1155085)) (node (lf 11879702701) (lf 6862963500321660567580) (lf 11879702701) (lf 11879702701)) (node (lf 6510272597) (lf 135799082385420) (lf 6510272597) (lf 6510272597)) (node (lf 2056371) (lf 7305757406889440149516) (lf 2056371) (lf 2056371))) (node (node (lf 101165338640520) (lf 109964250382376) (lf 101165338640520) (lf 101165338640520)) (node (lf 94905178124558541550665754) (lf 9150359766565317345310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162959) (lf 12013830180) (lf 123710025162959) (lf 123710025162959)) (node (lf 114852675792889672658419772) (lf 8560081961807954444302) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297089471254331416) (lf 109964048818240) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575611) (lf 7084387488397454164012) (lf 12953575611) (lf 12953575611)) (node (lf 9003074085041039229124) (lf 882782501905924108) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 8707755000186771390490) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3318163) (lf 15838740588) (lf 1335443)) (node (lf 59926672416781) (lf 139651063988336) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 62129856897071) (lf 122054918537310) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171597) (lf 711654512359882780) (lf 8560289170271767347292) (lf 1171597)) (node (lf 1466515) (lf 8264979100320919928860) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 127555362422888) (lf 8255152219) (lf 8255152219)) (node (lf 16980582645) (lf 8781541968785162420236) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 878304193461829676) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1008893185466564638) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338141) (lf 15839158380) (lf 6510338141) (lf 6510338141)) (node (lf 1139544861982818492) (lf 8560280120191559106574) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 95119098552483) (lf 1135014321366990912) (lf 95119098552483) (lf 95119098552483)) (node (lf 8657575985) (lf 1026930677746794540) (lf 8657575985) (lf 8657575985)) (node (lf 131407143297191) (lf 10335879194) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375401) (lf 107763145932836) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 8191345257408394657840) (lf 13221798021)) (node (lf 1062946280693858444) (lf 7822194189957278826520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843407) (lf 1117019164847833190) (lf 1843407) (lf 1843407)) (node (lf 1144045712696983726) (lf 8191048000041778364428) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295441555) (lf 107212853608476) (lf 14295441555) (lf 14295441555)) (node (lf 1515671) (lf 1117002669220626460) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 999897532962947084) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023655) (lf 1071933685718958092) (lf 2023655) (lf 2023655))) (node (node (lf 14832607389) (lf 864786795295408174) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899516968988) (lf 7084360464600666636328) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772475619) (lf 1044938479656304700) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 8707601877799440515098) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 8412526037914533249156) (lf 138551888011388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221260487139394) (lf 9298185928430976794668) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642281) (lf 999889286357303332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 8117450188125295378468) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92919001325703) (lf 3473785) (lf 8707854098070271393852) (lf 92919001325703)) (node (lf 26941189365801) (lf 7895918118056491204636) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007206597) (lf 1035951067114553440) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510992432) (lf 107761535320076) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 954862087519223940) (lf 954849991749959710) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362543145) (lf 9298275991627431346204) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 1044933529370951694) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599019) (lf 8781388847497343172622) (lf 16980599019) (lf 16980599019))) (node (node (lf 999886538786652302) (lf 109964250480692) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971869) (lf 9150593959243499175976) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132963) (lf 999920075568562268) (lf 130307766132963) (lf 130307766132963)) (node (lf 116061638510497148122693696) (lf 7231970438291049119770) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 1008901981559586862) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 990888684172312624) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 130853695766576) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 13288603718) (lf 1106053)) (node (lf 6789194545579406164104) (lf 1135032463510175844) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 8265105220901695832128) (lf 1695939) (lf 1695939)) (node (lf 130307900350637) (lf 1044943974328762438) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9887652997285959254020) (lf 954846693215076376) (lf 1062957272789778500) (lf 9887652997285959254020)) (node (lf 106114751766697) (lf 774704905331245084) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272537) (lf 2023560) (lf 6510272537) (lf 6510272537)) (node (lf 9224480056518695862450) (lf 8781496932788888633356) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 1026927928699289640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 783713204097630238) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025097375) (lf 12013928496) (lf 123710025097375) (lf 123710025097375)) (node (lf 139105067180253) (lf 846754803861651470) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15235063971) (lf 963875882702389312) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 837764096207568940) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 1044912088491556876) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 8560280126788628873242) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 59927477723149) (lf 1144050657881211000) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695943) (lf 1035945575461994582) (lf 1695943) (lf 1695943)) (node (lf 61030076833839) (lf 129751499931756) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155209) (lf 774704902311346204) (lf 8707908158857985982556) (lf 1155209)) (node (lf 11363716797751741530148) (lf 9371783744745506291740) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967087323) (lf 135805659054190) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 8707854071681992327180) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241361933) (lf 109964250415148) (lf 6241361933) (lf 6241361933)) (node (lf 35738221977645) (lf 1134993975838375966) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 16577839214) (lf 794719) (lf 794719)) (node (lf 115457138711704186634616894) (lf 8560289127390813863950) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229436579) (lf 116561655914580) (lf 125906229436579) (lf 125906229436579)) (node (lf 869299194305118384) (lf 7896161321232462676012) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870068535266164902) (lf 891797397742075930) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457327) (lf 129753378816036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3342703) (lf 8560289146082511536176) (lf 4764852231)) (node (lf 1433647) (lf 109961364242456) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 139651399532656) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 693631317019148300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10537345157) (lf 1116999920441557020) (lf 10537345157) (lf 10537345157)) (node (lf 1466519) (lf 8265105201110486532124) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 1112519959240359948) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658034793) (lf 7231817309306648477710) (lf 8658034793) (lf 8658034793))) (node (node (lf 2080595983) (lf 1026916381881040942) (lf 2080595983) (lf 2080595983)) (node (lf 103916399665325) (lf 9150449844055423057960) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 1044942877702815812) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 120956614574106) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3154452519) (lf 963886881576763476) (lf 3154452519) (lf 3154452519)) (node (lf 125908377215173) (lf 1144008871808729132) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608659625) (lf 11812274224) (lf 128108608659625) (lf 128108608659625)) (node (lf 3359035) (lf 882795695508586532) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342651529) (lf 3375485) (lf 8560181070686570725444) (lf 11342651529)) (node (lf 62125695688745) (lf 9371657643955939688476) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364932) (lf 9298276029010826690656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395718072385586) (lf 127552744914956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671562903) (lf 1035914785042776094) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 7084306415907579953182) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 98415821193230) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816731) (lf 107761669537806) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140077751713934) (lf 1026927929504596020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 1035920280788975656) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 1112519964609069148) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227907) (lf 8781496940485470027802) (lf 3227907) (lf 3227907))) (node (node (lf 10920724719606218145828) (lf 1026943873429831776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486430125394151096454) (lf 109963243290676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1071953477465129008) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 120958896275516) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 130856648556636) (lf 1597573)) (node (lf 8560118009301034123400) (lf 1117019164512288870) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 9298167925027583557696) (lf 1794243) (lf 1794243)) (node (lf 130307833233580) (lf 999920072682881116) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9961448981879698046982) (lf 1008913529116033048) (lf 8781641079862801956934) (lf 9961448981879698046982)) (node (lf 1466419) (lf 783712104586002460) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 135802840481860) (lf 8120868889) (lf 8120868889)) (node (lf 8121131093) (lf 8560172032700990390284) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043492070650799079562) (lf 1116999921246863400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 864777997390446622) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699579551) (lf 13154803780) (lf 140202699579551) (lf 140202699579551)) (node (lf 139104664527037) (lf 8707745986390446866446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078370853) (lf 1026926277485690944) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 900825490133614636) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 9530572814) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440925) (lf 8707863086577828479002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122437) (lf 3408231) (lf 8707746005082144538672) (lf 1122437)) (node (lf 97318390243469) (lf 7084252369413516525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1035951073020133472) (lf 14966972615) (lf 14966972615)) (node (lf 110621361578709332567638062) (lf 8190993956846249820172) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1062970466929311836) (lf 1204243)) (node (lf 12685058213) (lf 8412580074508629049372) (lf 12685058213) (lf 12685058213)) (node (lf 14967070931) (lf 16577003648) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 8707863078881247084556) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361549) (lf 1026927928967725100) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311917) (lf 7084324435803647606824) (lf 68723839311917) (lf 68723839311917)) (node (lf 1056865) (lf 1112497971423395888) (lf 1056865) (lf 1056865)) (node (lf 1148555360443678910) (lf 8707908115977032499214) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125906229469349) (lf 123158725681248) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115490054320) (lf 9371900847131911159852) (lf 106115490054320) (lf 106115490054320)) (node (lf 66527500755045) (lf 1071941382837223450) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 8117360116132747804708) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134610055) (lf 3359091) (lf 7305793462074738245692) (lf 10134610055)) (node (lf 131404458762415) (lf 9150539907251877609496) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 9150548947436481200212) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 7305649320498383061004) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14295441541) (lf 756691608145297438) (lf 14295441541) (lf 14295441541)) (node (lf 1368215) (lf 9371954881531346681884) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 9529876494) (lf 139103053766869) (lf 139103053766869)) (node (lf 136905708437688) (lf 8707556835206096961550) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 52228882915343) (lf 107214061568046) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138605) (lf 109962437984296) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971941) (lf 107764153057348) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590849) (lf 10335813658) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745435815) (lf 116561319690324) (lf 11745435815) (lf 11745435815)) (node (lf 1026930679425286276) (lf 900825490267832366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 14765064284) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522875) (lf 1062939680603734052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7379454317793297612932) (lf 3539325) (lf 8560280149878373056580) (lf 7379454317793297612932)) (node (lf 62126769446957) (lf 7084306414808068325404) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 1117018059967430756) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 7231916387398939181068) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 1134993976845107230) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 6420241643651337650206) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 846775146571595802) (lf 69825364418591) (lf 69825364418591)) (node (lf 9372081034554964132026) (lf 127552879132686) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4362330137) (lf 1144021519816441908) (lf 4362330137) (lf 4362330137)) (node (lf 4362592303) (lf 900815594528817196) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132901) (lf 1112519964743286878) (lf 130307766132901) (lf 130307766132901)) (node (lf 3383707) (lf 8191237158922709663770) (lf 3383707) (lf 3383707))) (node (node (lf 128104447402149) (lf 1117015865977405536) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 109963645943866) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 999902480496836668) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 108864805060676) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3162443) (lf 130855037943876) (lf 155655)) (node (lf 128104984289445) (lf 1035953267949748324) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490495625) (lf 1117002671636545600) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 999906878543347780) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1155211) (lf 3539327) (lf 8707863109667572662340) (lf 1155211)) (node (lf 11216124835161333661736) (lf 9150341751067296202780) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1108003719927611542) (lf 9372081032898448162936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 8707655913298387664908) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 878297596123529256) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8264916051025648255006) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 1062934182441615386) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889361469) (lf 7305703364793423233038) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6510092317) (lf 1116999922454822970) (lf 6510092317) (lf 6510092317)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079461) (lf 9396355084) (lf 134706081079461) (lf 134706081079461)) (node (lf 3293453) (lf 8117459189826991996954) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3211615) (lf 14899216478) (lf 1204363)) (node (lf 59926672416805) (lf 138547794247792) (lf 59926672416805) (lf 59926672416805)) (node (lf 1053962173398139018) (lf 1135012667536048192) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 69826572574827) (lf 1044957168468295774) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745353871) (lf 1134990678310223896) (lf 999907977518104646) (lf 11745353871)) (node (lf 1482931) (lf 7084387479601361141788) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 120955406835804) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 8191246158425383026700) (lf 7852564565) (lf 7852564565))) (node (node (lf 1946378253) (lf 810742500255236140) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311931) (lf 1135017067864358942) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 15570108467) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1139548161054572732) (lf 8560181040999756775438) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88253503491431971867082756) (lf 1116998270033264704) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575921) (lf 9298023798844391161900) (lf 4362575921) (lf 4362575921)) (node (lf 131407277777063) (lf 1071934785767456782) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 1062934183045595162) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 8560181059691454447664) (lf 13221601413)) (node (lf 130303739076749) (lf 9150296712871999160344) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714383) (lf 1117018065336205412) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 7231817308207136849932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 1026906486276390940) (lf 1071986462277091436) (lf 14161207443)) (node (lf 1515699) (lf 1026930676673052700) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 1112485874379390988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 1044912087954685964) (lf 974935) (lf 974935))) (node (node (lf 121508719730843) (lf 1135001673426501676) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570745373) (lf 9371720700947792756776) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 1112519961656279088) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841393) (lf 1071934785230585870) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6641602578041397330052) (lf 13423370352) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 8412724198492798189612) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 882795696045457444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473717) (lf 8117414159328276348964) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 8117459208518689669180) (lf 7305658333200028598407)) (node (lf 1071953480082833550) (lf 6420178592157042720796) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330785989) (lf 1008923971792142422) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926084186161) (lf 738667313292935180) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 954848893111255172) (lf 864777999202385950) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543157) (lf 9150620974244193681436) (lf 4362543157) (lf 4362543157)) (node (lf 139103053717661) (lf 990890333842407438) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389615675) (lf 8191093037137563779086) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218043535) (lf 1144021519413788718) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472861) (lf 9150539916047970631720) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280612) (lf 1112519963132674118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926621089857) (lf 8560081968405024210970) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419399) (lf 1008923977362178134) (lf 11745419399) (lf 11745419399)) (node (lf 12027664488512300269574) (lf 109962840637486) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1049465172316979368) (lf 1114240) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3408193) (lf 120958090969136) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3342667) (lf 127556637229126) (lf 286739)) (node (lf 101716705222793) (lf 1117018061242564708) (lf 101716705222793) (lf 101716705222793)) (node (lf 745551) (lf 954868681635692608) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 107761267376196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206980094170578948) (lf 878307490654584856) (lf 8781695121958818873412) (lf 1206980094170578948)) (node (lf 106114751783081) (lf 7084324429206577840156) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 98417297653796) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 8117414146134136815628) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 1008898684836642856) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 7084333437505344225310) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 882803944261713956) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658288700) (lf 8707655914397899292686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1297089473536049180) (lf 109964250579008) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575599) (lf 7822257251347178405932) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 891789701160681484) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 8781541976481743814682) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3342687) (lf 15972958318) (lf 1597587)) (node (lf 33538124849165) (lf 1135043454868357240) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 1062977064535949416) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879440521) (lf 878288799225069596) (lf 8707863122861712195676) (lf 11879440521)) (node (lf 1482805) (lf 837755300114546716) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 135805256401000) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 891789700623810572) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 864785695783780396) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064438813) (lf 9150593953745941037086) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 16577822828) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8707854072781503954958) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063587) (lf 1144019867797536832) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268288241712) (lf 109962706419756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394310) (lf 792718205939744794) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457321) (lf 108862657576996) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3211631) (lf 8560280138883256778800) (lf 1105927)) (node (lf 1062952877965025420) (lf 9150359763266782461976) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1843401) (lf 1144040762612105318) (lf 1843401) (lf 1843401)) (node (lf 1076488969238724782) (lf 8559982881516640485388) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147990675) (lf 1116978477548142603) (lf 12147990675) (lf 12147990675)) (node (lf 2023609) (lf 1135017067730141212) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 1044933529236733964) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 84671925010446) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730829) (lf 878307492130979886) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187765) (lf 7822284270745919422504) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 891820483057057843) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 96767358402586) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8412526040113556504708) (lf 138551888470140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1459212463387459588) (lf 9150620983040286703660) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282160193960349040680) (lf 1062939681140604964) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408183) (lf 8191237164420267802660) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10268778629) (lf 3539321) (lf 8781641074365243818044) (lf 10268778629)) (node (lf 35737416622125) (lf 8264852999531353325596) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804037) (lf 1117015860944175200) (lf 14832804037) (lf 14832804037)) (node (lf 1007733) (lf 108861046964236) (lf 1007733) (lf 1007733))) (node (node (lf 954862087519273092) (lf 963857191004717086) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120705081) (lf 6346436652957855711262) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 1112516660839645198) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 738668412804562958) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 1008905281906409524) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905906333) (lf 8486529186987256873000) (lf 139100905906333) (lf 139100905906333)) (node (lf 128108474425541) (lf 1044956071842349148) (lf 128108474425541) (lf 128108474425541)) (node (lf 116061638510494949099438144) (lf 7305757414586021543962) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 1384489) (lf 1135024763170685014) (lf 1384489) (lf 1384489)) (node (lf 127008023044231) (lf 7084387492795500675124) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 999895883427070000) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 11812208688) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 122060555403356) (lf 1138821)) (node (lf 8560118009301034123428) (lf 1144039659006836836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794255) (lf 963875880890449984) (lf 1794255) (lf 1794255)) (node (lf 139104127639725) (lf 1062958372838277190) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611119757) (lf 954870333587488792) (lf 1071964472044535876) (lf 11611119757)) (node (lf 11879686313) (lf 7084333436405832597532) (lf 11879686313) (lf 11879686313)) (node (lf 8120885273) (lf 135801498304560) (lf 8120885273) (lf 8120885273)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897477251082) (lf 1035935127954047016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126004373065261234) (lf 9297942726354516951070) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 16577331248) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 8117450176030667472910) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15235080355) (lf 963877535526600768) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 9150422824656682041388) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041038983332) (lf 1062926487001071628) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162395) (lf 8781641055673546145818) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8117450194722365145136) (lf 4630618117)) (node (lf 11068532865974057410596) (lf 1144052853146370172) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1827023) (lf 117661166862422) (lf 1827023) (lf 1827023)) (node (lf 69826438291503) (lf 130851011559534) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1450125) (lf 878300893853155356) (lf 8781695135152958406748) (lf 1450125)) (node (lf 103916265447589) (lf 900825489059872796) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853203) (lf 9127854131) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 8781641047976964751372) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241624093) (lf 1008900883859898412) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977629) (lf 1144001175227334686) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838175) (lf 1048627) (lf 8657838175) (lf 8657838175)) (node (lf 140204578824415) (lf 8707863079980758712334) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 99517413531813) (lf 117661167083606) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 8412670155297269645356) (lf 106115624304824) (lf 106115624304824)) (node (lf 9076870067985174806694) (lf 990876589544407066) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522863) (lf 11006902308) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3441009) (lf 8707863098672456384560) (lf 10134560903)) (node (lf 61026184060943) (lf 1144024266716463128) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150867) (lf 1144050658216755320) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 90169349013516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147990681) (lf 1134992877333479452) (lf 12147990681) (lf 12147990681)) (node (lf 1564839) (lf 9371909845535072895004) (lf 1564839) (lf 1564839)) (node (lf 123709890978005) (lf 98415686975500) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445950943288) (lf 7305604285601620901902) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6375596059) (lf 1026927929101942830) (lf 6375596059) (lf 6375596059)) (node (lf 139100906021045) (lf 963880282695057448) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930162520133) (lf 1112516664463523908) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 122056126218266) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 1008922874092453972) (lf 6912548903) (lf 6912548903)) (node (lf 125907571875973) (lf 9298276000423524368428) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 12617580604) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 8191345250811324891172) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490135177) (lf 3391869) (lf 8707755023276515573828) (lf 13490135177)) (node (lf 62126769446959) (lf 6346436651858344083484) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 9372063005305799114848) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 129751768203276) (lf 2023669) (lf 2023669))) (node (node (lf 10268893319) (lf 86870747643934) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8264898036627138740254) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 135799216537614) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816699) (lf 108861181181966) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080612377) (lf 107214464221236) (lf 2080612377) (lf 2080612377)) (node (lf 9298010295745849426076) (lf 9150620980841263448104) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 125909316706469) (lf 120958292590684) (lf 125909316706469) (lf 125909316706469)) (node (lf 3252619) (lf 846761400931418138) (lf 3252619) (lf 3252619))) (node (node (lf 89464347826477860678582308) (lf 123154631360608) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489704943750) (lf 1144024268595511348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943843) (lf 882808890184990780) (lf 16040943843) (lf 16040943843)) (node (lf 3293509) (lf 122058407919676) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 14764998748) (lf 1138823)) (node (lf 8560118009301034107016) (lf 1135033563021803622) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925315) (lf 9371954901322555981888) (lf 1925315) (lf 1925315)) (node (lf 138554371817644) (lf 1044956068956667996) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9961593097067773902854) (lf 1026904287253135384) (lf 990900778263347270) (lf 9961593097067773902854)) (node (lf 434227) (lf 6862999529118679597084) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 108863664750662) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 8707745985290935238668) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539944263818) (lf 1135014319756378152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 963880282023968798) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 16577495108) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 8781532962685419290638) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 24741763391493) (lf 1026927930309902400) (lf 24741763391493) (lf 24741763391493)) (node (lf 17114325151) (lf 7896071249239915102252) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 846754804398522382) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178785) (lf 8781650062872800903194) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 8781532981377116962864) (lf 11074084997)) (node (lf 130304007577765) (lf 8264843990133075312664) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 123158725001312) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332299202606) (lf 639588121490604044) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237139) (lf 109961632899100) (lf 1071977666184069212) (lf 1237139)) (node (lf 134702859460773) (lf 864776897878818844) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 806222408020246540) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 8781650055176219508748) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861595) (lf 1035935128222482476) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311901) (lf 7822194198753371848744) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321437) (lf 1112510066051481648) (lf 15101321437) (lf 15101321437)) (node (lf 1148555360443547838) (lf 8781695092272004923406) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125905424130181) (lf 125357748478052) (lf 125905424130181) (lf 125905424130181)) (node (lf 565315) (lf 8412679162496524402732) (lf 565315) (lf 565315)) (node (lf 57731273498665) (lf 84671523192858) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326257) (lf 8191147092427720228900) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11208351879) (lf 3391859) (lf 8117450201319434911804) (lf 11208351879)) (node (lf 131403519221903) (lf 8265105198911463276568) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 9150593983432754987092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856913457) (lf 8191093036038052151308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295670937) (lf 774706006654812190) (lf 14295670937) (lf 14295670937)) (node (lf 2023591) (lf 1026906484464451612) (lf 2023591) (lf 2023591)) (node (lf 139103053766813) (lf 12013649934) (lf 139103053766813) (lf 139103053766813)) (node (lf 1121531563521933496) (lf 8781343811501069385742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 1116988374428614702) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138589) (lf 1117002670025932840) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731139018789) (lf 135802840416324) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889525345) (lf 7231916395095520575514) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 11342766215) (lf 1117009265149542484) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 14899282014) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277117) (lf 1071946879858491428) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1138699) (lf 3359103) (lf 8707854102468317904964) (lf 1138699)) (node (lf 62126769446953) (lf 900812294920142876) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 1117019159479058534) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 10671546503) (lf 1144001176099864606) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 7084324430306089467934) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 882803943590625306) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2072701) (lf 129751902421006) (lf 2072701) (lf 2072701))) (node (node (lf 6509813785) (lf 878307492936286266) (lf 6509813785) (lf 6509813785)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644037) (lf 135805658988654) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178765) (lf 8560172040397571784730) (lf 3178765) (lf 3178765))) (node (node (lf 97318121824393) (lf 1135030260728823904) (lf 97318121824393) (lf 97318121824393)) (node (lf 15638012103) (lf 1144024268998164538) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930667) (lf 1044938476770623548) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 120959433146436) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286727) (lf 3195211) (lf 13154385988) (lf 286727)) (node (lf 101716168319113) (lf 1035953271707844708) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 1135017070146060352) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 1044942874817134660) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171595) (lf 3309953) (lf 8781650085962545086532) (lf 1171595)) (node (lf 97318524526761) (lf 6420241642551826022428) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 2023475) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056419) (lf 8781442889593360089100) (lf 2056419) (lf 2056419))) (node (node (lf 10268893321) (lf 864783496760524840) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8412490003615593103390) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 1112519960179884058) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727329366109) (lf 8117360104038119899150) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092313) (lf 1135009370007896122) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 8264952087519248678956) (lf 8523341871) (lf 8523341871)) (node (lf 130307497435301) (lf 792710509358350348) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326221) (lf 8191246166121964421146) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3244383) (lf 129757942218856) (lf 1335435)) (node (lf 33538393350157) (lf 138551552344176) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 1144019866925006912) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 1062971566977810526) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13892837519) (lf 1135014318682636312) (lf 8781695123058330501190) (lf 13892837519)) (node (lf 1532083) (lf 900822190524940316) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 135804451094620) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 8560181039900245147660) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093878299) (lf 878300894926897196) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504365) (lf 1144024267119116318) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 15570722920) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1139548160517701820) (lf 8781541969884674048014) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88255274378863047984037892) (lf 1116999922857476160) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 9371810775139363586092) (lf 8657575997) (lf 8657575997)) (node (lf 128108608413863) (lf 78074453426190) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 1071941382300352538) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3244397) (lf 8707755012281399296048) (lf 1351813)) (node (lf 130304812884109) (lf 6420241640352802766872) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101190345) (lf 1144039663100477540) (lf 15101190345) (lf 15101190345)) (node (lf 140203773255855) (lf 7305604284502109274124) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10537345171) (lf 1026927927893983260) (lf 10537345171) (lf 10537345171)) (node (lf 1564857) (lf 1035937875927810076) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 846775145632071692) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 8781713105571002810380) (lf 2040055) (lf 2040055))) (node (node (lf 12684861581) (lf 1135014320024813612) (lf 12684861581) (lf 12684861581)) (node (lf 95507501207548606221221916) (lf 900815594260381736) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 882808893070671932) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841377) (lf 6493992588950267789338) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8412526040113757855906) (lf 136352864755832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 1008900882047959084) (lf 1859779) (lf 1859779)) (node (lf 62129454227497) (lf 891802895300214820) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506485) (lf 8707709969688055742500) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10268778631) (lf 3424633) (lf 8781541995173441486908) (lf 10268778631)) (node (lf 1071961176731410574) (lf 7084261378811794538524) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14832804051) (lf 9150593984532266614870) (lf 14832804051) (lf 14832804051)) (node (lf 70926084153393) (lf 96766418878476) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 954862087519273106) (lf 878307491057238046) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639465) (lf 1116978477548830748) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520916) (lf 999897533097164814) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523833403) (lf 8560027918612425900046) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592719) (lf 878307492533633076) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 8265105207707556298792) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598382910851810972958756) (lf 108863664685126) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926620958785) (lf 8707655920994969059354) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 1026938372113596502) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 1144024268192858158) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020816129196200) (lf 882802293115224112) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440961) (lf 122057602613296) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 129755660517446) (lf 548883)) (node (lf 128105521225897) (lf 1117018065000661092) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 9298113881832055013440) (lf 876635) (lf 876635)) (node (lf 13429788193594314358828) (lf 990900778800218182) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1206988890263601156) (lf 109961364463640) (lf 1044942874280263748) (lf 1206988890263601156)) (node (lf 11879702697) (lf 900814493943431196) (lf 11879702697) (lf 11879702697)) (node (lf 5839167513) (lf 1114163) (lf 5839167513) (lf 5839167513)) (node (lf 1859763) (lf 8560136003903971360780) (lf 1859763) (lf 1859763))) (node (node (lf 32437673631771) (lf 1008913530189774888) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528627387) (lf 900815593589293086) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025162911) (lf 1112496871106445348) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852565098911132447113276) (lf 8781442890692871716878) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089473536032792) (lf 954868683447631936) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12953575583) (lf 7896044227642150830124) (lf 12953575583) (lf 12953575583)) (node (lf 8707908163813707907236) (lf 990868892963012620) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 891797397205205018) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7231970450385677025328) (lf 1597603)) (node (lf 59927477723173) (lf 1135043458626453624) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 116561655234644) (lf 6375989263) (lf 6375989263)) (node (lf 62129856700463) (lf 1071984263790706792) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171593) (lf 878294296783290396) (lf 8781650099156684619868) (lf 1171593)) (node (lf 93091568025198314593337380) (lf 9150422815860589019164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 129754385678444) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 8191345237617185357836) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569883) (lf 878307491996762156) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 9371954882630858309662) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338141) (lf 15972810803) (lf 6510338141) (lf 6510338141)) (node (lf 70927023726687) (lf 8781641049076476379150) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125905424130211) (lf 1144021520621748288) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691421873) (lf 1135017068803883052) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076870068535266394278) (lf 846761401468289050) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522857) (lf 120957285662756) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 8707854091473201627184) (lf 1543626759)) (node (lf 1062952877763625100) (lf 783709905562746904) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034073288) (lf 136352864600176) (lf 15034073288) (lf 15034073288)) (node (lf 1144045712696787118) (lf 8707556834106585333772) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14295474323) (lf 1116978478823964700) (lf 14295474323) (lf 14295474323)) (node (lf 1564851) (lf 1144024266984898588) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 1112518859728715788) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 6493947546356924235790) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873420) (lf 109962840858670) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557187757) (lf 7896071247040891846696) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772442787) (lf 1112497972765573188) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 103364428267546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113757855876) (lf 139651399639166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1459221259480481796) (lf 1116987273641852972) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835916005) (lf 1071946880395362340) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424567) (lf 8707745998485074772004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 8117459212916736180292) (lf 13490004101)) (node (lf 62125695688749) (lf 711654510547943452) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443482325) (lf 1135030259722092640) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 120955675049996) (lf 958563) (lf 958563))) (node (node (lf 5838725143) (lf 1008893187278503966) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 6420223629252828135454) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232471708) (lf 1071955127135223822) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980598971) (lf 96766553096206) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552459918) (lf 1008913530995081268) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7084401006900703232156) (lf 1026913081534218280) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474425509) (lf 1112516666074136668) (lf 128108474425509) (lf 128108474425509)) (node (lf 116061638501487749844697152) (lf 8117414153830718210074) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 57727649128485) (lf 1135024766928781398) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486466157489772093634) (lf 9297996781644673400884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 1044931879700856880) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 107764756545596) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 127558113624156) (lf 1204357)) (node (lf 8560081976655523119240) (lf 1144039662764933220) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1925327) (lf 1008911877164236864) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 1071965572093034566) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 963853892469833752) (lf 8191345269503022563398) (lf 774704907278172292)) (node (lf 12953460909) (lf 900815593455075356) (lf 12953460909) (lf 12953460909)) (node (lf 8120967253) (lf 135802303610940) (lf 8120967253) (lf 8120967253)) (node (lf 8389599349) (lf 8117450174931155845132) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008792731) (lf 92368305782824) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 900825489194090526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612375) (lf 12616958003) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067049149) (lf 8191237152325639897102) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1017911383462019235) (lf 1008911878976176192) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 9297996777246626889772) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1071933686255829004) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 990876589007536154) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 8191237171017337569328) (lf 4630814725)) (node (lf 11068532865974057410572) (lf 1144052856904466556) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1958095) (lf 1117010368754810966) (lf 1958095) (lf 1958095)) (node (lf 110621361578709332567834702) (lf 78074720927756) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1450121) (lf 837755301926486044) (lf 1044956068419797084) (lf 1450121)) (node (lf 12685090997) (lf 7896071240443822080028) (lf 12685090997) (lf 12685090997)) (node (lf 16846135515) (lf 12013600896) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 990868892426141708) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 1008913530458210348) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311925) (lf 9372080983420424912926) (lf 68723839311925) (lf 68723839311925)) (node (lf 794717) (lf 882803945067020336) (lf 794717) (lf 794717)) (node (lf 140203773386943) (lf 8781650056275731136526) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95119098552453) (lf 117661167542358) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304816) (lf 9150539918246993887276) (lf 106115624304816) (lf 106115624304816)) (node (lf 1908841) (lf 999883788799164442) (lf 1908841) (lf 1908841)) (node (lf 3178801) (lf 7231916400593078714404) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 8781650074967428808752) (lf 11208302727)) (node (lf 11142328850567662002214) (lf 7896161310237346398232) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698586323) (lf 1144052857240010876) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 6936714439023520940044) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14295474329) (lf 1135014318951071772) (lf 14295474329) (lf 14295474329)) (node (lf 1564823) (lf 1008892085954936860) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 135799082319884) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905708437736) (lf 8191048001141289992206) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2080563215) (lf 1035935128356700206) (lf 2080563215) (lf 2080563215)) (node (lf 103916399599773) (lf 1026930677478359080) (lf 103916399599773) (lf 103916399599773)) (node (lf 55531981545509) (lf 1071964475467087940) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590897) (lf 129752707727386) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6912598055) (lf 1008922877850550356) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276696404162) (lf 9372062976718496792620) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 136904835915945) (lf 13154451524) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 8781641061171104284708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490266249) (lf 3416479) (lf 8781541999571487998020) (lf 13490266249)) (node (lf 35737416605737) (lf 6420223628153316507676) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376054855) (lf 1035953266137808996) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 130851279847436) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 1116979578335592478) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8412471989217083588638) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 10335182874) (lf 69825498701855) (lf 69825498701855)) (node (lf 16846250171) (lf 120955809267726) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362330141) (lf 1116999922052169780) (lf 4362330141) (lf 4362330141)) (node (lf 9298023808193998979228) (lf 1116985074618597416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 134706081112293) (lf 1044957171353976926) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 7305793443383040573466) (lf 3318163) (lf 3318163))) (node (node (lf 10920940896786848227366) (lf 123158389456992) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13490512069) (lf 1008905280094470196) (lf 13490512069) (lf 13490512069)) (node (lf 16846282987) (lf 891816089439748156) (lf 16846282987) (lf 16846282987)) (node (lf 3342661) (lf 129754989428796) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3293533) (lf 127558247841886) (lf 1204359)) (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 1026926275673751616) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 1062970467466182748) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105863866925062) (lf 83572212760600) (lf 8560289158177139441734) (lf 9961593105863866925062)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 1549304248956272724) (lf 135802974699590) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566565) (lf 8781532961585907662860) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618171440365453450) (lf 1144021519011135528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 1008916278297755678) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 13288128563) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104127525053) (lf 882783600880680974) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528357437477) (lf 1035935129564659776) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 882783601417551886) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211553) (lf 999883788262293530) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3539303) (lf 882802292578353200) (lf 13221568645)) (node (lf 130304812916909) (lf 6346391613663047041048) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893165199) (lf 1144037464077221984) (lf 13893165199) (lf 13893165199)) (node (lf 110621361574202983892762670) (lf 84671790792716) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1269907) (lf 109964250284060) (lf 8707908159957497610334) (lf 1269907)) (node (lf 16443220149) (lf 9150449837458353291292) (lf 16443220149) (lf 16443220149)) (node (lf 14967070875) (lf 806229005090111500) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 999876091680899084) (lf 991351) (lf 991351))) (node (node (lf 14832345243) (lf 94567329038380) (lf 14832345243) (lf 14832345243)) (node (lf 33538661785629) (lf 8264916056523206393896) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101313244) (lf 1112511165563125808) (lf 15101313244) (lf 15101313244)) (node (lf 1148553160883421374) (lf 1044913187466313742) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 99517413499013) (lf 125357748936804) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 963864885774172204) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 11006967844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 8707655926492527198244) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3424627) (lf 8560172059089269456956) (lf 13355835527)) (node (lf 131404458745999) (lf 9150548914451132366872) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 70926084202545) (lf 8560027917512914272268) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14295474309) (lf 783713205909569566) (lf 14295474309) (lf 14295474309)) (node (lf 2023575) (lf 9150611967044938924060) (lf 2023575) (lf 2023575)) (node (lf 139103322218709) (lf 16577052686) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905708339384) (lf 693632416530776078) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 105014032031887) (lf 1116999921649516590) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 1144024267790204968) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 990900775847247923) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889525313) (lf 7305703371390492999706) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503532199) (lf 1117009268907638868) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276495052932) (lf 7896071250339426730030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835670185) (lf 15570370664) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309885) (lf 103365904662576) (lf 3309885) (lf 3309885)))) (node (node (node (lf 106507) (lf 3383707) (lf 8781641078763290329156) (lf 106507)) (node (lf 11215908654132681343016) (lf 8412471988117571960860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976533143) (lf 1135043453861691504) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 8117360102938608271372) (lf 2056439) (lf 2056439))) (node (node (lf 14429708439) (lf 774711504212951080) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 900814494077648926) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 990890334647713818) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019293) (lf 130851414065166) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6510092319) (lf 1008913531397734458) (lf 6510092319) (lf 6510092319)) (node (lf 4228341807) (lf 783720900679024684) (lf 4228341807) (lf 4228341807)) (node (lf 134705812644005) (lf 639588122027474956) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 8707745992987516633114) (lf 3195149) (lf 3195149))) (node (node (lf 128104984289447) (lf 1135030264486920288) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512009) (lf 1008908578629353530) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930661) (lf 1071960074534895676) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260743) (lf 122058944790596) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p32353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d14510407da36646bc03e853d10fd01f68e091b3235e0ee41c88105076e3fb48d585290112063c3cf88710efe14f446c81531ec202140448e410dfa108c03e87011ece023404880350066087c7ae8f470b0e187a46ccfed0dfa021c78387011e1a470c46c87451191470e21183610c39470617d82fd237946fe0cd8fa8a37b021400a801d010e02e4226807aa3673fb48d991ab11ca23d43a2875711fa23dc8ddc39105fe0ee28b5c087071a45aa8dcc44d11d121fe044808510fe39048dbc1331ec10c2e14f810f061546d614f830aa36745a48d586fd1fda467489c89a0a363022404391ad85960b1c0b4519d8112021c8ce51ab9fda1d7c3a491ab22d228a28d5cfed0ebe46ac47a487f824a04a473f487d90fe21f28d5c17702f646ac1cf86fd084602240428027002a021c7f6875f0e921d6c05c88c9113e2884514814f00e61b1c18287c901aa1b6c1b886ad0c32072c12551ab8a7a46ac8d691af8112021c8d78f6302a63c228d7c089010e05540ac8ecea35b3fb43af88f4a3570224043853d02d546a60b789a4a34f005400e86af0dae1b6c204830300f54696257815b0225468e16b83b8a3431b6c500519fa322023a3f7c8710fdd45b61c6916ca33b0e3c1dc82cb02d1466e86d877ca3330ef48c9c0352326023288ac5df2229465e22a8484a32b0ef40479193879a46463c387e10fed463e1cc826105b605a28c6c7fd10c21e323e1c8690f851f4e43f87d2a31705fc444518982f6061c477518793fa061c452518583b609841638214a3070e6413051818d6e03aa8bfc1df0b61459e1c69166919f233c3a588d8a2fb15ac349517ba2b20ac28a2c6c7060645128b3c1db051a09828afc6c7228944ee1c783b896d30e6c32649f596d227d4510876713412da689d8b690ec6265a5b4c7650ece27d2500cb6922be28023e4c39722cd1de63bc87c885630a7415851798d921ba439c517789c6450e0448085228545d60448085004a005407280e906d6053a8b9c8e50eca23d28b8d1710eb61d5c4d05171944a1d944d4516f82f645a447d47ad90b21eb28b6c087052245ae1dc82c904c145a604480870a2a05aa8b3c089054e1bd418d4a01935a1d9c50051658fce219e4348866a2c71acc392516182fa23928afc74d0e9e265a8aec6e90e45456e1248617039545663e0886482df05bc4fe875b132d05be3ac8767135105ae0b582d702dd455e0c591558efe454e438879ea2a31a1c3904173873a05ca8a7c6b70e491fa63bc87e8a29b0e441dc4eb19f26049475841738112021c07f8172907b216441e514b8d8e1ab48a482c90db1216e36386b105f21b623bdc77b10b619ca8a4c5450b611f963f287c190ee1f028a3c6f50e791f2e3bd87cb058520e643f8838a28b1aac36c485790b2215a8a1c365029d45062d282e0a27f009400a835d01d144f63748721047e1c9289dc9a50ed227e289cd1390ebe1d144d6513993521d4c51a41738a3605ca868c2a721a144de15386c90dea1a4a492c925033e066c4b84925927206844925135854a0b02899c08522633ea47f482311ccd44be5168a310e922692896c2331fbd44ae1bf91298dca0c2614f8308a1a31bd486851278ec228b2526c83910fe1eaa133c6e90e75099613282d504cd292e526849714951cae25c811a8e4f1cac33b8726a24b0a9c3778318a2471b3407b84550905297e36386ad14bd4486153831296c31b1c8904b538d6a1ca25a6cb53169a125c5a84b4f8d8e2d822cac6cb03c615342d7458f96a62d3c2468b4c8777163c33c8594876f0eec16383b6a2430c0c36ec6af0db9447e60e8c710eca31d263fc30102160b6c10c4841984631fc3a48c808feb1ae42c5477787221cf22e6c7f50b9a1ddc4204847908e1fc643087f0a23b0b541d9511b85fe1b7a409c7ef10e2204a88cc04507b50fce1e183f2a22f1b1c88ac3030dbd2da651889f90eaa2692530ca6105ae1cfa5b3c6770d1211ca3d9c8590f652d9607b810a94c31b2424186890e7108760ef85b2842f085c164821c94bf0c0c36e4a5b81e603c428f84210061296652c8a5b14be122c5304b63860a1b7a5b0c3050db9297652e8b6916d6122c5b24a5d94ba2d9c2468b6294bb124424b8b6094b3295c52e848d14b1295e248849714ad444e0f385450b5d444635686d6a21f03fc28d839d09061a2439e510d8066088c047910b850244263bf88710f71441e33191048eeb023c3c087750fe20f3a882c5590c11440e17983b4a2031e0c87fc84f103943f61de8561006e0f3a87dc1e303c2193287cc02f004e10dc87bc5ef08491ea641587a8a1eb12ec34950f38bde186a878c05321df095404f50ed897e10923d3c0330f4e023e03f808ea1d70c0c874c6ab0db5027e040809ea1cf00dc0f7855d034d43961818212a1c70bf41dc47f990de1fe2870c6590c11437e029809ea1ab0e7437490d4a1bb1df43c4c86f0f11436e4378794a1b31e5c438878aa1af212441587848f4f069c3c088610f4d435636485150e79031e06380d30061434e36581df05c143461cb831a862f0e5c37a8316a19f111405441bd835e06f401850cd85fa042a63ec6c90c8a079c2da4b75a19a31f42e38b74a19b16e42de8b76a197077c2d750c98b72150c2b2420f81ee120a0ffc20f03fe0b82863c2e5063e0eb20dbc5430b3506ae0d581b70061) (ReplayFast.packedGroup 6 0x213c414520f809611ac2c483dea41b10f421251f9896e47e2905c41509d121464158850a41315b42be8692a40f09743264775806a08c42b08774a40b015402b82e0a40717b431d4a4d949a07d2900c3cf23ff211c30449978782265a8fec6b30e4547ee38484ce839f082417041c7839e00640e347298d661ca28fcc4b50d2547de01a8774a2a70844170479790e21e5a40cd153103147d623386929edf09340e743d987820f62721cf6f1c8604a47464f6f824a04cc7b751f3845639a23bfc8710efd47c60dc8216a3df0eac7fc51ed878a10928f5c22b1fed47a61e0804b07b5418e82e870120c539060448e40862f0a9c18b51e7933226bc3a689a6903b207442787f2a3cb12cc27451e38de60c4a8f0c7090c15477e8848282a3bb09345cd51dba2e613aa8eac38f23aa05c28ecc131024e04d472444858d9a19ec24251d78a72133a8eac2cb0761474e3499189078e10928e8c7092035473e1648262a39b0e9414147bd8fc21ef28e5c2b90389472622a869290bb21743394a35946a2b028e3c041027602fc0754ab7892a2ada8e2c0350ab21dd28e1c537099947062268c02a37f117c27651bd88c246628d9d0cd05fa46be16b83b0a34f0f048d351ab81e643328d4c7830f42063a8d3c04907bd468628e86cd01fe12128cbc1db04c50c5615383148f2b1e54437879c8f471f843d1518fa31210928c5c6cd232d46262fb85f50d25461e1d2818ca2ef093454651738dde0c528b8c3c70d2545be17e83b08a5b14b4267516982120b828a3c533031944e61e08405132d1f7642787dca25f08a41138ea88f0f1f843c35127875606323d0c84f0f4144563668484a21b43fc26750eb8d6a1c8a874c089017e1caa720c0bf097e046a51ac095174928c636686c90a4d28b636686c90a3928a6168868f0b5d2896103807a8b9b17341e74799909e1e62510c03f00f5194e1308652940307bc88649e393c6023a4fec709046604dc30590d7012127b615582a90061278e86b860a9397168c1fc83f2935b04140c3807b03da0a123ddc82b0f7526a6108810900f5265e024846d07b121260ea81b68a4b20ac42445218a4a1054290498f882e107c28f496d81f6120a39ec6c9072e451a189c6c90e790b06153835305820c4c02381b1017e00c24b0c6e30d821d14316873091130a9c44448fba25e23ec4d48743135924a635780ea91f71d3c3ad8a34919f45c44d28a2d0ebe28820b7d1a902de449c4fc48b78112021c0b548a591ca23ec3ad88f6901b2034208489f85f2038a444c39506251b6e36386da90ff1b1c88a46df8d8e1b7a1a2c345116e0cbc458434586620d1449446dd84c2079c324407d8dba01f444491771fda227c8d7853d238221fc1dc88fd11920e44467489f80fa1b74444919d22ee022404288ab1cce04947a648898112021c36e807d113e05ac8d788ef11da22240c188ab2286139424c88ea913f021404380b90832272c22783ff114a1b241c8889f04cd229621084190a46462c28e489f8846108420c86c907220ee48ce916b05960b2428f864d090a1a342d8407d913e01f436e8423083245ac8e0914d0c9d01f604386dd00fa09944b0889f144a47041dc8391146a18b47f5489f80fa27f436e88ed114a05f424988fb231627b236ec07d12da227c36e898e921b1e2c422c8711089227e486889f236225b44cb8fec9397021420c8087017226e6204844e932f23f4500496d913e46c4486807d11b23fb44b688fd132e28a43a78a20932f1d4c4dc496da272289247ec6c721d122a60448087231d227e486807d084210647f68997113e26a447289ad235e149c29e86cd010a021c05c89a10e9626940b9896c913f3fb403e8421083223f40bd91af0a4e1b3444f8a35115205cc51489b98eca28c244fc6cd0e9e1d4c44f8a2502e6288247ec8fd0ea623d24cbcfed121a108420c8523235e23bc472875511f91f963f282b09327265c24e89a4912f22648d08896931f461c4d4490d8d92021420c80871fda24348b491b113ea113c05c84090dbd2436486913f00fa11344c5898f22de22924c7c90d227e11344c591bd010a021c05c8fed0d92263c8b990eb11ed263e7f6817b235e227c29e8765114225b68d39174921b01f448686dd8dba272a486cfed0d9205cc486896d0dba271a4b6c7650dba270a486c8ed22d21b2403e89a911ca46bc2868173132614f44d2848d10fe263c06b88b882e70c14874407d80fa05cc8c486dd137123b620c844f0dbb02140438075017105ce8c48e4100fa1b740b9913f113223bc0ba88c10722009c00a83b707720d841ae82fb038a24d44b691bf12191b7603e80871c8223b48c489e3113246c436480850172125424789b913f2275420486dca343124445051898a763fb2476c07d0842106428f91af11da23bc24988889c8339048c4518b8112021c1c780ff02d1462603e842101121064043913f02d646c428e80ff0d9a10647f68a0123421b7c33d848522c30ff4227513fa27e265c8c48898a27f44fc8c5888aa27f061c8b04e4180fa108420c8fed233a148c8d788ef0e8e23f252dc029004e005400e841901ee296a03ec07d23562366226898a80fb3fb437e8423010a021c1db91c107720b641c8838b00fa02e48de8e4111b21b6c88d91a70d5a1ac4105913f0c32092c1ba4e418e861d5c51448d99462)) (q (ReplayFast.packedGroup 6 0x10c48775303903a48ba980c7010a72134a97fc2e90da94bf616d8262a5f713ac27486b50dd61a4a97cc395023d4bde26184c125eb15c42c18692a5e743fc20852f1a45e4ae4977c79310414bb624583e4a5d716040e551c388c2470a974c1e30a9a065a973c56110254b9601d846d23b6039407586bb021244d2971c4a509994b863c38092a1c303fc24348138bda4382250c3cd102612828a9c20122a54b7e21687cea5bb0494257815509fe209441387970ffa044c00283e4a5134a2404952db82664a5296cc4672509059e247818a82cb05940b382e088b7116c88a4b3f84e22cfa96bc13f25ab02fc08f52d3884a047c37b8314a5a312cc273447b88f61172967c15101514b36060847908b94b2e0d98030a5930554257811280b7016c02e82e0a42310a490852c7a50a1092526c1d5149a21223cac4ad02a6044c3ca818aa46b12b40a9923502254a561df9294a58b00840e541f78f961eac0fb52c3a31243b294ec3c325394b060ac85332572062c95fc7a10f1d4af608382e0a577018c17052b9885e056404e52b780a610ac0a98125256b027486e808ca5671c6423784eca56317bc876c08921d94abe276811f255b0e5440752ab81ca03ac07992a985ee042a953c0350ab24a96944808c841b10f410652a38082025a950c5a30bc94a7e1228043012d4a762f7920ca537088c047526d8d6249b294cc57922fd4a5e94390dea52b118443a5293811202fc07181ad835a00c2948c0e30d7a039293dc477245e49ec947c4290b320f8a946c03504461574945c08f251346441e752878f161dfc04752858be64a0e2f88692a503038c072927f8d7a44d2268c61d084a1bf425284d0a4fb0f9c12985970c9949ee3fe881aa4f311dc1f25277a3f21a4c2f98424a4eb0b5c1335265810e11142f7857b24c949ce3e88824a4e30f04212526f80920f6a0adc42f02b549b617c86daa4d7030422e526980560722933c58723d103b61f3918d21bd039e076801701cd49968cc925ca4c715c42c183d323f213b4930c6110849497e2608692902b20ec40a8564a4bb18648f6c7190e2647e48f68692a4b70e4c40752598bde08f430d415b82b6027292bc58723b5495686e90dea4a71e2c3bf8090a4a3116428b8482a49f1df4049524d8096161c1ef517d8aee45f2925c5450b5d20f620b861a858720f4161524988aa120a917c4a7245d491e3fb92458f0e0232921c77d011949063fc87eca47f15741e7523d8af6186a91dc6b50e4948e602080eaa46f03e407e8030a46b1e643c7809ca4671c04332860ea463168c1f7522f8a561332876c44121d948b61ec922b8d721632914c0590061489e38086650c15489617b9134a333064c8cc52238e6e0b82910c035243f11841e6521d832200c290dc4690d2522163ed8884a433182c90bc40f099d16262ba85890d2548562a2858ca427436c2568113001e1f3a908c59907cd20064288800a3e702fc08d51db809211b41ef51c5806a0f328dec4771395469621e83f0a33315bc2cf8550a32710fc02f80a88deb148c1cbc6f5072e0c528b9c25521bd431e0ad885d14c3001404e4a578bda095431d420d8b460fca0fec1fd041a0b824e5c05307c926a641d88230e19221e15391da8b9b0ef42e6487781e6042a43ac07f232521c611491f290df01fc8de4869877a4712430c07f23311dd61de877490bf00ec4d4485d81064692424c6c3109121663648a60906b127452b41b78d8606da2cec6c30b39166e361859a879b0ef41e643d1877a0f421e5c3bd07950f3e1de83ce8dab1afc36a47338d821cca398c6c10e6104460418110822b020c08a43e3877e0f8a1f3c3bf07cd044e04181128143020405042af853a0aba159c29d0565026e040809a813b020404e43e5877e0f92417c379218d023603f808c812301fc048409380fe024a407c2a722e51fae21e89ca8fb71fac3ed47b58fd61ed23d7c7eb0f5d19ce43486728f9b21a43e647e190d2203a3c9c7e10f251f4643887d08f4b21c43d24811905e2042419c85910691ec642c87b0905721dc42e482390ee21d240ac87710651f5643b87d4901720ac44347df90561f7a008c8610021202643088148ffb21843fe47cf90de1f3a3b8c86f0ee1201e43788228ce7217c339441190161042402c80908211f4640384108f9f201420842c38fa20b0a3e6c7cf05851dce3e682c280231dcc00847718ee2004286fc42b0102437a8bfc03f07b505ce363817292c30e1c4b0514b8d9645fa4b6c45b12d9099e36482668b9f173c8a551498d9645223bbc6c90eed1cae044872aa21f1b248874b638d8e2d8a888c6c72221446e363911aa2271b2c889421d8d96087208ec089023904660448118823f022408f4121811204821fac3c307e90fbe1e183eea19f021c86740a9810e02a239cc6c90e710c6e153831a86330a9c18c47418d921d0239dc6c90e75046e044811a88bb0f1422e4097810a025a36cc6c70db11b5e36386d68e7f1b2439f45b18d9616c22dac6cb0b6916b636585aca1971b2c86545af8d9616ba2d9c6cb0b650fc61e183f08aa30f1c2a843d787820f5a1efc3c107bd0f761e083dc87b70f041ed41978552065a107c6cd041d1206366848089131b3424444838d9a120a243c6cd090d483e1e0920e94531a145144a5f8bba297a88cc3c12231213e22f84e89053) (ReplayFast.packedGroup 6 0xbe617c86b1226949f6215927ca84f0da427647dd8fba1e0aa12c40d0139508e211808505ea06d412791350d761adc30c542190fa1eaaa0fc71f0c3950761e183c527654426142910901214846029918da31a4842416c7931059506e1b083b6a83302849998282a82f04cc048541585020bac1415413829a0902a08c0332535503e38e86928a4712cc21a8522a81b13ac27484250e3a1c5c2339170856b0ad410481c48a4714f4291540ba6660a02120c0430482025aa04c3010425289601e8a248c7718ec04f540780a64842a02c105031d500e20e803082af013c0ab809ca803137c07553ffa52211cc072463b8f22214431d53fd804216541f953fb88660ffc9fcc05907e54fde0d08fcea7eb15142d653f3895a054c08a409b82a606343cf879d0f2e1e24050809b081a001408953f1826a461a9f7c2bb03894fb602f820ca7d704f472053e983f206440e253e7817a041c07453e5825a044a9f1d101012116162c285730d254f8617482b28b3b07542a1859ca7bf111402f85a907e5272e21589caa7bb15ec12290f2a4fb014c3c487f924fa027a9edc1c9038e064c15e8692a61b46f4029930d10054f66256812902254e1e09a852f094e47ea985c4a7100e1e2429792b902b2013498549cb8ff21e2402989cb013a11d49c353d78456023a9dfc3ab277d213e091884ea7ab15ec31053d387ee0f629e8c133279f133c922d24510414e0e9c18092a79b206c3f883caa797466c04653c982664f1e9c18090a577018495d53c5896610ec28e4aab8256431a550caab15720c7c5504c13808a0f7a605cc191816123460953c3852a093200cc02b003203a29e0c38f27694efe29d818ea77b0e449da53bb862a047a906c3c324194ee60929374a76f017c21f83f0a46310f491853b585fa0ed29d9c0f722294ec616b82c702154ebe22583f0a58b004c96253ad852e0eda9d5c03f07bd4ea623a93a78856272a9d2c22d01254e8e38f871d0b154e860a580e6a65f137c35a87209dcf1454771c39d0e7d3a467488ee31dce15647744e919d2215742b08f3a9d233c6c2ad8f189897053404b40dba22a4cbc24140cb81b6032c0184b858322106c210803d00ae00c25c1c589067f012c1ef433986720cfc1968bec95132e0c5ae8a89063e2a325aecb8306460ca45c24b5998962d742df8b58971708f49af4b8395162e0c19a8b8a9caf089c8968fe897133a4472b40f581ea2e945c4831f172d03d607a8b8b06562e1207ac325066e2e0a078c0f501e200c29cfc035011d48e615282ab24713a461158e90a73b15842ad8e9aa18f436c3c4842f218d4e6e2b591f8a54b014c6c65031806a4a927e3c0fb00613efe2d483f49d233a44818822d1f7d3a4611382231f8d395e72b8e910442398272fce5f0ac23b029ccc6e326c61c344118880a5ff0b1436c4e57845608941148e568e231a7497f43438d460d0c15887110ef221ea571c5c315c54e5e3e988729897172c2e08c4aa32b00d48ca5395883e10549c9c6cb0d9219229c8c12b0121436603083f298cf011c0714c5d88361084169806513d9316e141933321bd217686c885c94b3296441a8c5998b2124c2478c5c98b3316c24c8c66906b126c41a849518b14e3e2cf91f8988b481403d4b5796ae311462185c9189d31162e385cb18892d5e5ad8b5d0b8a2d5a9c6c77d011d4e2e21b844ea71308ac32c860aa70f054428f5317a62e1e0a530ca6102254e1609684ad02254e0e88084cca70301641f843e780a60f9a3dbc2830f721edc3bf8789011e000404d537f824a08ac048537d806a4d0a96ec42708ee4b729bdc3cd103a13329bcc109056e038a9bbc7850f22023c000809ca6eb00d404653738cee1b6a9b8c6e90a1a1dda08ec4bf02394dbe28687770d12083a0f0c03113da078417046eb8dd61bb42124387870e1cc29b6c013004207329b5c40100b208325b0ca5f16c20f7299cc0330ab64ce28fbc3bd23ed4da63748720a6cf1b9c8da53658d42132c38653638dc61cc29b0c6770cf6143424182d7062531066208b5d16b216ec5ab4c41a6c217242e18c40a6c3312c2de8c44a6bf17bc30e535d8dd20c4a296c4a70a594d6e259844108494d6601993578462023a9aac001011920161df8804847708ec04b535388ba4a0a9a8c45d2509263e20b898f0a3a0e7439d534f8f5a1f1297cd2f923e54d3620f861aa697107c27451658daa45941d653498082052404b521b88e2486a9a3c4bf268b04ec8f95343826602329a0c6c70bc54a0e310861b0dd64a0a99fc0110f014bce91784a725e54cf62f985f108d611943494805a42217b4402533b8886147a99cc60921ae023a99bc17705054cd614080a126671e243db4a2582122892984c3c326114cc62d382e0a65f10ec1f95201877a15643319200a65b1e2498c532b803e01ea994c4bf02e14c9e0e080e6a64b17bc3274e4182c23902053c415014e47ca94cc6bb25314b3e12992cea6470c5437b8424a607118498153218a8a1a4a98fc4bd09764bd298ec0370ac20f4298dc4ad23854c66029842b013920163fe8804a62f43fc8e15315a386205c40d90db0fe2044c00183cca62714cc0ac9311885e014c23b930f89fe20b4986c79325714a660e09134880f101c94c530b89fe11d41f85309887a463a983c25501414c1608f92ad02354c0e98183cca1df))) (q (q (ReplayFast.packedGroup 6 0x4cfc9ba4b6996d21922a21c3f100760f0c04480bf09721cac08f803101fe0e549fe81e310be0b82a1ec5450ba6432a9f7c04727dd508e150829d006606a2427d1c5109e4dd2a10c045012d43a609f90e8a7870fec8bf5371880a45fa9b1c29f053a04c49b153698cc618229b1c3a5068d4b9e11292e6a31b12e40a284ec910f14f444350f180a610ac8c690f0a61f15ec0e452df8cf21ab42da85e4a55f0c1436d527988660fc292dc43b0849487e0648030a43b135c21251d988be46528ced26d0bd1463e25384cea2e304cc437516b845621a28b2c42522b30f148b85133829202fc25c92af268944a6122861e9fb71abc36b4fb58782119426a918e8b03100c2c091e89eeb0efc25384270f9d3c4e201857907b5390e217930a942b00fc1fd83d894231fbc90f4a0d82b210bc29784a7261d282605f8120940b117c8e249f18806265a4f3c4550901276625392de937b17b432a8608933701241ec4981880649ba442c223012519461ac925a86130e0c3738309110a1cc2325c651082e192a4b8d45922b21c424b0c0bf0231254e1e180632439191e21392788c87190c32384248e1b1b94386493981120214488d1d91c8523c60eb862b036d231634c85c90dbb0bbc36a44198846106404386dd04c90e1e3e99128849f2314506838711e2244414c899b14121d94211824f0c3624e40428027002a39e4815823304623fe47da892585760732478c24f1272108c04288f1124a186c73c823120552496478824f002a009c0f681c91f6923c612784230c3628244628a0d0eca1d5c3b1874b133628444f88a1526e21ba44f3932f091a2762462c24f0846009c00a926d039a282430d88c51422514c35588fd13360c0c48889251f6a1d4c3b48a1513e21f2437493690e46138c1b748c58846093c30d8a09070e24e420c8603118a23c44888299051e175c4cd8953140a19343af862b218923c646285b7049e24e4504860324da25c435183410846186c0138015039a0e1c13482e7124a0abc7ed87c50ebe1eb44cd81f50522074c4a948c5849e24e450486030846186c013801524da073488b911b1222266c492875f1fb50e1e12784230c36093c0428027002a021c1c381c928c602e21c3c387133623148b58952918b44cc1279465127122761c583b8870f093c49c8027002a0e1c506926d039a51a48994387870e1d945044387849e24e4a348fec849f021c127916513364674506838714221d6c7f688c528d626041bc88f112a60994311896111064d8c50a839b1412098444e81db1221258612789bd22ca266c8ce8a0d070e28443ad8085118a0934125946b0f86517450448f184ea2822462c387084618621c3d1651336467450682ed049e0214043943d13022584462824906d228244b887650d3a3fb413a895303b6461413085b707361b5450a886310fa0e1a462c24f22ca266c8ce8a0d137a022404388c5048628243b28fed1e263dd413a815311e123168ce8a0d22ca266c1278961036a4f0c1b688c514121d947f6827502ee23c64a988a911e146761278015004a49b48ce942102e60db40715421849e49b42118085004e005404386190496072ca21820b017146769368423010a009c00a824d0492072c18188fd0c3145961278423010a45948ce8a0d28a60bfc36d86af284218641265421802a00941b080eaa33b093c04493ad06c60d3c1b08a11130223148ce88f11412043c3ab8f5aa2cb0d6c9d649bd863a26f49d6899a937b0c7412789bd12e249b4a118a0d12c3258448849bd863e51424b0ca09113b09f43b28fec849f0a5c4cd824f142250f44c08961063e0c8c4b888c524da0354070889d1419258614b899b141226f44b08a0d0eca3fe24b0c9bd049e284414b899b14120a2c7fc875312c228524dec24f14220a5c4cd828b12a60dec5048295122209a400a802506d20db44b889bd141a05cc07149bd85d6172c34e876522c9258621184190d5623f436b82c704ce19342ea89bc849f0a5c4cd828b12a60dec14a891105d62824134875f049e0eb43f387c310ce5184506926d28b5093e21186fd0c320a5c4cd829512220bac504828b12a60c741928337130225c43e4926d142a28344b09421049d51ae3e48a15287a28443718085049a092c18e834f06a606644cd897106fa01f417286a3055e1efc3bc887d10f64d8c3858659141151a613d8a08a8cf0e4c130546584de2822a31c0771379516ea2d8970a8c31a5c2e586d4849f0214127824d033209a414a828b1222254c2e5945f83a607d2a2ec199142251741b3897105ca1a8c157545d873e01f41b9827d036a2442a2dc6a305610e1e3738379010e0e1c39889530c460a2c13254598d3a0abaa2bc2f328ab1adc89a545385fe23f244ec89d093627628d8d1b110ed514619b8981287a2842a27c6d31d8151360798168a8971aac36b43878c5a1d4c3738386a36b1b948da54498e92511e3718732a2670214899824b127151161c9864ea887009c00a9441a4da445c0e5543f804e00549e1823903994f0e0428027002a07349e181caa87b02241ac9124a87704a404d543991b609f447a54379046219231dc4310c754d5e01a935723224c729f2c4ad27ca466c048543589da154c22f83d0a8671b9c39954318aa640c2a17c5c7206150b61fe820ca84b5094089542b871e0ed2a14c8b7227d) (ReplayFast.packedGroup 6 0x53faa80c55304665402a8ac5ed0ab2195468855138dfa53aaa5bc703296d53162b094c4aa23168c91890d90c922da424186890625543e38094b6aa1b32b465582e0a5774aec23f83f4aa171b243255509a3ee541e2b085591f61319e15d8c6686df0a94153836eaa0b118484e52a187fa4a82a81c4a71bf5319e63393ee939712cc4e554b78cae52daa80d4ff1ba94a2e2a9928aa9ff08e40d254fd8eea36faa7dd3e5024153e63c687fd237953de2f2859707cd53d62bf86b7038d53ce2f485e70a8a164aa78c77f0fde213aa77c13323ad53b60928155291d475e38091d6a9d700d427384eb2323117c0919190a9d31b043618636a9cf12e40a284eaa9070aeca4150a788120ffc853548b827e522a968c53d25a1532ea658482a9cb14cca4e41678916059aa71c1250315463e297918ea20b17b432a9104a79704949e594daa9c30eac0c754df878e064c01854638cca518a56ec5c915b9537625c8120a9b7049496446258c4a13f2a6cc6b30b25442e88593d6a9af0bcc17054d584623ea2a69c55323ed53461118fb2a88710b4a2154cf818211caa66c5251025191632285e2a997115407254c98d9a1b24290460f84521c24307412f8e1204bc26754c7871a0ecaa62c3cf108e1832a61c5ed13b1509e3849426a983054487454bf88aa083c071476b8cca1c0c3b54c678056319a3e8c5ed08521f4237bc3910e7d0c6637b8318a97b16ac1fa4b65854203ac07282f716c952ee0c98550a973087c9a454b78bda182a90cc2290e1204d490c54b58e6a1bea5efcbdf03954b560a484ec97bf00ac075481582764b522cdc543102a166a5eecbdf17ba122c5f054ad8bda1964a565273874a049ca4882b989320622041c08324e5042608482b8a4e712bc93984fea9670d9c0e553d98006436c9ec54b188e603a297ec2d725f952be19b8970a95b00dc2b082251a2152ae15282a9039552a615582a501d1529e00193d8a94b17ac30554a38076041c05e80e4840f081c0fc82e0a94311bc349549f827a047aa4ec47709fd2d2613b826d16910ae615c8c66a39b08a48e64103820e02f4081549ba7ea3122a4cc1552921525e0a584e8a62b1184256812926294cc6200885f26620fca1c9c39304c5472e01e8207239552460939186a8db10fca3651e184524782a44c4ad292148ce33283ab291248caa13c18f1032134a899d1c7027612e49a4942722655256a44860ea9270aec1b8549182521332a47c3ab0a6a0632a46c2010b4a179a0e7c1fb039d522e25c84ec89ff055425784fea9130a1442287b8a90f1f543b954858e5e309aa41c0bf027a319aa21c0832885282625f8a088c1315841128608a5f74bec2125481871e0ec2a3fc13b12c151f61d58284a8f704d429793871032461aa3cc13103194b5e25c92d6a8ef14e4965c3a70319070e0e192caa4d3005c934547584060ae40e354739412053aa38c4ad025a133aa37c41f0c3951b636586cd00be0fd2a35c45508e546460499191079951a625684a71b6d518611f8c86a7c31c7c9f0829aa8b31b2c1fa5457826648baa24c619083e139aa21c4af0f9d04562578155022950ce15282a706e9336e15582a7023d323e07c80f318cd00460088cdb015e323a9f9c21f27d311848ca47dd88be4f1a1a3c0930fba0d1a9f3c0bf027a011c15d80eaa7cb130c92f53e1883e13aa9c8c01b005e07129bcc4170c3d4d9e35d9134a6c719dc3438590a6831b2c9a0533f8d66164299cc133206111f607d847ca46b04a491a5293808e4a4a3cac1290f29484e0419212a61b04b49f24b5d88564c3219cc33916b94a6e118933894af196452b49fd80fe27f24b8c2e912e148fe09493f2a47b1d5ca3051bd885646f28ffc2332721395e18e8e56a25b08ac8964835820a20d28dfc03b26f131761688c5ca33300dc91f50e7847a48f2865c54f28b123c62dc88f09f7f00ec9f34d35807a4fa2697c37d28910f9e21583e69a4b0e0ca19459d8b7a1672690c69d27c1347e21e8fbe9a2f0e0c9b348498b7a2122688d1ff079d34261af945692db01141ec477181ee462a151c5f523310a86366896c8223105c30e4011991e345c01a8111016e004410f8243011e1e143d482a11a2234948738d088023345c690871f0c3a02dc1de80350bde34bc00880531a3e17c468b81111a2234949b193fb1a12165486593ee85371c7c11f861c834b0aec0e341119a2e00d41de808105460a8414e81111a421c7c14d91bf043e090c04787850efa1ea4428877100a6347c9b584011a5e10c46888d0904aa069430c81ed0bd617942cb86390cbe34d28dfc1110536345c6908c878e3e1882008c0111a210a6e2a9857b1a124a6c6884111810251a420f8d211a2e1c7c11f86210aa646fc029804d0bde105c14d8c871a3e04442008cf707e60514a2151bf806a0ef415182a10ee24cfc3f68123237e0f42a34cd17047e507c69053638aba4a6e01a929a9a2f51a468b803526c551a6a348d10a6c7089c04787850fbe4d8aa34c0b7191d466e079817082230a8c14f812502a64dd48cd81109a4345c469054658dfa13b2a31c3ab0505517638f918ca847196431c529ba536088c3c287a92845516e25384fea8b31bdc2fc545182664c5e98b937c8023020415182a100221e3487753ffa3224dd223ec0f708fa4ffa9b1c22726c54cfe15182a1006a)) (q (ReplayFast.packedGroup 6 0x2d9c01e920518ea037408382e1040e06440e580310d72456263ac0bf16ce4a44a41847308ae4eea101c67504052a96348867d08e52a262c3937086732a2419c8aa5153a0c8454f4aa586660c9c5524c1d983a55bc60c875318e955c61168fdeaadf1d443b48c2a983b1d943b1874b1839249602389248aa317c42a854e18e02278a288c5110a0e109211dc53929c1010e021823aaadb1abc36d556b8bde4012ab4c39107161bea975c04b040a4baa21fc05f087e0fcaab2c2a52aca555aab3c67d0d220a94155847301d5559611e82050af6071aab1c2cf04c155862f7935aaaaf0b4416295572ac208f410d556185520a942c381ca9a1715e41fc83da997f344c1118d0a997b32f40a98cbeaabf090c1b8407180e201ac0184a6f829629ba67dc2a7026604946a492d719f5557603b898caab7012c1219556aab3051c04b4a65858a0b4c15282ab2aa1294604a8a6482eb29440be817515712946528817914754cce99991cca9bb01141229556905f11b44175239854e0aaca6e4ccb829648e265fc151054e0aac65e8cbf02b2048425f8ccaa6530b3c16982a7055604649948cdaa65b4cb43be555785520a942c381cc9aa30a9c155815102a6056467e95571aa150ce15382ab19fe555c6b552eb85520a9497552398e3e50ca68ccd0b045a346212ec25d088a17bc326522985520aac1e19228905f052491c47e585ca0c7c3f2882eaaaf12fc090555595820cac5525553828a553a034c06900de27b2aa8c10b01c5553e25c8cdaaa9b039417b80eaaa974a0c38c8620a4ef15dc93b554985920b541da5503aa0637e2964c1252591551e0938e68aa8b04c40928f6aa8871e740c552c9a1b6510c00792c8a93f02fc188949eaa5304d4a9454938472524aa5bc233296d550e92484ecaa83201c3ce553f8f0643fc29b84d2aa7b052c276553b860e51ca9cdc577273554e610e93f50b2a0722a9bc1251ef154d620a84ecaa6700bc8658424aa630584054533b897e058499d4829860e04821ebc57907ad1ffe3ff882909f954be05f949eaa5b12b409491d6900b10a440252e1a5c2212aa95c2ef03e954a638484d2aa4f19ec10753a580664e92a92c5470bf219dc2c65523a426205aa90cfab046239aaa8fc927034224ea413c0f7090d13fe7f7822d1f55079623b815509fe12bc0938113904a209c3cb87fd03ca044aa8ec6810b2153fe6618cc105c14cfe1e3841d0c3a4cfc30d4e8f824e3a3aa69c53325b9503e0928f94a7c303cc940535389c203a28b2c7130e3218548b2527988ee0f8a934c14b27c130be6178a530936313a912c71f29cd47962878482a0d71c5ca074dfb88ce03040724b59826604946da49cb96b2313c62485c316b5213e35c84730d1a164241fc3a70f6b14ec0c646838dfa4b42319d329023d13e61b380e887cf272c29e877d0fda213a1cac131026641aa1c2c05907fe49e20f2c0050c8d07860f081e505c106de310946f26a613aa008c0b700210146012801501d6489407240119bbe02dc34194ff0d0600d49458683013a534c008826928c20e548f28035077a01fc04791950efa1e043c187890ff21fc43d083cf0d4a376421583e7274e4c6486f86c30a86075c1c289cb2a3a01443e78633036e20fc3da825680a3114c27c8dfb1b6e123c02849cb886a14f44e551e5872a518401a843307fa113c29e808f232a05ac3be845f2a3e0a542f48ddd23ca048c8638daaa3cb49a40b991e4aa3f188457f84e3151e0564a8f551daa3a46f4a8fcdfb025636daa8ecdf7025636caa7ac6ab0e49534e05b8d9aa8eb08fc310871b250550c61838a08872b4b5c874839528c20c5440785f30c3149a693680e6a3cb186443ac41f09d91a0e05b8ddf016e027410f91e5006a0ef46cd94d3008e08142bd93d510ee4d04934947529ea04c443a808d08be1df434187f908ea4e9ca188dd8a9a747941168dbe813b02dc04e51e5816e47946ea543187fa54728f2c0b723c94d4e0919430a3cb377c10f83bd013a479443a90310aa6321ca6951e5824604cc6ed821f190e1c7c14d8577286651bc276846719264a1204ec09d1bc11dce29e91e48d074d349a944b186aa03aa1d1c71f0c3d080e3418472813b02dc101405182ae054c2588189013a20ac1d180510ee554661c8864eaa030e540b854f789164e9a3fbc7f929ed096612c87f6a9fb04f48f951d98d961b1c2f34877854a0aa40e247f784b60b822b7c2331ba9080e2b788690162080a2b7c0b10add1fd622f92d0840700d42b78559079e1fdc3c3820326fa376a101c2331baa087c2b785b729fa17ec1e4814b0fea080c953812510ee36aa2b7cddf0ade4764a7fd19529a711846ed54c1826204cc6fc51d9a9fa081401a91d901261e143be87810a4a1e243f883cf0aa653fc6cd8dd529a6376495b9319298236aaa69c3fd0bca168c6f294b71bc54766a7e820502620494a698daf25ae43a41ca880f23b2522a2b7d4fd1bbe08142b78ddb026654022b7d4fd0466375410f951f1922324c09181251b564f9c96b856f2a31547ea7e82052a035404818551d8db617a2a8dc8fd0db61abc27652ada1d24b5c956948aa9af0a94a6b4877a90621dc8745519897208140e39269023e0d54275844d23391fd602382bb29fe4fbc01581930fea03aa2b7c46708de15bc1888692aa2f1fe43be54d3a9a6) (q (ReplayFast.packedGroup 6 0x2a3aaf1cacf0e862b2a7b8c01120013a3e7b88e8f1c993dc609281311ee1578605b92a8a6a315ec2f45063a6a2418c7fb53518e0a1c0c83e4ae58466400a571c0ad02152a0649c88bc930f261c5718a810b7e2a0a571c5cb15c5261e5428ae70b822b924a2c61d28de4d421a2c38f16e10cb61a28945130e0cb446a4ac794fa170c5634c7b88ba1bec3494c798d920e44a6b4b75871a1b2c0f394d696e318cc0b44b6d867e102a56dc07521992b562a98adb15a92cde53e85c9159518ce319811895b717242e2891895ab246c51185c7141d2b4e5b68b7518f62dc463c422f826a08bc3848b3689f7180c7fb44f784661c2490b44f389e613dc56984fb15b513de27b84f515a913ce5368a6b09e629ca90fc4611be918ae1f491148b3718ac2cd41dd81b2487a0ecc1dd03b1510e0a990c728854c460ac852f094e4c42aefc5f70849561eac38820a41b0fbc1f8854503d21a4c92584c30bee483296ac471170547f625983c1010a05248ed846d2b0a4b5437591fca50f00d494392b887cf12cc1f355dd96d24d72981c03502664c0a076c053085603b2aedc6d722221aac30c55d982b2030a0dac1b52b7107660ec8030abaf1524018549d8d32171436a52e18de21ce2882c03525c2441287bc087088a43da07cc73d073a05ac0b891e301f2047a920cdc91c3a07bc6f5507b8ac2156c83d50fda37a490487e41e5884e0792089c533095e05542138113293957561e183c1081553162a48196a79b1a3434384c4a21b11849e684d2966f43f459b87f3081e443259bc03729892c565998b150c5a2cda60ac68d0cf211ca606cc17181a122c60a4b718b822dc263bc3c32ba92dce0ac81531f312db65b68c7716de16ec5b94c778b92170c63b4b6d8b9616fc2e28b6cabab10cc21255d3854200c41f68101090d4d160d08fb0a547051c951532385aa0b1c10952c787824c7c9634141897e4d1440a816302824c8aae8c587249a11a42389282ab9f4c7c3099270ab9b17bc2209270ab9701241e08435080a4dc41ec86b9263e11a496355c98c9e19240f385b0ab8f12cc8ed846d078210d4a4b92d124e21acc37586110e454c2e21781332615540602492f507b5018687492d7027e0184a8055c5824a431c3be93b8ab87055409291572771498e20a9262ab83014c9605211a42255baadfc53d2b7b10d422754f7a9ee1df2867c25f219d56ee26184c124114eee2e481a1277556e617a945497db0fa42d982db23150d061c78170865f0d041978becab5b10e42274c83938e12544da493f8d3a45ec3884917927e320c481826f122d320e13c826b12b124fe49f88ff04e624825f7c32106760ccc5f74841985221046418c26ab530b2416d810a87f700fc1fd805900f555c66fe81ef1b85395e72b95ac98531cb4614556580965592aabc04b2aad53561119570a67f0f0499f4c598456535241ac83518b1295e2188a568ae715ccad452f9817e4be267dc13119f54b3625d92cc82070154081523d8d5e51aa62fc2ef2479116e07f8c5e81f703ec22d540d82965032443c4b3110d4b4e04492d2a4c70f0493153dba9564f6aadbc6f1084956d629b93c6a7b3054c29b8461095a470c9bd93d9102d56ce05f92f9040d56c68aa9374a6ab11a4904530ba61628343be9354a9ef1fe4a7b55af82a2046a076c64f0c92094c2cb80eca66301649985213825a10c40a992130efa4d0c0008003246956b68968ff6ab5709149a452778ad649daad4c1930b521542ad3c68d0b195696122861a834f08940d355a396d20982ad0c64916d2478aacfc0451e25567610f91949a170124685559b96ce48ea9c4c5ed2711280632e82551401495612a9254ab33105c30c547d8cce51f2a9fc461026654fc9be54e18462195c2f694e0ab2f44447ed91a6ab2b11b4983c04927a51cae1fe938a818710c4983406180c2030c1f880ff0e5545861f78c63a1b24922630c43322c1317e287924898230b5c1304c0f98be303c608875f18c5303e3a28753181d317e62f8c0d0e923182a68c22b29a1564e614958d1811422eab680e8a07f40fc84590930cce40ea81fd5932072198481f55938cca198c8474801a80e200432a85990bda10a431c54b3a9660722ac8c39b0e75454635991510b25207640e931cab1f1a4488a558d99062104642cc83190930a6614884119065632614c74b0ea61d146144c858ebe3212641c7650e9e320aac6c74b0e863092641c75b1905502e16986910905397ea058e5ea48f00d492383d0ab17400c2ad8e58a81715642ae8e60813f502c04f513388da44caac4c4b9027e13a2978d45702664bc441080012b0f1e1c9a1549f8986527a972c03f017e04fc23692e5096312c48c655859826508430b84ecab0712fca7e55818b5248aaabfc03f22fe0f6435c85470b190476a39811ca4b712fc04483c324b54a8e12392a2aafb1e2487754978a7a525aabdc69308d21172abcc32b12e155de009806324960f6a8f0c5ed0cb24782a77c6af0db14f0e11594170f0a1e0c29290ff244e103ca774a15a78648ac50a55758a7a12cc38f814b09d505060a08240aae7078c2a685b0aadf054c98c521781221e143c1852521fe485c30644b1829602fc25892d6a95f0bfc35686daa7771d6ca574c7598ea089c1118fc298eb40bc1168fb6954b04443274207817e04240448203154a) (ReplayFast.packedGroup 6 0x22c2f389cb1f6207441189026833b49b401c8c4106b60d742f389cb0576067473941d1a8de54bc75881ad90ea507a0ced42125460eea03cc2f701de31041ae807915b62a5a03cc06d01ba49b4620835b06ba0d341af82f715b601e41dc8391033a09ac53e419d9fda578c566407995b60c7413483af15922b34301807915a223444668aaf150a2b2c372837f2256074c3ec87db0f661ec443d8257046a08dc387862f0c4e067426487cf248501e63ab807914f244ac9cb873080f3317c34b886310d621943e98857104644ac55687570b96180c03c870b0cd21b84311873a80db31041ad835d00da2b6c54740ef871a0a441dc406d98820d6c1af806d15b62eba036c38324da31041ad8bcf070631041ad834d172601b41c18c4106b62d04372829f0d7e1a842658c4106b60c7417781ad07020c2c3eb87db10f61c343a1854118f24dbc0e887cd01de2efa2a0cc4106b62f4a0d6c6a1099631041ad831d0a8218b40d68bd28c5b1f6c43d870d0e862f4a2a0cc4106b618b458441ad8dca1d0c9b2887310fa35bc584406d81ba49b4620835b069a0c7459e8bb7171a0bbc37281ad17761d0c03684c715161f544408d2509e214fa0d6c0dd18820d341ad8b8d053e49b45db86bf063a31e49b7862d03a22ecc5808381061603bca43406d81ba31041a6835b171a1b949368bb70d2e0d7418e82f70e1a21cc3e9830b02162c0406481ad00da4fac1a2438381ba49b4620835b06ba0d3418e82f70dce2a9c1c18b3d176e2e3462f86970eae50dc386438385ee310418e834d06ba0d6c93680dd0dce2a9c350838326de18b42a087570d62317c43288230e1a12345c746b1967231ec57645418d4249b401c8c4106b60d3418e8b9517820a7c37286c508a62c2c18587d70fb61f84339887b0a821c3c2fd86bb0576118c1e485928c5b0e4428a8313293e23221c1c6a124da31041ad834d063a1ac45ca8bd70e8a0e0c9cc862d0c522e02358c7570d6221e443988670fa621f462f8b4516721b8c6b7830b15d91b9e06e926d18820d6c1a6835f16862f545dc8b9705de172c34d8aa917b21d2c37388630da92aa6620835f01ba0d6c5dc926d17aa4dbc2468bc2954f132c59e8bb7171a317c3ab86e510c61f4c43e830b16020e3c1dc8d6f1776145405880f8951704a468b46e78fa621f437347318dca180c3858acb0d2e2b4203cca8b155a2ac45598aa9155e180c3718acb0e1621e44338c5f14f201e455346e798820d7c18e83830dce0c2c68b8d250e62043427888c9162a2ccc5ba8629166101e603c810a9adf345c692810d09e22322358c6a10d6134a61ec8590954b50745524c599cde2f2e7f282231f5d2e6695194210b252b86a9b8e96954b0f041e389450b2518ce04b80b889f717bc55243dd84563f9201cc0dd007107e601e81f8807331041ad835d01b2025c5cc8adb18820aec06484fb007257ac1ad835d069a0d7c17b8aeb07ba49b48ce863316ae3b02319caeb17960ebc5ab86331d8a3ac43808ae097972d5c7628e831f621c041128bca87bb0bdc06c8c4105762bac56d83dd09f657ac62c8e591d3a46749ce4c59abd6310415d84fb1cbe2b6c17b8aeb23392e6627d80391cde310406c835b06ba025a571d131044a3952358c70d26ca1b8c5cc44fb85ee2bac27d463395c618ca27dcadb188213ec358803906b60d7454781331a5217a462082bf01920364045835d069a0bdc1528d6f1d6202244b08c591c3a0e3caf94d2995b61ac45ab44fb8d62022c56d95eb18820d7417b8fa101b20aec85f8ac51a5208c427d8bb4a17f022c14c8bb49a53022c1ae8ac5176a0a941d7854d204d13ee1ad82a5075e15347d884fb1a513e8601c8c4102663e8411882bb1f5d3e8601c95eb203131ee372830b272e1c32358c6b105ee1b6a5e6ce5f2b16579a5c0cb8116ea2f3262cd52f293e497a625c91700f92f262119402977b108420d80308a9b17a486985e080730bdc9548c41057e1b6c01c8073081217a2036c38f00da05a20fed521200500e60648038835b0e3c1a0806d815a0ee201cd5ed18820d741af80390a7a083c22c954280734aa417b803905b202dc1dc403998820d340d6839106ba4aa417b83b9015a18cc93682a503fa31e41ad803901ba4eac036807509f62d5c7d88e732bca00440928f7c835b310415f81ac807300e462541ad98820d7c1ae95ed01ba57c495493ab2a6a21d429495eb06b60d3417b8105054a31ec1e381ad01b24b5c9a486db27b657cc1c7838d075e109425980670a992ed6a6891308a9b0f1c01880a90a9a0fd45698e73176a420c8398f7d1e320494ae04bb59f622ed47d095c3217d2ed662c8561176a2f242468bbcabe70f1c15294d7240a065401853db83b2535c1d78214835b1a1c1e3868d007a4f6c0d695f1884213b263dd1f918f557be99183b883f307e427d55ed98820d741af80dd09dd06b601e806b03593ac675895ed02663932af6c1291d6157ae620835b06be1882185c38106151c36198870cabd322f445f8030988357841db4aeb80e6042a565c69b0d422baa36ec5cb0db92b1e5638aca966f16dc2d88c40958b2cdc56244e9884213a2a5ec1930d2523567f781351ff923261c7816c9163018c21e94bc89f706440e4432d919222c4211832d0c3a13ec46a4d299a52535aaf3ce5f1d35579653e8ac5033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b92419c22b1026210c42587890f0e43bc00093d6901b04fc25c90e925f205c23f5c059080201ea3f0c0c1008e052c15d846701d51f6e21a84bb08491f6620f92b325b11f5e1fb92668f6700d43d947d5885e0954397863c8f9b44443698b7680c7018c2d583f28f6749f49c647b180923c4a398c5a322c11c3e2f7829a88d711ac7da46e7a6e2151450a46e58caa4a6a370c40307b51b1601a812d095a4dea35fc04907be4b3406446b185fe1b62352c2ff2ad919c635282b10ef221ec3e3881126ca24fc1a186710ab2118a334c2bb008e2f7a315c6af255d189e01f81d9144115061cf958d1ff1045e08b8888820304047e344fb90661f12279d2e122f21872264d29f0b0e493499e84e522510e0607280e90576053a155c43307fe113a06fc62701a7344c05a8cc11a260274155801301a613cc023801b002a344c1e883830d1e19f416882c50d220b4c152810b01ce11cc06f84d50a7a112c226940b0db64ebc21285ef0b6a00442db84fa81bf0aac02380d307a20a9416982c50216039c34883830cfa11cc22f8d1324d234648ca406d8aa601b2069c4c90556011c06f80d30702048c1e8867d059e0b14334886f0c56052c27183b50db61502334d5bf10de18ae1e88ca289930aac02380df01a611341c0c1231a2602c41c084c927fe18aa264cd1301620e0c347867d089e20f426485908703344c0588123006a022c34782d1059e0b1416982a7043e08fc04987810fe218ac2278415086a10cc21b829502e216d4a3984e70c2e23f42f383808c5700d41e88d130cfa0b44162869105a600441e785b70aa61b6410c8a590c562b4a155c3d1058a0b4c155821f0cd21ac401a91908cd30f4453242ab87a20b1416982a5055655441e882c505a619a4358c10b295119a61c1867d0d2211cc27084e5036d192e26f84728c5f17b4218880c8c5b08140e346278706346a2a4c151265913262db801087a302dc68943839a2602dc68983d109920e0c69344c9a5d632321e8c3831a26132401980b107a2100c02489971e260f646518caf08be08c404787830a9243fc9808cb68a93048c09981252652265c67f44d189a205640aa8ce524723362268cce71ad6054c91c8d00884708c49e343d185a20b3c16282d32a190e0e68984f3099216dc045868f05a20b3c16282a905a60a9c15282ab02160f442d88a2908660fdc22785290706007400a80890842108c1f893d302d2502c22f95bf0a1a193c071828b22da0a3c091947306e2071437e85491946491426943838d1e16dc16883d10b6210cc1fb844f145219f416286d907820e0c1f889ed28161414025929d043216345ab43838d1e16dc16883d10b6210cc1fb844f14520b4c162810b0992022c1e0867d054a0aac00993d307b6117c1c1858d253a17bc26a80e3024614fc958814f047e1524651924509a115260198c8c87071a3c2db82d107a216c400993d308660fdc227867d058a1b6426495650c4e0e0c10f8239052e1524adf84df0a831a2c16783130a81152629482d3058a042c33e85b70db2022c34582a7054a0aac5a980e30246053c048878321fe1524091845f059e0b4c153817128e64b8c65146278d1e16dc16883d10b62004c9e9843307ee113c34582cf05320a543138313089e19f416285b70db214fc15382a509c2137c1b783392b263fe2313d56505a60b14085867d0b6e1b64264808b0d160a9c15282ab2b7e1c840719493029e152650485150a83564c65b43d18cfa0b142db86d907821a3c34582d107a210cc1fb89cb07de0fcc227828f0432502c00e85052aca1434212864b0bf10f4633e82c50b6e1b641e882d302160f041688691054a445403289ed0a920864ab2943f0a82270c4e385bf1381152633e82c50b6e1b64169810b15a6272c2a0c3d3089a29621e8c5b705a20b1402583d109f708644e544f38162344a1e8c40508060b44162804b07aa08641e844c9816a02dc64444899852563461643ed8cfa4bfa1e8c5b70d1e19f416882c507ee1b642d88ad287071a3c33e82a9054a07140e3804b0b150e0659b8d2686ff00d4a8a43458a5e516a185c3f7087d027e12a8431013d0a7e029957c84af054c587423787ee446211ac2d1059e0b14169950d03de32320cec51b073a03fc1898689091103663f5801307f248c42fb83d907b6115490440c98b064b1a01cc039219902b67f0822b1cd500e662082bb007101b601a919f07a100e617b80390192036406e807324da1aec620835b06be0a9411a83af00da01d42f391d929ae48140f18bc907b2187411b406d98820d341ae82f700720324152835f06b61aec936806d00e6037406c8235015a0d1403a83af0d76067402b80ef1a5215142a481ea833b1aec1ad835d069a0d7c63c94d70d9a1b2ca64819d09e6272c6bc423587720e34625806705aa0b6455294c5006101b617b8aeb00d901e625f952e80db00e435d8c4106b60d7c17b82bb00da042c03c81d1881210141dd40798c3a102420285470b2101b662082bb01b2037401c86bb00da151403c83d90b2501e601c82f718820d7c1a6835d06b61aec93680dd00f20aec0ce95e107720e34036854507220b5406480d9054a13eca62861d128a16d41f68bc8833b1b2c34091d913962e640e8858c80db310415d807900da0374936835b06ba0d341af8235033908dea7983ba846b) (ReplayFast.packedGroup 6 0x46543c287830f761e8413f82530152054415c41d3874a113409883c1121209cc4a680a511ce2954706888d089a22ec818855311ce24244cc841b005e006c1e2841307864ecc06a89950a3e259c0e584f503423f620abcb4314963fb405893ad052a0a2c05b89a31232256c5bb8d9913a6087c9cf87810fe21df43c481d306f60bac65c8cb51b4e10ac0ab87cb03ee1eac8cc81f296ef0f047064b7580f614a4a024b5f968639e25a9d55d12110cc62bd8248865302544be88bb06620ca40da8966959f2b3c7184b4585f657ba5a1c0b31bc92b3e0f78dd09563282c48985cb141d249e493892f064e259a493c321063e249a52ac17d02f62662329c6cb05b20b743648652949709a47fc83b7074a268a4efc41d0af656924e9c3c3202525c62e383ce927f0f0480348f1883a08fc4a248c5a4da03a244ac477089a26da43ec5ed2a0e3442436c9d713be21ae1e283c3093a124444a93b313a51b1623086c4866322ec4be833113551ebe006800721b61e243d741bf8886021c25e95de836306c40df803090cb00c433681c3032d218e02c80552229208e16591a290232d7475147e9aaaa0c7c19b8ab08fcf00b408d835702411f8e2f784370c9d1f4e95f918683cb14cc0f247c7847a18720b7c16f133210923e0c0e7299e038a3d7c15328491cce241925b22291ca621b871196624524324470d897a161236ecff9044e3fb2351cf0b00223c6234dc2d50b622da234bceb70252394a336c3c72bad0eb63a982e5075a1f9c3f187c310fa0ac433687328ce316c42d9854b0e6e110432744f981d213e417c459b8b2208f42c54541849e270c2e289c689f71964115809f04aa000488544a39012128a265c3f92461118e37486ab0e451146272923a86f3292c24c849d176d0d0e4b1875b12bd0cf68e5802b02110cd617b81c48603115c23942f5871a0a341dc42ef8d46066c157934f1685075e35381d70b350bb615784fb219107d63e082b2837703fc8f2418598aa302417681f503762fd40c28b75127d061662a81bb17ea06140fa82ef18120db462b835717fa0de41c38c090d3a0bb415842ef83ea302462a8c530dba15020ddc18516ee31520c2c1f518aa30241768acf05de315c34b875b030a2fd4629854106a62ff41bc81bb0daa218c43287d3104646d4094870c837716dc2e585c50b7e2d7c6238c4d05ea06ec35d81df0a8a085411f858c830b31540c281f5159e0bbc62b8c5318120cd43ad869705da0cf461884cb05620d0c33887c7127e0c042fd8c47102216dc228867b0d1a162c1e48462867b1d6c34b82ed08b630e44628c5f293a1c445af8c470b6e16fc24a81b9189a29540ef8545287a16c463f843d27010bbe56781f518aa302462982ef067a30c2177c6dd0eca0bb434d86d510ca21b43e087e905622fd4199836916be09f417789711fbd1b762e286dd0d66311a19ecc0918aa314c3b281f505da1ad419e8bf5127e1b762db85cb0b8a16fc5af8c47189a06e430b9214867b03743d7433582ee2c9a180c49b091a295461c850f041d07d60c28c0918aa0cf462b81f5159e1ca426f8c310d36314c19a8bf506662d7c3b283010db91ebe0c08a548e530cf462b832317fa0cd45fa86ef063a0bb45ba872918a6311ca4e830190d606043d68b4514a907d662a8c09030a0cf462b831d05da138c5ba87af01aa2fd418f8bfd0ca21bbc5f38729188e07d45af8c53293a218c41c88f1189a077c18082ed293a21943e08d2100e60a540cc82128e53185c39447af98aa30240c28a5516a62ff418f87af17e92d4e19e8c5709c60a9c377833d18ae0c7424d8c31092a2d4c35a8c390d9a1154a808472867b0cf419b8acf17ea2dde06a87af14a92d1617b831d2532311c17680d5066651545678b5f03320c8c2e48b4492e30a2c5f3418598aa30fc0c284971861061662a8c09187e127452a818501ae2b3a462c2ed22f51ebe070849b18610cce1b481b485df0dec1d641f597ea068462a85c903ea2dd44b841f5a776315c0d085c905de0c7c1998bfd176219445f381f50f5e21b44628b758eca314a5a2c1f517fa19445f34b4384d6517a59ec4b309d50e1e1c387be80b7016c05448c7804a005407148af915e22d40d088c6967300b400d80e2966f0bcc1ad83b2966746b4a404b318c92079c3274b158b0e186a587d5730b620f1c01841f786f6074c17581f6961717bc3244b09a14a57147c74b0188ce11bc8e9466fa0fa41ec7e54569874a04c488445678ace19bc2b44aed84aa4012575c0b315c72b445da8e7495a32ed45714a21807e0f6250aca2114292b364e090f69597090c3104ab3806a4f5a0d6c71f03590836106923100262d923ecc4b70dd613b20d6d41f0fb206b2557c4b709d92ab638a871b249a161c23494bd11a12aa66368c6f0eb6305a036c45f00d900263c485ed0f9e00248774aa7a7ea30ca2e6c55d0b992a968fc92fa952f1b3436583ee951f4bd430c4a8ba1ba43ba53ec5a9297529e616582c702e128865108ba50e862e8a510c74f0e922f5250acbd9174e1d6c5eb44f989f20392258c04908da12c24e0c4b50842105493b494591921872468c243124909060a38240919b21fc4c648c98e2a1c6c8ac48898dd643aa43dc0350e3e507c30c821f251521d60e982732a5507d60e9827103e921ce2f795da90af12fc08d46e58bda)) (q (ReplayFast.packedGroup 6 0x288c4c185bb0b86282c48c828722ce4d7c4a089a3064325c41908d4685d7104c20e9393127e04ac0ab83c707860bac50c914b0b622b541688b31141625c44e2844d115d0bae49f812b04d2037c209841d2726055c1e383c305d6452c2d88ad5166226dc5078971115e11344d942eb882610749c9864905d64d7c4b890f2936f055c3ab85cb122625c448e49b39392172c4854971883a0f1c014841323da1ba48b1493f8256055c20e83c1082624fc6aa8971272635624b8c3c10786353c36589518b32196c50c49458782400249fc269127d04ae134812b0f9624fe06f88f0927b055c8a782f9122b1ba40b748e787823fba461c41d08360bfcab483b48d7b1af45138a230eb6268a457c8af13f627fc3ab89f6917f235c465875711a522be4578a270ec628ba457c75d0eb2288a44ac9bb139a1d744e248918dd222360b78a2b0e9e288a3f3c96f0eaa25ea095c269016a1f2c06f812a8f970f0468e44f5929225043a5894282570f040958e6a82df1f2c3a98765146504ae20e90e702ae0f1c1e184f502560e5c0b786170ca21bbc40787e322b20b5435585b5052a178a0b7c16f0fce0a5c4d147e782de1f9c3a28297135d1f9e0b78297135505be0b787530ebe28da0b7ca2b0e92289a095c41d21ce13d40ab816f02561864513829713461d6c51186dd8bb62712095c16f083a439c00d80b709ea055c20d83c10052104c01691650256232c36e9473134634249e0959b01d11b761e083a71be905be20e90e709ea055c20d8029082605bc8b2812b0dba1f9c3b487530eca234c4fd8a3321aa51ca3f3c617083a439c0ab87e7227a1adc44690d5052e269c3b18998911b106c1e0947311763eac14988ae8fcf055c1e383c30f960a2414987e30bc655242da47cb935e1d2c4d346dd8036107487383c1078a00b417c86ab08e605cc074416f82ae05bc14b898d0ebe273235ec69713561d5c4d346978eca1d7c517416f883a18640ab85db089a0a5c0b7876909ff1d944fd416f883a106c209816f0eba26aa095c41b078200b4091812b260a41740968f6a8257106c1e0802d024604dc09593051ef113d60ab841d07820f1430d861d22fa1ba427f894112921d4c3a5892f295e250a250c5c112790de699f86e90b09055e0ab8de483e7056495a41578786055c8094161883a25120abc16102ae05e605b8fec82af055c2268933138a09ec1378279131a254448582fb01dd05860bc853702c240720bcc9bb02ae24dc05b80771fda243c13c89f682c3104c4dc83c5078605840bc89c903e612449d989b683e7224424e89c882f3006c0118b63222e01ea0b0c161016e02bc20d807700ea05e47ed86d70d56139a0bccfed0a6610741e0841302f2356c6ae908f21123c7c878909501da1cd40ab841d083600a4209940d16021b741bc4179883653c43c587fb03e610ac029931925da05e443041f3883a106c014841319e633d479f8ad5281a40c40988ff882c302dc27a852916860f0475081610942335c66a841d083600a4209940d03e513d65a183c11d42058425080af1c7a02dc5a184f50a7a2d7475f44f59fda2d0c66b8cd5083a106c0148413281a3fe41db83a5133105865a180af1c7a05845ae8ebf0a7a2d0c0b08cd719aa0f1c1e280b703e641aca7341f39fda3fe41db83a503e6268a0b0cb431d6e14dc1e08ea108c20f045a18ea102ae1074017801b078a02dc0b08fed08e61af435a86b90c3e07347648e650ac2089449d44a19d6e394c34b888c82af1f2c5a187e71d6e14dc49f846102c2055c6cc416193ae11344d941578f962d0c3f38eb70a6e24fc23083c31d5a055c20d83c100360f140168473112a4a4408288bf0d2e13d497c8151040e399401b83cd09421fb423b87891d7e4c640b08e3c917f230c22688be912b048c09e8e53111b4f640578e3c8fcf055c0a58b430f96055c1e383c519ae3354835841b09d60f0c29e848107862d0c756853d112a3afa3e5c1570f961f9c22f841b003600b4a97813d06a603aa3f3d59d127d1f2e3e587e7015e36f23f3c21f127e4e7c3c087f1140a055c20d83c7078a1f9c4738cbb1c4632dc44648e7815e1f2a3f3c93f0fce049494a416182c213d23f3c3c31ad2359c10f893f02ae106c1e383c5232a117c3f3909d111b41aca9e47e7a7e624fa3e5c3c30f96087c49f91952a0a087c49f919508be0f0c3e58f291ad2359c0ab83c7078a41ac8c692d116111f2e780821f127e4e7c3be8789006a055c95b931902a23d6c27ac41b0fcd074e8be861882af074c05b81d301620f040ab8e0d16be074c00885b72ba907de2db83c7078213d448a85c70b96281c0fb8a1a82af074c0588b5f02ae087c14a8b77273e1e043f88035002225c448547ab80a64a1a27ac3c7078216fc2e085b9123607dc489437b8b7e170448d42eb883a104c3268a1b050e0ae62e5891483ef1ab42cd41d382ae274c7fc8b431fda0edc0e98d9903e72d0c1d280af1c7a07cc2268075081226644468ec521e212743318ecb134e21cc76441f3874a26320e9c157076e3fb47fc821f074a074c5a981571fda3fe410f89d3074a074c0578131078209cc0f98f1f24a6437a0f9c27303da006c0118413006a4e7ca1792970f063cfc3d0840916ea113a0e9c3b71fda3fe41d28b43017226341d281310782008c209844d1332074c0f68e0d273e) (ReplayFast.packedGroup 6 0x6642b38831107221244cf8c7d11190ae647381b503da037c017801b22b606d40f68157083a241415c95db0d79241647380df0491239e32581b502ae10741e383c1048a268c456896711ce186435e86ad0e921642473c3c10c2e26740d08faa915b055c20e83c70052104c15282f90d7a05bc30b893d0d924972446d26d0519203ea8f819b033e25ca328c3c10ca11d264c685db0d791b762ed89cc8c970f04325865181be3f82325c3ab02ad0e6e36e86bc86f30de4517876713fd04ae20e83c70782187430c824302550d0e00d802d01d10cce1e08c9919362322194c48d13c90ae6017801b0af6072a123c0af04c106d619481b50d561b1c20e83c70782006c1e28029082600b447e926d02e60b148f694b0836b192c19481b503ee05842fd8157083a0f1c1e083c507861d241238c7d0736186c2f1935d0ca20ccc15c87670eca27dc28689e9091a0d0c4ed42b9941e286c4c289770a860b9418f86a70571091e0ab864b048e22323a4c64b048e055c446832903ee192c06f815707820f1436486e922fa0eac69b464b848e242419481571346192c17a816e8c97091c1948909134606d40ab839b26ba192c17a89a68c970f041e28763133214344ca848d13220d0e35a864a8653091c0fb815706520d0a34dca330e9228ba1a1c24702ae1a6c48441b5848e055c0da890906861a6e48e875f12310d0e0ab80df048e06d4484869b0d8e24141e086ab12321d4c13a891f1a6e0d0a34dc90912361d9448c45638152075a146c16f13450a1e3a78a2a836b091c0fb8157036a158c4a6869b051a0a1a34dc1570d362594364841d08262324167826712b619343b285d712bd1a6e3a9895a8ac706d412381570782158c407869b0d8e2542407c3c10d92254234dc16f111a268a2ecc39d04cd158e12381f701be055c1e08023082622b414681d70152158c2ec8a2f0ece1d3c4ff8ee7146d17660ab83790eb61d247738a328ac7055c4d589a70e861d644d78ee7133106d612381f702ae06d4194c6bd051b10742ee861883af3bcc5768fe0836b055c12381b5054e0e5c40786ef05b24564355816f11ce0e9c4d141b5836a56e40ab80df03ee091c0eb83c1051a3fbc49383a712f90a360ab83c105190bd618188fc851b3fbc1d3832883af0f04124828d0d3625c449789432b721d3c4a483971256249c7f741b583ee091c0b080df02ae277c17a820b017210742bd861b036a07ec0cc85fb0782008c20980a90ac6075c2dcc3a7075640ba0ebc9a312ce25344ce81d7133d158e1e38413078616d42ec932521aa113a17ac57b083a1862123c1f701be107420d83c50ac60bec2dc824707660b64167839107161bec0e94247805a158c2dc8971069e106c1b0811f048e037c1e08e6b05ea3d42456c41d082619342e9861885eb0bec1e0802308260ee417a8125071e22b405481531de525c620e861c8b73158c17d80df0b720ecc1b2871f0782006c3e5956711911a6e20e85dd0c3516e606f82d9059e16e22b1c69b123e158c0ab89190e96514c48d469b8d36158c06f83c10d920e441d989519a36232234dc56301be170e16682c50b7323241db456381be055c48e89190eae1d1448d91bb123d0dee3ac899886f31d6c3b089fa8573158c41b8779056107de0b0894483b70b2488e41618b6e1074aed83c101be055c0ed86671a6e16dc2e18161078e0f0c0fb86bd02de23244b882b922962b541bc899c8573286c2e28a0683ef16dc06f83c102ae076c333865b207a0bac0b083c7078607dc16482fb0b620ae450d42eb883a0f1c20983c30d3507de06f83b883b716dc0b080df078e0f0c50c914b0b620b2416a82eb15aa0de41dc89a282c326cc4dd85b902ae16dc2e189b313760dec2cb80df083a0f0420989510cce16fc69b81f7134e283c5b4864d05f60ecc0ed8161037208524a8c157136626ec3698a228b871074209939312a10dee1bd85c3144526ee2db82eb13760bfc4d185c1121126ce2db841d2bb60de42dcc5bb0b72288a1bcc39f01be055c4d9837893770c0c17543798b6e0f041e28a230d7a283c333816f0c2e34dc69c837893671b4c0ab493f8d920d0e3749158851b31d47448e7b04423962143c343129907de1e083c3207a1664819412b8d5a164206fc26902560a1c06f83c3078e16b420e828d0c36186449f894503ee282c2dd85bd1446451448c41f78b7207dc2df9145141d24fe20e826902560a1c06f828d0c3618641e383c30b5a0f0450c8a07200207dc2e2914514350a3620e815702560a1c4d9861d12a224fc4b8828c92a30f0c1e385ad0782353c6aa89511ab10a360958157050e26cc99f828d136f00bc00d885b14be0712146c15702560a1c1e183c70b5a0f044db816f13a60a3451985bf20010a361e0874b13760a3431a895e93a7286c3a58a1e93770f043a586291236170484649b782ae04ac14383c3078e16b41e08a23143228ac3a789a30c6a0a444ad46358c6a40124d9c3c3078e16b41e0859b0c2e1ab435e8293200207dc4c1ca231432170e2e189188643256c4af875712c50a1e09583c106420a1c8004321883a576a175c41d22be1b643568618850f104c20e9393127e0f0417585970c9a481c3248397130617042df85b9141e246c4c2828722ce4d7c4a18321134d260e20982eb0b2e24fc20e8649072e481c32693930782))) (q (q (ReplayFast.packedGroup 6 0x814146c15704f7008c35e419b878e0f040cd819f12f2284c35d8592840b0a241468205057209ec159c36705f109ee15c897905ca09ec4bc80df0666284c3538157078224740d08fcf07660c1436f89cd056617543df8a27143a20e432b884887670f041e283b309431abc23943b3803600b427c4333878e0f041af42b981be0f1c1e082b90d5a1b742c542b9805e006c93681cb04f721fc4e64205851a037c1e0802f0036251c15c8333142607340e4885b040a289c13d860120750cce017801b14be49b40e242b9851a251c14480df078e0f0419982b906bf1ab42c9433387820d7c17c42b9851a284c4a381a312f10a3614480df02ae0f04017801b0e4e1aac1b5836d0666073414682b912760d7e0a381fc85731d4c1b589750ea60dac1b6802f00361aac19981cd1282068e1e081a31f550a3614480df0e4e0dac1b6802f00361aac19981cd0e421ba41e0894912f60a3450b860105710cce1e383c10b16164c2ee9390851b1aac06f87210dd228aa144c28911a60a3493688b4851b006c01682ad01c60a2446980231176055c0b988d70ebe232a144c0231176055c3b288ca83ef288c5158743144d05863a68a228047058406f802303ee0a2414b829912820f0400d828d064255640fe428d92820f04017835d02564fbc0fe428983ee008c0b083c707820f0c144828d12b60a6448c833305e60ed416a839105fa28ac2da863514310cce4a083c1064225d40cd8faa851b0a440114289852e008a0fbc02303ee0ccc1af829701be1c9c146815709ea0a241c8853d26b90d7e19981f70046058406f81570782006c01680b506c60d941af832103fa13d414486e9075f4cbc0754333a8a607da144c9370ec6250a110c35f220507de0fb926d03ee008c0b080df02ae0f1c1e088af052e0a6422682210bd20a3435d82bb0b2507de011816101be055c0fb828906660a5c110828d87820a32199c3c106c2088405a81fd064308149c842fd883a104c175c38d2a310a2614482ff003600b484542b585fe0e449b9873a85130bfc0fb80230512052c1da80b727610a260fb82ff05120d840a3802302c202dc06f83c1255e1ab431682b512f2251c50995210573068c7e742b587823824a9082938bfe24ea144c41b0512008c05a814e851304ec09e813f076a50ac1c5947283ef07dc59c841b005a046c01180b7235507de59c802302c216dc06f8157078e0f0400d83c5005a03ac31581f708de0a243ab874512ee28cc1c89137276a0dd414982391236164c50785ff27ed0a260ab83c707820f144bc8a2f05d21d2c34e8a37072244dc9da8375063a0a4c14482390562247419085930f8a284c3d681a110e907de011812b02ae2ce400d802d01d618ac45f83c112222d9c1d7831b052e0dd2095c01b052e025a011c157003600b41db81f728360d6c1b1812b083a0f040118413071a0e441c7864f0152075c4ad89650e8a258a0fbc0df02ae10741e383c10046104c1e181f707720b541c68391071e193c05481d70b6a256c4b289570c5240f4332909083ef0edc0b080df02ae00bc00d82ff05fa0bcc15a81f72ab22b8c110c94712861d5c4a041f7803600b41b280e283b71ad407541c18a2a1cf20b0c1c1275a076c0e080df078e0f041e181f705220ae405a8221120205842d684a12001058620e83c708260f0c175864d02c20ed215cc3c112820a3605a82219cd62b947f741f783820eda0edc1c105320eda0e0c0df02ae0f040118413128a07041b08365057240fc0ed82fb0441076e06f815703ee0a340ed42b987820a640fb9003051b19844a082479416181451341db8782400a0e0c94501be006c01681c103b60a640fb824710b624a4358424795aa2ac20fbc3c7078200bc00d83bb0b160af40e241db8382251406f83c10046104c81f81db03ee08861dc80ef071e0bac2b1895a83ef0f1c1e182c905f616c44c141db90b60bfc8af889d06e9070606f83c1052e40fc016836306b6006c51380e302ae2d8c8718a2307221d0c51541b5815a400a0b0c2c90b61037e0b083c101be4002095d0e301c5037e20e81b50c3204ac06f83c5038207dc0ed87cb22f9076e0ed83b683ef04ac06f82cf0771076e20e861d069e106c8a686fa8383107430e812b01be006c01682fd05e60edc1b080e2836b04ac0da81ed01be070415c85c30256342432881b501be0f040fb894112ea09ac0cd895b1a1a343c0ed41f784f209cc077892283b72324a6341c18256514c06f812b06c6076c0da81ed0c2e05842fd8157078e104c1e185e3038216d4992838d298e2cdc17181f70442285c505874b141d08860d086a70ace20dc3bc82b283ef25d44bb874b12f507060da81ed0c2e4d04095836301be10741e3801b0052104c01683910dd22cdc1d982c505fa47b491d80e88257194432581b503da055c1e081c103ee04ac110828d0d92268c35e82730cbe232430b894d0c8a355a110c6c70382194432581b501be268c139894d0442232419982cf05a2091a110c64b0256055c20e87490c3104ae0e0816102ae0f046aa8d53119204ac35e41f78ca2192c0da892f04f2268a0e0c6510c9606d40f683c1038224bc0fb82b91fde08847d542b9805e006c98741c181be239c124888d057210740e08618911b0ae4328864b036a05842fd8157078e0f0c30b899d134609cc32f88ad129a) (ReplayFast.packedGroup 6 0x246450c829d05ce06842a181a3283a27a4229877b0f7e20c415787030ac9068e22f834282df05bc3a2874713ed05be513875113fd047e06f815713561d144d140df823e055c06f844d1399043e00d802d0c5655b4087889e823f047c0ab875f089a27120a6c5cf0c99047e06f8156821f0f041e284e10941010e15c827a8047010c011814d0246006c01680eb0c56038a06fc0df144e1da44ff40df8ebe1d844fb4043a4da008e01181570d7a037c0a681c102de2614021802d0246106c08f815707820b9486a88f9021e33f449f82bd0d6e0cda0b7c1a30519037e01181570d7a008c0d189a68087008c0ab80df134e26bc3a189ab00860d5401180df0086269c0ab89af0e8626ac0ed814d0246006c01694008087055c01180df134e26bc3a180431355037e0ab802302de0a1c0ab81fd0046076c0a6812301be081415e8289066d0af60a68123003600b415e4205829a048c06f801b005a0af439341c1829a048c01180df02ae006c01681c103b60c8c10281fc8647055c01181c103b6053409180df003600b44d389af0e8626ac102c6ef05ea0eba0edc20523cd07060118157078e0f1489b81c103b60de44d3837b1355076e0a6812301be006c01682f503b507060a6812321a2106c016811f0382046a0fec69b0eb61d3c51b41a38346010e06f82f5029a048c01181570782006c021872706d20aec1b5809703fa1d3c4974043805a048c20d811f0782006c021832306d20aec497809703f90c8e1e08f510782049c7f74043854a1adc49f802d0246106c08f83c100361d3c102898909be0c8c07282f700860dae15286b7127e0f0400d83690576025c0fe894883470534091802302ae006c01683c301d6038c3b8835509be068c4ca849113310d560a683378246006c01680eb060b1ad41e083c508e50af626f80eb02ae053401189a705ca137c06f82f50246006c01682bd01c90bd635b86ef06aa1c8a15ec2f70d6e048c20d83c1005a047c4c283230512010e89a8f6b0b72010c0928e8885130f0400d83690576025c19b41cd8d6a46020d1c7670eca27da0a6c1cd029a068c144802302ae0af435e87650ece138c4fb42bd839a05340d1828902ae0af427182e585ea27ea15ec28d039b0af40a681a30512037c0ab81cd09c6118c15cc3050ed21d4c50141cd85ca07340a6802301be055c1e383c1005e006c93681cb05721ab43af839a85cb055c0a681ed05ca0daa15ec371029a055c14482bd039a0ae43af802301be0f1c1e0802f003652cc356839b8736162a1b8c14d02ae0af41b5c1cd05721d7c1d941cd83460a240e6836b02960be21b5c1cd029a068c144802301be055c35e815709c60dac35b915d04090cde0fe8942839b008c0ab81cd0d7a07340a681a30512055c271832185ea13fc4fb42f58ed21d9c5114205840a280c3a789fa840b1d9c3aa8a32839b08140e682e58512068c271814d02ae0bd4172430594561d544fb42e592321da448742bd8d8e068c1e383c520d60ace16288fc839b081435582890346138c0e68553029a037c0ab83c105661a2c686872306da203a159c6ab0d8e0f1c1e083c520d6456423186ef0fce06847e1831f12fe1d544c44205839a08144bc89cd056621fc48e42b3829a0b9406f8157078206847e782b31f6217545138a1d04fa195c52642b382ae19845134205839a05340d1828902ae08143af83c112ea0cdc0d0814b1f8508160a681570ebe13e20e6c14d03460a2406f8157039a0f1c1e084e3040a53644f98767141d081619989f30ed2282a0e6c14d02ae0734509875f141507360ab83c101be0eec011814d06661a5c1cd414d8046037c0ab83c7078205340e6859307761acc3a441cd804626740a681a30512008c06f81570782268c0e689ab0d7a17fc7e78205121206840cf8967056624ba102c023119907361e383c1078a138c4cc87510ec626bc4d386c908c6346c835414d851200bc00d814d040a0af41b5836d0399081610282bd804605340ab86bd057a49b418242bd805e006ca20420583460a2401180df02ae138c4cc89a30ea21d8c4d78463134d05360d182890046037c0ab814d040a138c359872313321ba413dc9af0ea2268a102c02301be055c3a489ab0782400c38183c720be162c35686d3134d0536144814d06da08e401180df02ae0f044d18749207d053614481a3028a008c06f8157078e0f04497814d040a0af43a4858a840b26ac0ab802f00360dc40e28a5f134e1d0c86889ae829b05341e383c127460dac19081b483470a2401180df02ae00bc00d820504f626ac393836b06da068c0e281cd0d66297c39089151345068e011827b1356037c393836d125e0dac4b383c122a2068c4ce427b8046037c0ab83c10ac609ec1dd899d0cde1c04801427b8782055c06f856309ea418c011827b066626742e189090342067c2b345c38bbe26322b3c92f06ce259a2b1c56304f7055c37e827a8ac7055c06f83c120c61bf493680231346037c1e0802f00360c1481f8239136e0732182c157005e006c3a4898d0bbe072a102c305040913e61d9891889eb3f3c3808fca876721fc4e2430582ae037c1e090030e023ff2102c2890046037c0ab802f00360814182872706d60db41d981cd0d66224439043b381be1c9c1b68157078213d40fe83b289eb037c0a387268767250c3b28940860b)) (q (ReplayFast.packedGroup 6 0x150e11f871526bd144e1e384c483630c84326401b803606c2288c01b10c906fe00d81be89ff006c93044f980361f6227ac01b1549134600d88888993006c90e44a1803648da245c01b0c4d078600d81e08203006c0804071803601c20a0c01b0281076600d81d881e3006c07841dd80360772231c01b21ed114e00d95d2884b006c958441d8036144220dc01b2ac101a600d80688387006c0e144138036190a065c01b01950fc600d89ec878f006c37543c580364d6a1e1c01b25a50f0600d92c28767006c87643af80364a4a0dec01b03790e6e00d8424818f006c06341ab803606aa018c01b00610e461218aad0c3d0e3e12193d486f711841e5433b803643dc4e0833a86f321740ad432b803617bc87b8445010a558419589c10b3e0dc630c95dd16150dae365950a84bb17bc222825d2726167c195435d87224d7202dc16500b50d569a4846d02924c9c8ed433b84924d32199c99708da05248ed92632b090cbe09b91fa8657006c2f78445010e2b3492e4039820e00e2191c36928a90c860ef85d322910c16916917e85ff17c49388c1482ff05fc5798b0d04e62c6a0bfc17f15de09d457c417f84e209f4589417582ea05fc0bd817714790bf604484c326110bbe35c91c885cf0e149fd9371038250f489183fa858305249a48085097203ca15cd5291fbd0ace2268ab481e7006c05f8041102a046c97c817114f203cc07e92910582038a146c053085648d400192b6848f1b4c62740a7803604fc25c80bf260a4be4874804125a613ac053851303e729e49f0817083d7517495641e98036078c0f480308337006c8f195b7062505ce5ab91491395058623b842709f904ae71781ef1b9d047e09292532add043e09291b681bf015c0f5402f88660fdc1f8957707dd00b60438264805304cc0f94023874a46a200dc0230036037c0958029003600b43528a2e805b006c0b989ff078a0f0c01789ef276600b2017c173003612444ff402d893a229a014c02d021e1134014402d805a006c017812b051a0a6414b811f123a251c0cd816127de0ccc1238fb2851b0bfc1c8832e82c30e4417f83b482af055c859904f0cba42e20abc157209a195482841578cb2198c85a411f883a0a5c30e4043859646ba016c01b023d00a61e283c305ce21b414689fb09164ecc4f5401b8086043c226815705720584191801b0086043c22681570572058435a871d0675006e021810f089a055c0b086c90dd20bbc15c8029003600b4393830506ca03aa021d4530d560bf40ab8173008500a60148173889a043a014c35d0dd200a415983548053055c1ae86c9083a0f1c014841305720c840b991ed11920caa1aec15702c2055ca29804286ab1b1c355915886870d8c9d6433ba77a0a32190c2c5059e0c8219bc255057b00d494b416182c228cc15e8a2a865f0ee406f42ef878e0f14177432b883a4eb430d8726865301cca0442fba63a211c30441738d6624fa087c10f0826113a087c173021e27244e289d10e96055a087c9c5021e05cc4e481570eca263414c82fb229905ce0878303025623f44e6410f821e04ac4e6410f8652272400d802d02e6043c462432992162714017801b0d9e172c19485e9137e04ac4e681570eca1d2c4c689d1072208844b581cb26890ca64e2815702561d943a589cd131a27443598323872224fc162832181a609a41dc42fd856624fa177c2a50d6e1a4a176c6e929e90ae61908999134e1d8c4d1404380860ae44cc42e7851a21b4a0e849706510b9634c85bb0da905860b087510e9627ea0b0c16113ed0af63a5876314050ad61c780f316e10abe7168dfd0e123872149c03525110a36436828d093612644fd428d91360a3445140df81be04ac4d5411f8256047c51b4247848e251c1498940848f091c30186011425066e0cc819a853b107c4c741a185a60682021c52900850a3624b886a851304943d74287878a1f6a13dc15109a10816a6e84c883fb0cec19741f78ea632120fac42729c9076e2599496839300d41e741c1880a2882031c43d00c504ae37e812a834710f4a8841a185964aea0cfc12927b105be1df87d0829b04d4a3b412b82ae04ac457844d025627240ab8757138904ae0d182ff0d8e047c1e383c30256230c1da82cf05aa0e441c582fd22b249b44bd89890b6a1a54356832b13a221fc0a6412b82de1134095414d9456247c50f8a1712f617fc17381a105d904ae08f89d103460bfc8a6814d028e04aa0a6c1a305fe453414c86c7004609a406988f1063a107420983c301de0a5c88d85b7056a0534011926d003600bc0e481c1138a24cc04e890b0bfe067c73041c192aa244c49d897305ce0bba0b7c157112a008c0d182ff02ae047c0b7914d04d2034c1c886c7083a106c1e284130786070488d93b30db6175433b87770e76147c32680f304b107060d182ff2ada055c08f816f07220ed400d802d0382076c1ae80e483b725bc3ae897483830ab41a141a381be055c0d180df089a26320d1c9990eba268a0b7ca2b0eba280a08fc11f02ae1cb40fb874b0e8a28ba08fc157023e05bc08781c124da076c4bc86a9223652bc2db81a31399076e0ab816f021e07043508745023e446ca5785b7138a068e43f85d5034507064f0874513b5068e0ab81a31426289c4bc891d143a0b9c0d08629109207d441d41a38d821d1437189751416) (q (ReplayFast.packedGroup 6 0x156c7e6493ba5d2114a49bc153292124ce2ad85591f9913d6237846709e924be15094ca85870fe42d1843d18c6132a0ead36b20ad013e11586590bda0954218883309f643bc52b91730186505431c81d50b3a013c1c482c28c5f1e4c317492b8d961b1c2f046978e5e14c434b49299fae04cc73146f78b0e4d9a34bcc710dee45e434b8756924f2a5c6b2492380664f3a053c143253e029a490d4ed22aa4ee21c6c03527a103be077838d239d1ce697087390de60e6a48fc035273e4dd410f81230c4251bca1a491d876e18a460b491b913e04c4ad84903847e06b23b3c13320351d7611391df273d1d565ff832717ed1d362f885b4873f30741cf874d0ece1d54640474d873e3074613874d18451d3e6018c4f0e9e314a3a1c41f096e12d42c286188e7f313c629874318a11a5e39f8739058e19dc36c44459fb6493212fc44504be1a5a18cc3190eb90cae20a95a084bb0cac12e438baaa60e2a0b9c5b702e506b666581ac8ed344443b447518af61d421c8d55b07210bbe36682ee834310ec0d045518ad61542062c4bb01890eb6044920c801302040044381808e0e021bec37d075906b60a581ac91ff17ec5684569844e15a2338c2d50ce1122e02b848a8fab197c3ea462f810218ba373c6e727f50506044814088f70b7423d4485890a1b6a23dc2d904c20daa062c0c508f51a1e33c86870e49086e16682dd043517de5a485f716a111765de845c84ef0eac04d426d85921f6a135c26b04ee23fc136890284ef09dc138892084d724b4483826b129516ee17585ba908317bc38a830f1081246648c8f1702a63dea48cc15902aa3b4a489cc6d122631ba386c4bb0e191da642d9117038d1d8e48c876315ce1d9c55e47638ed21d8a48ccad915ae1d9455c491594ea2a4c13e8a8c92271d0c638431f97222e1c18f8b9e921f28ec55b8abe8fd32b0c5608743157d1d7e3af8abd150609c454d475f8ebe09d41398a7a8ebf29dc13e8a948ebb0e5ca2291208eaf2aa43ab8c730eca306a3abc75f0eba1d5c60c43258fd22a745518325153d22664ea89f909362262420c4bd2969057e0af90ce8f5f1b34a2c45cb8b8e17145b545bb96620984327439d984616ec6104109841e4692015c0472956072c015819101c6042495e4399873a0e6432744898d6a51aa1cfcc1d223e31b43a78c1683fb1ebc0fe85cb15b907f657385c715bd03d61cf80f503fa2fc41938bf883ef30a4244884103ee1d5c615401980323efc8b4439f873e2fbc07a482f817e011cad980ea866720bc19946f98df20c52485c397288a0c52484c0410276025a414c2db090622c20a6c705029a0e9c0a888290691227e0ac8131113d24162568888868b1e0c87f87a10efa201c0998159085e0d14a2b49018f3e1e743cb878914c123e600292b491e300ec40748e780764ba440748d78d4209fa469c159230d23361db8afc91970e94a3c48bf917e39b21a2c1670689232615b8214918b092431048c380c6448c1fd82150596120a45fc2231fc521ae4358d92917704dc9d29101245d22d633a951c915f4d8c3d683130e2107660ec8214915b35fc0088d9e914f12b40969382914712e4231489f8a6a4b2a1bcc379218e000c92747638ec62afa0adc05302b501b630c806d09cd0976932825c8acf158c2b3489d875614e40c6415ba9f2056a44dc033256d22561d58539182d22462cb842724f122361d58283259e0632444c1332b691f163e2878490eb4d8c43a487fa54648ea43ad3cd098a19ec2c8486d813202e2435c1ef1b05219616891490fb5217610a817290931cd429f4847818202fc262483b936a26c424689c6907301d452c4837811220c60a78a80901f022405f80308fcf16c43edd5a30c991dee122877a8fb31b4c3e8cc6d089a313a3e5c08925ee0e6a3e2c7bb28f91efeab88fde8f5f2a0c53f85c515091eb616a914916d11dee2c390f28ef313e45c147618bde090c58a475b9a2a1c723a8c24321e508e604480bf04d20e0c025823905761c74a6f857526d91d262c386e88e8f04b46d5473d8456374a39dcdd3044e3752391c46d25591c76a4f921b27cd0e46926847108d24a142c383908ddf04cc098906c8dd7089c7f946e98e3e2b2a36ec0fb14b11af623792d889632d7475c438b8fc24f9ca4f94a086ef11b425892ac86371c7c0a5824305760dd41bb838b06350ea6982937883e307c41d48284825f12b409746b788ca493231ac5f30c691ac60f48b0e8d5b087c04846a98aa60722353c5ef05363fe2352c4f71fe9128625081708a434e140a885208d4307b413e940500f51a6e1258a908d3350447d546978e6e193a337d189073519466e2855b1c110de602983788c97265c03a83548c8b28443c5464388d20f021bdc55906f5158e22085628c6b12f41cd462d888654c22fbc26b17c1069612181a48ac712f42fb839a86770b7c16c81691461097622285ef04ba118c9c9833b2736158a199c085066518ae22084b3145a02141e285f702922c049a5432b8bde0cac22293928c53164c7f683a71fbd189e25984430735187e5ae8e708c17103c305460388d21806a4f92088bc7117ca9445df8276177605f92f90785170e8b98255266516e66e593471b51167e00b932a8aa3167c2a84593874a47ba2c5c27316f1159e220939321ea0e6a2b2c135025236ba2b1c71f0c31) (ReplayFast.packedGroup 6 0x39ba3b6c43307e6458400993d2813f2044757403d807a027a374c9c30e72314a30fc08909721284a9992d68b2b10cc1fb91e9009600bc9e9857508aa120c258c2db0b5e4362257c61f1cd90a062588ea684fb03c4085403d9b0a38dc05b8281081200f42bd820b0dd20edc733862304ca095412bcbe5168e09f45ed403d8502095c9fd85a1007a25ac1c28433081202dc311859504aa56fc1078689096a09942fc839b011222dc3b642578502102405b859504aa1604adf82571d523a5475286592bb218bc3c884af0f76391c8e681451d15095e12a862308ca3aec2e18ff5028a05ac725826504ad165605b8e66850338dc05b803d0c460a041c293fb0b2a09943038453011201f445b82550edb237c31dc1590c75181e1ff95be850302dc14087d51cfa3a9c752865d2bb214cc3c8880b1d5a0eac369872f0ed90a0614080b70c4612cc21a853d145a0994227807513b639f46648ea704aa19744ac8a4f17d60e6c24c86bd17d10a0605b803d0c460a041c293fb07fe181c3fac59513bd181e311807d005a09544a74281816e44e414087d50fe90a0625984350a7a0a04736860721e2195474247f59cfa3aa47538e951d4a18bc3c684af1332051472347d593b23a0c2328eb88f1b17b49009107000255f442142819d063b041408ea68c0f43c44eb94071d0a15643fd85ed108a1fbc30383cb0dfa1fd204fc09f1b090f5e20183d68c77054c725409f816e38dc04f84092b7e399c31d93fb0b2e39c4aec879110a21f5473c463b813e399c20495bf0c76278412a84310f1a3a947568159075622fca0c463b8cbe18ea3c6c25521be1e343fe91bd1ce127965ae8e7c93c3396c2328e5c8b9b112c632409f8b9a38da003c1ef0cba08940038001013d1736739862313b644e44f0865d13ca4fec2cb8e5503de17324f2c9db1cd9278601d807d1cfa10cc1c293fb07fe4ff44efd5bf08a5173673580370b99001e0f782550cba089400349db9ce627668788e6693af39ec8788e9a93ab12e44bf49d38a7a2cf2268c53d0ee6134459e49678cb2259a3dcc65f050517662ec851e8c773afc7568465a9f245ca140c6590bda095402991730c761e3439687fd275214720d3c433010a011401783f727a64ff423281012b7e120a003c09f0502001c0d387b88bb3176428e49d1838210149b889e7154d2736105935092af45c482845f78bee255a4e4d3fd11e127160a894308f4b294457d41d583aa410a381cfdf0e063fb219ec13d0679069e3d281a686f71fc41bd482f827a20ba4e0c563243526fe0a994e28007054c00149bb82a64cd2492c925287a4fba4dbc04901ae0f624dacdfd0ab6370a3bcd41323fa1de24abc95716f926ce25f839a933f088c6df4957967e2e7a4aac3e90a3924fe77d825520510fe61fc84bd088120168e68df88ebb0e943ae47afa772054c4cf46c3824a36aa360c615174118f636086c30c79189640386248f3312e409f85dc8c4b129c31289d88acb15946fc81271b691e5e1db839e8def08c46e346378ac60fe422045df989e2554529452189da54d43d791f888832e0c2c48471127e486a208c4bf0882177a0b7c3bf095a01fc2f684110f3205bc42687fb0b3220149478637000a11d439685208d7f1dfc3cb94a72685132e02491a72a9a1bdc07541ff8b0607fa17fc6350d7e0bfc90d43f988d24b320ffd2850f95036606c843d07f22a5c4ab40d988820fe426585a3152e11fc23c80d90c922da439a81ff241217924abc3f912ad04de119813693630fe488c856d12da021426582c30ac60bba1bac4bf0bbd081e15d824327ce04f44178207182a4f94186871b06e92436973890d018520be15d882e867b0aec19e94fd25f234d464782e092e325c4a7e484b96f2025454a443b8cb2478412a884b0f7a4732200c43b08024fe402c88e68fa704d429787d28b8719642e1411d897e04724d7c1ef0ab652523e9c1590fa65762027c04f1e4126ae4fe840f026d1c0e3818705209d269e11391ea809f42649eb877d0f121e1442887bb1abe013c84c49a3845625ec047499fa1ba030a4cec2551ced26668978ff704563a2a438c8711cae39d2180d291060203924a9c8b10542254a4bdc78512f61df24cac22723be024238ac7150c39191632291729323095480d48f9a93645fa027cd63009d000e096930d000623e2027c04f2135263e14f87ec931b04144c4c03d12d526161f4864892b70efc4ad48858066221248fc77f0fde247a4c1d32d012125fe09f8964801b08c4006930c92fb41349b5905092f71eec4288789009d128625090e892f32aac3be91fe92ef052c33449758a6624020a2c4b9028a25c48744973806a056411383a50262023c3c187a1228d25c697c919b2905128625c8089008e04fc97c84a092df14cca4c4901885e12bc093890092d7082c3f54901920252424b3c5ed05f525968f992f9294605c24b1c2d305a201941f8495f88c24bc2497c3ef21b224ba317c3bd0c5e57624adc62f22e51de62368778834f07bc2ad81a692af03640d14955892a30d24a8c01f01d525360f78e12865f0a84a5f80ea826f04dc9f1832e929719ecad34779a41e304c2ba91f9008a02140a48b6524d61de24a4c15928f5251e2998c3c928b129c4444943905a516a3d3c64d07324502006c00d0f4d250616d8196927f462453e493da106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92c4fc8e7513f722242568f5693f304f4a4f9329150e48240998cce93e7054ca4492ef0185279630082550c46026443882511fee0e9413283b716f118069b881c108d2117c2a984310bda10ec41989c913ca38fc6618cc10c0127964198e68847b1d6c11e4205811602640a189f104091d6e05986e4847b023411e875b1fc21b94046807d1a26188c89c8d3d2b96412c17389b396ba41023adc23d011a01f468986230eb6331473d8d872b963a0417389e48eb708f4046875b1fc1212e21a89b28eb7023403e8d130dca070422f92f11fce3454ae54703880a01f468987032b9610d467c8a97051a34ea381c1c108be4bc47b182e7051a410a372c08d1ba51a263bf89f2847b1a2411e808d1fca44e46e94689811a399c046807d1a26188c34486e5109603c43818df11a863d9c9b881c1051a484c2ba8469208e17ac34982e7097a31da381c5ed24263d32372c689047a04cc29b808d1fd21b949b88dd28dcb15d42a98d1309ee1d6c7ef4689811a1c0c3448405080637c46e086e51bdd1c0e0468703109601241ec8ae308be22242568f4c909740ec7ae85ed24251c0e0998537098e023403e86230d1201241ed83d915c6117ca0b92f111121e0c42584a521fe10d41cd84d30a8e17e4a4f87028d1340ec7db86891fd927de27b8fde9097154c6898fbd20aa34fc37284f71096414a37cc0451e26021411b843307ee4f4c01793fd08d204040648482823704ec05f811b0df251fa481c08d10d9200e0468e668f27026426381428cff0264160c08b017108f60468fe0847314cc29d8537216102363c985b7047209a405b880313c202344ec86231bae027411e867f096614f421a82c1145a06dc38985d908f2240a33fc09913ee06b40a2867e93ef27dc25c813f017e1e64982811093ef37744f7d5c51b551e4e40180b713b202643c949bd828a1e62401c0b70472324c4de82690706023423691db2b2a15d4401871d255908e605b8ddb016e08e44ec91711bad27860698c9893b700446fa4239811a02dc11c82690706324c4ed8de0847326f404680b713b217b432a8c931bb627f49098dd5047236aa4dec08d016e16046ef49038b0a552a41bc3f708f2278217fc09121ae26f2046c9d90132023405b879313b2023417f80b71bb6377c6df88370f62378241bc6891bc90bfe17f80b7011a276404c89f10f2700446eb42ff811a377c89c89d901323dc2046c9d9011a0bfc05b87159bae45c46ed42ff811a1e4c4ec80b71bae36fc2ae9031192604c44818dd4858356fc05b840a811b1e4c2db89d9011609a43118383011a10cc1fb802f152e0b04024858327a60f6c23492852a021c5417f876d09060b6c92542ff80920f6c54b931f106e0bfa38ac23f0e290b06aca808d93b202dc1608ddb1b7e04cc04642c18f2602dc23681eb10050236019808d058237624f6cdc716ba372a401cdd9242236aa3c9c79313b2027480186e51f551e4e2db862300921e4c21983f7005e4f4c1ed8469245615142a383f321b200742418c770a0a113a3c9c9d9016e27ac90894070ff6200c3bf8793263205444f690e913de373470f89f380664d0a4f7c9d90dca36fa4f6cda90dca36e24f5ce150dca371a4f4c4c1098616149a649e18b1247a24efc23929060b7c166810a80cb0224032880e8deb12fc37a8a0893b708f4ae849d9816a02dc6c249d7886a0a1c06449c98252054ca919488937743c480049afa48a48ba4c7c65f18b519fe33f831a92e317b4a1147a79fca0f9c7f1436b86d61e9a268c43509a1081e1c8820692d704f44b84225844a26ba079c13b01e51a2601994e081df0a4407742fd8d120bf23c6cb630f191db61fb876c90e309a45c4467d84d221c2195c41f065503c633e80f0814f4a8c05341a185ae06824acc087011224620a6c13502990eb654b83ac81e7022407940198552006217ec67f05f9016e221805a801310c40044843931e48820b7c65502dd19de85990f1213119d64218dde878f0f1c39040f18cea19ec33b92d480cb03c403248bf94b203ec07447d58faa387243ec0490dc2180c9e9485b88660ffc02c89c89097180c7ef4815a2fa186a14fc77d053e41ca36ec78d0dba0392400cdc9006637ac70f8ca51942268a2c1c58308e2469a3eace0f1002387a3d2d053208a1e948de84b929e21fea3d2d053208a056c7b2478d90b63f6c07347419bd237b40ad8dac8583545ca034143807a13e44f88741028612e49a482c1102a4be429e8b3d06b2221a3a0c0b31b7e1d043c692a30f4a054c6d547a59bae24346f0478d9b5609549a480b50c46375410f83a504ca192a3a0c0b51ba5192e18e8153024e1e94599884a89f31f54102c0b31b36069e0598ddf0166069c1024355858210d43cc4205ab5602d49a4821f1bae374c3c68de0834f188c32584f9034e0d54a098cad1bfa384c10285c31c5913e6325862309f2069c42144f98c96188c1aac0b5241e504c042814906aa265c23693b1169e1124226877309f245bc3a0839f1fd9211629994428fab1f540598d9a8fab02d40598ddf108a10c43ea8dbf1ba6095432e92a303de4d24053821f137636aa3eac217077636fc3ea80070cba07bc704855d16dd1f566df8de729721f547f448458c4602cc0d38ddf1ba6210e8788dd8902343c470a47fd9f722d747de47d58caa00dc43e403d807a) (ReplayFast.packedGroup 6 0xc040865904aa10c431180991206002401e803504560cdc33b804f12e2165c9fd4009800602042f684310a6e11844e480091c7e19642f68255086200d4115867729d233dc4d1400980060204102890300760f24046823d027a0dd441782bb094a12fc197800912b60e143be937d1d490dd632c82550c4602641328aeb04962dfa11ec0810cb20954046862301320994126867d16fd0816253862e81031d6c040418b982a17e2040c08d1fd2026410284c7007a1b94046807d1a26020421a853d09660e6c516818b0246049409887731fbe3d3427a80bf25f2153c8df920511e1062e046820501020264263803d00064dd43c285250316117c0ed8fdf296e3fb20c5c8610005020604c8205098e00f400185ed077a023421880810316048c09281311fbe08f47d4856104624d649ab87850efa117c29287cf0c1a1294a32423d811a02640a28f4c8317026410284c7007a000c2f686e5077a02342188081254e4dd43be87830ff21f3c3d084a50eea3ea411e845f12fe3f9c29981592b8a46f40c58f65131a3d7a11ec003040a02642638861007908160468e67011a3f940d2d17100050326347922a800f4cb49ac4003813208f40038003034a081406484f90166380a064c0070006032421a82ef047a069410292a304aa131c29b88d5016637d46d883a501350bbe9518374819308f40038003034a0814064863c840b188c17786990b2a081405985c285df02cc04686230cea021421a8635008208dc1fb93d3005e161c2b882ef042e565c6558a291395165695186230d3202cc29b85950fa6180423b8df68d3310cc1fb802f152e502c37c41a58006022c00380992b3e069405981a71c0518f605992a31bea3814701853302b224040538db0834b001c001959f254608f412a8537019210d40598df5074a50ec1ba8db081934a8c0598df50fa63812001c007047a000c0d280c9137608f400181a5000e03247fd8007047a000c0d280c91ffa18f401d823d000e000c0d280c904aa023431193fb07fe0e143fa802d0c0e256445b88de8c7b08f40038003034a375c064c0c91512499c92b83f70b87383c8788e1c8193026401e82550c46240c89c80c9201243c47d88699216d165671290f11c21069604c8003007a001c11e87b10b2a15ec13b820b081206942e18fff2b7e3ff22e1c53302b257643c787a111963fba2cac0070f620264001803d047a09542ca84090c7a170c7ff95bf1f9641bc840869984460eac4c745c38132000c01e85c3047918f63d88099007a095463085290b863ffc29e908108020eac7bc8ae10135170eaec878b0efe1a622cac00704ef1ec46eb4003800e08f404685370b2a000c13b8e6b0c46001c0238537047a1e4c7ff8dd7200210d48788ffb27f60ffc9fe87bd1fde090c49242778c46026413282550af609dc6c5820b034a3a241d28ea1053f0edc32f8be284ef15ec0238dd7041610240d287bd1fdd000e11e80070b2a240c2e18e6b0a6e08f4099800304ee3ec48788fc884ef280414f8884800704cc01d82550c4610cc1ff805927fa203c0018f4904ee3f4a001c431044628040018f7c8b8708f400385951cd608f400385370b2a240c2e181331ff618f47d547bd84aa089c2de9417009a2a2a3c9c1330a6e0564aec92f10c021e3c3d081668c7b495444245c384aa0e1423a85c30c023a642008ea11c8a0eaca1d4601886205644a195d88b8701649fd803b04aa04cc9749007101e0eac04d8f508b7b04cc1d28227132a505c3c287830f761e8446b4595811a02642ca8a890171165612a8623120603242ca90f11cda43c45008fac8b2b188c12a8903019201247898e731f62088ca0b877d0f1245cc80640c9838211a4202937100923c4c21993fb05ce2a5c5149113129e03220d3d5ab0285001e00385bd0166375a003c5bd047a095400382410b02069c05985951c3e3fdc29b83a50fa604d404d8e271b72050621a81408b2b02cc2c081a70482095421886230cb218046fc83a50b8608a4a0c8e0f02a2054c2ca93471b69180621d85370bda160412080410862188c6fe90f11bee10cc9e9859508be05044e48daa800f16f4059823d0b7a001c04587931bb5001e05985371bc202cc21d85ed086218046ef80071b7d180602084030dc225b422f89c91baa324c64886031b5516f611e86010c7a400c04c803d04aa10c432c822b106613ec33b855303da25c42cb85bd1bae400420485e48cef213442988510efe1ef49bb9337012118f611e86011cd608f43008dd7200608ac32c82550862505c3c2877d10a21e2431e897122e625ec2cb93fb1a99180612a80990c0200f433b85810faa154c419880122724062400ce1f1c5a565440847d58b0247a48ed937107ee1f5233bc0990c0200f404689e51002154c41989eb22721b9c33b49eb811a20042a988331c3e38b4aca90f113d520068ed93711001279602486e113e2154c41990188c0314dc300858112064dc40e085530aea117c4f289f91cea070422f93710aea10142c0862325e240848138d2b1a5a10d4878871d201e27ec9fd93fd043e24924fcc4310bda20cc4e48cc319821c7471f49e584aa0234311809904ca093433e89e48c0309540468623013218041328ae3049627965bf86590cba409a300c903038211a422f93710a6e09540468623013218044f2826515c6)) (q (ReplayFast.packedGroup 6 0xf44044800326e2070489c855308be02dc6a290510a6e04cc27b92f11fbe415c30195251095030e0619034805300a433f40c389721e641c585f5073500a601480c31bae10dc1c189df0f32376c0a184370f3203c42c080470a6e04cc2b794170f0643fc0c581a516da154c27b8dd4834b505c3c190ff0a6e117c23488892a52540c64b83c0831704cc0c583d8828703c421b83f7260e0bf454b84690881030e00190050006277c06187231c41030e0018537026637fc11984f7282e154c3c1833f21fe178a014c0c3005206946eb80990706050c1bb8ca71c1e069c5ae8e1a834f022410283b30ac617d490d41a58052030c29b8133034a381c6e286510462485c3808e0c834b0e0c0d281a7028604cc29b8437011202643be878321fe06a48d3855309ee08141a28202840b469c02480bf076617d42c686bb01d256a4a62806484071e2405f8e111fea49f498c813d083e56ba0d4c45f08e211a41e984cd094a0e6c8c486cb059a0b743638cad04322b4a0d2c049098e10dc22783d907b611c4234922b0d020f0429f4143809210dc1fb9307152e0f6c2388469078256043b640298186050c01481a51c06371470090e90a924d620d2c437011201244f8838308061b841ec857d08d2329cadd866e805316dc05f8099026606946e28e01006608c49ac842b00a6260c3c28783005205443ef87a11c0a215c25f813d13b6053470641a5826614dc02483830dc2154c27b81a510421e1c0d3d3591b7d0696201804907b2117c37093011ff232ec30141439bae046e1c180d88187000c08d8e0b0186050c1bb8e208287000c29b81331b9e38bc70b82310ab62d744c184f71c520544ac18dfe8187000c70589f102861e0c87f8e210806000c29b8133011201241c186e107b215b422f92f10186527c30185f9109635ea08dc003023610cc0448e0b005e01241fb930707b64ff4234952502021cca08dc00301320ff407c81430f0643fc71080030a6e04cc7058cb1260e046c0c5c45f0185050e9ac8dce823710cc1fe8a9710f903e621995bf00c1030e98095291ff1029e10f833d225902360a986bf0f3e26fa01bd101282d002609990db0066054c91f8289031a1f940d44003801200dc001808d0166376a046c08b0132069a001c0370166000c2308537011a27cc0538daa811b029c001808d033e3d32053c009006e000c1e480818132015648480a7254602cc01e804f886a0bba01ec0bf0276010407983012762466c08d40378012000c04c804f006e00f43d780551ea602047a7871f0296274c7aa95d9123e1e2a040c7af04aa1d7432f8f5a80ab000c0278099006e00f4004808d011202fc040813d017200ec06184b925ae43a491292f90a7a466c0b880e305b601542888353190d030e04c808d0012013c01b8003007a020405c813d2652348c10380c2810302fc04c80b90076020425c813f0f324c1422584ea810309543758ff3066e4e7c1d281310eba40243c2878307fe01643dd87a10556020413f40c3807602240468bcb1f5e0cdc9469017201210049fd893b0709020629486a0806f013c001853708c227cc0d28e3f034a020400184c7009e0f2404480bf027a030c01d91bf01f239c425f885725f220bc0ae94ff1caa07a401b93fb0c8a39b207cc53708ca180423a83851cd9030e0d28d848103013c12a808d0c46026413280811ff2164c14f4081809e0694311808d0132099412a83a5053e39e2027c0090006023404c86e5009e00f404080c31fca1c7c0a589d31e9a57147f340c3813202fc09e91bf1fca04f425c90e9244a1c7c97c853d1fda03e41dc951b03ed020604c804f007a000c01a86e5011a02047f28f4d2b8a4adc7f386071fc5020604c804f007a000c0468fdf02624dd43be87891fca1e64874843302a24c647f1404f834a200a004c04f0166000c04080990286131c01e87af0012062c7ab84b921d204fc66d815101861e2c3bf939f043e269c6f08d2d0679062e00180810132050c263803d0f5e002412a818b1e96088ca0887850f763e941d587b8831743a40a880c30f161dfca68939e8287002480c80090102000c29b846113e63d5c0a1804f0012000c1e48099017e062c7fb82bb105e04f49f3949f290646fc25f84c1170a4ca41018c150d26041c35a82e1061a25841a08372831714dc0408255011a188c04c831d04ca093433e81408287020429b800308c227cc027800904aa10c40a1818b1c9e340c6828f4b108654fc9be8133248e088c7c58785278e1a7c2ab93fb10a2103c25584a90ce6165c43c863f0c721d14385418b811a188c04c8265011a020412a804f0012050c7fb813d15d6092c54381331ce9050e29b808104aa02343118099063a0944438826502832df42268b7a809f3784004c0810012026402784c7011a022c0a1941301664d2410f809906aa3754311809904ca09541d2864b1b55013e027800900060204059865904aa050448680c31b921e4412087bb100905060a8815302b236d49a38e1a809f002400180810bda0f24218853708c2272410289670876188c059804f048236bc0a08ff4809f01040428da91b9616e46e1813b017e527c21a84bf2556062c1cd40098006020432c85ed04aa10c404c8009098e00f401a8ab3106608ac27d875d13c60cdc33b87850abe25c452b87bb0b3a1b8ca3189a88013) (ReplayFast.packedGroup 6 0xae405342258cc608920c9c13b017e0d6c1a780e3056a51fa038c0bf0112012438e82bb290615d40c9807103950f46384953e87872a345998a62825f04bc40c89368207040c91e8fbe875b00ec08394a3252251aa084c059017e00ec260830100ea04221c5c0eb2a9a51521baca43163206045364341868a505a090d18328ce048219fc53d09664684291433d82b211dc58143379bba2d746ec432d874a509a188c53d01850c1609292a685fb392c7cd916b1f310bd612682ef8b260edc5cd42b98a7a28b214fc53d0c5506a621b844d035225b2144c53d011204fc87492d710965624268815d0622462c14e423d96ba3aaa106c3fd047a083213fc437011212e409f80bf21d24b5c97c83c302e20c448cd82df1602039c17a948a82b73afc756815b1ca5095629d8756847b10dc1fe8730846705647aa40a78a7a10dc04480a6846336446c6815b1b0107562998e70801300240ea8e670166374c0eac00913b106d621b8045046e0fdc54b93d312961ae49159309279a151409d83ad041e24ba08dc53f2715043e23d80e081f3046c07840e18092100c370935507b1036638487011ff102b69528d8d08ee2832014c0031ced00360018d968013002401480ad209e036481d800d208e2d741f39054801b002401480d9207602b4827800d0006416421b83ff2b7e026482a80612b8a3d9a053c563014d03660148009015a413c89c800c815b002401480ad22e240ea056c0090052000c82c8d4300fa344c006937103821ae422f92f120aa158c05680d9208e0a343218f6681b30e1441b86e6815b000c82c807d0382117c97890550ac64dc46a18d1326a9029e25c808916025622014c0b7001b3784004c009006a02b4014800d014e0494ae292b7254e036482986072089036600184092b7e0752053c009015a00a40068099014e036407080f910d244b47a684c701321e9c0a240f9a08a2d741f3905281c30ffc07c8f4c81b300341e483bb01b21dd43fe83e71f710366a8383ff27f601647f680d90cc2310a06cc8e71ec9029e00480ad0052003404c8409014e036421b936b1fda56fc0708b5d137a3d8a070c00301323d7c0ea891b028a3f7a06cc0a7001202b4014800d00063da406c904916ba0f9c82b40d9801202b4014800d081210ccadf8009015a00a400680990c3d029e0568409001200a40068003014e4dacadf87750ff9029e3ba8fc0801b00d4001800d024a4ee495b92a70f0643fc98d897d208100360069171209a0f74434400d81b2034c204936b001a082c8ec80e116ba4b6c8258f61097e029c9cf91f70efa154c3fb40e181b24dac00683c900063d7c820853726fa11841a2878303aa43fc25f882f05710036006877525b63eea006d041001a3ee206cc00312ad02b6004809d1ba500a604e8008801b11849ab40098116002406c810f016e00340568125023e0244819877d07fe431cadf9036801b0024014823301b2043c05b8153024a022c81a8537051a12b40469033020a0ffc02c936b007601ec81c81ed001a3edc0da80e0801b156c006410f801200a47a840d99bae002611980290012043c06c41a988f611aa087c0b700fa07049b883832272043c2ba811b035234f4820921b16ba158c82541a980fa117c1c1828d25e2410c69d89c082370704234840526e200fc21b838500b22a5c31b820f054206f403d410f8382117c05b80f1023614dc087411b9f76226c820410f824a0a3425684231f7103c69b586e681b302dc67c807d0382117c9b886b9070610dc89c84691ec2043c8c4853725e20e6c7b184a5097a4f1c2c482311e8d002601480091b5656542368dd9023e2d742b781db1bb900261c18233005203c4004867f1bb6049414680d907ee3762070d30d03524f1a06cc049086e0f64227845f25e237640708ddc801300246f581250a6e0a342568de91b8208f498340098092002406c83f704a903661c180d907b60f644a5811b04a9036606c82559b92226c707400982a6049402483830a6e0a3425686bf0f3e095413f83f71b8e384c019823126b2156c9e787850efa1c0438387a9001109fe1ed83d91296117c08d86f71111095606c84031b8e0f6411ec2310fb903c60148daa81c311a40788049152e11048c488490c9e0a3c1458637004e07149f780e106321c9c196411b8d7210dc227838302362a5c91591890a8a19243b6850d07dd08ce1028003016e3faa10cd0af051a428a102c0031bc506a605d845f070106960018dba818710249c5406ba2ae0242014c0890052069421b81a900d602dc69c80c300d602dc05f853704063f7c8968137282e12943c287830fbe1e840a68fec8407131c04593e7105e06d422f84a5111101ae1e880b726e20704202913902861604078846900d634f482083c116ba412a035c5750aa60f4405f80890a6e04cc27b8fdf290604f438e8b4f0d963504563806b037906a60d28029035202dc7f041a9886e00ec1e880bf011202dc9b881c1227211c423481a91f7634f49ac83c123121df4825839b0f124f9495c804d0cd906a60e0847108be4dc42a98405016e00ec1e880bf0112026429b813309ee4bc47ef813d237e069c182957f03b21b642a2884b158e414a0d3c47b0c0506960148003034a40141e893712272154c2ba80b71a8a414438e8537026627da0d2c0290006069405b903c834b))) (q (q (ReplayFast.packedGroup 6 0x3ffca9f92db267217fc8504195817e04f48df8089026600ec29b84c704d202640ca84bf10ae20bc97c815115c6092c0ec806b15220414226847b1889065605f813d237e022401d826922e2080c1dd81d9032a41d49889084832b04cc1158091068a420c7e6893d03de29fa0b8c02702e239ac0cf8e3e82e300ec01384c7086e00241348099011202fc09e9329237e06542048171097e215c41792f902ba11ec8a981e105c20dac2d2948d0bea0c8a0b8c195081204f404c9329011a009c2638437001209a4078846108f60854204813d265202fc01d8ae304962ea460a817106024f9403986af0d7217a20b8c0bf027a46fc9948089007653f497c839b02e248144a08bc8842b082c151882f27ce4f94357857f0bd106560138537098e00241348195097e20bc57183bb04962f345e2844d1755065604684ae81e33a649888e94811b009c29b84c70012026402c936b07fe018c05e80f1011a06543629002811b04cc01d8537098e09a411580910f0643fc10a8153011a4c34a4481050176117c03d8381119203a210ad3c3037345c47c14195a2e23dfa078c099004e131c05e83ff26d60e1400480f10329069e094952d01f3206444e40f18a6e38fc0a9931501e203e474e86630a1e30f20cac099004e131c05e83ff26d600240b5863b01f32c8407886631c9e4c5474e40f19c9a4c5474d40bd87fe018c21b8a97070a02fc09e9329237e0eb410a82e102c6215a013c00904d2026401380b88063386c5ae8e0e804f00c489c9019004e002401880bd0382101489c80f1032a030c29480f91ea506561158fdb032a047c07c853b213906567c98f970cc6091a07cc22b02a604949bf811f0f0642743d0912681e344e47374027806244e480c936b006207049b886b901e2101402c8a250db20e1400480bd2272012413480991cde08ac0ad847f004e0b3c3458cff245235d40b483b90e42054c4524027870a056c23f840503824dc435c80f100b228940318437152e11a489c80f9088246241fc82e10e6a0c3c37d802706da24c2013c0270576231c03993ef06c622f44c5812507563e5a0adc1c126e203c420283852816448c07c83fb037224c205ec1c108d24dc435c913904d2026409e932900e2348c1e04071811204f499481c126e2069c05f91bf080a012421b80712afe48ac340866d0a8a2da49024071827a4ca4038896b083e194a018c00904d2026405c815b2032002413480990296029c0188195200602640538035017a0c4418640bd8132029c0a58437001209a419d84b30a7a02f219dc035061b0bf4ae292b721410bf67cd8b5d1f1506567278ea916ba55bc75d87910622274c4058ec10dfa3b241d5853b0cce513c3b7415b8012056c0ca82fd1cde08ac186800902b6065417e8e6f1ea6054c559877d0f124c64804430d9ef2047c83742fd82b600247378ffd26d608ac4349016832b056c0048269013202fc09e9329237e0bf425f8857105e4be40ae830d081211ec90282e122a623c42d2948d032a0c8e1af85e4861b09a462c8e6f2a123ff217ec13d017e46fc04c9329007610dc10a809f05fa2584a7e830d083e4e541809205020e23c487d82e085fb05441359079212e4cb4559426b96ba402210ac03b27f60e1436585ab08fa120c17084c125f1056e21b800904d202640a580a70062056c29480c303aa12cc05ec1db13a60cec2338717067e1cdc05e851f0ee2462c1698823227e2c0205ec717029600ec13491ad227605a416982db017a041c580826101c60aec191821504d5075629480c30a66002413a81d5056b08ac08f909f10d241c213ac2fd1ef5056e004826900620264053814b086e056c259853d03b6274c19d84670e2e0cfc39b82750a3e0ad43b8918b104605d213ac437014e052c01d816904ea02f40838aeb0576038a15ac467096600ec28f88ef10c60fc458042758e2e052c01d91ad02d20b4c05e81071602038c49a82bb0645056e004826900620264053816b04ea08ac31d82810812056a13ac00904d200c404c80a702d609d415a84090466054c092815b964219940ad4233813205ac1a7866504662c821a7cf8f16ba3e7a15ac00904d200c404c80a702d609d415a8153024a0a06140866316420ae62268b2a856b052c04c80a7001209a4018803b056e05ac21182b9029609a415a878d069d0ad60a5844d00ea0ad4582835b06e90d3e58e8b23091a2c848ca903e856b113403a8b2b2742198c22f91951ef900c604c80a7029600ec9fd838500b24dac1ff82b52b7e1e341dd816b0542092c57592e9006215045b988dc84eb0264053814b086e002413a822b069e12cc29e81db13a60cec460871719822c021a7c09902d618ec1a7840914d109d600482690132029c0a58275082614f434d4413813210c215bc481104e37ea13ac00904d20adc0a584370fc210ec259853d13a60cfc54888c10686104c55c8a9904ea2b5a21dc099014e052c218c16b069e1024218815314d110c604c816b046629a2211ce4b16ba391a1a7c09902d600241a7840194da113453443dd801238fc1ee82fd254e2d747c443dd813224644c18f76869f054c15cc15905fa246215bc099014e052c01d93fb070a4dac1ff85ab0f1a0ad41dd95bf11fe052c04c816b065e0adc10a8ac516e6092c53142b582960aecadf832e814f10dc25c955304fe) (ReplayFast.packedGroup 6 0x4c1c11b82c301920432032c1590a6602cc1348099098e265c8ed959513e20ddc9a480ad089a47c40b58b5d129a2bd2003c00904d2026405c8009004e025c89c937100ca001c04f90a1036a42b204fcff50aa6405429b813509ee39c2003c009004e025c03281c113ce44e4134803d04a221c40038ff703260e9404f9098800f00241348027007a21c4128809700ca07044f3913908be001c1d2809f1292402204fc099067a11dc8ea8b9c800f0564003931125e23a2a003ce8d20ca001c7e24097812e02cc02080270466002204bc03d0012025c134886c812f0024134802704a221c404b81a72042009c0048099032604e410a816b0481025e0048269004e094443881a703a2027c7fa83a5028e04c404887850f061f7c3d0822f0a6e1c2404b813727e20d2425281512a7508be7ea90790ac20a4a0a3ce5d1d323abc29b822e813f14cc0ac809f0682051c123cb5d20c9027e04f8949041907460d3800904d2009c1288871013208540b582411fea0e940e8813101221e0c3d0824701860edc2948ba1126e19947cf4247856a09d20e8ce5d1d3218ec2b08aff03a22c1a120c26902b2164c4664215886e1e62106cb5d1d15069e0048269004e094443883ff034d056e7ea8eaf20f24a348554147826202448aa88ca828741747468fc5251a41a201ec0270012051c7fb803d02b602cc7138caf0a6605644808b5d1b72050c70a415b807a051c013800904d2026405c913900ca056c0c981b52141056e84c8b5d2159019633e815a807b009c0a38ff7008e0024134809900ca02cc713803d0a6605644808db880cb009c0a38ff7001201947138e0912e636520c9d31113320d0475441399fee064c4d3809e80cb04e40138ff7001209a433e824d00ca064c80781b5a6224082032c437013226f404c816b0012009c7fb83a504d2019417e815315fa01d42268043147e2c142438493160506a60ac8e430f3a4fc20c9d0ad1d6641f42998159119645549cf4147808e009c00482690132051c0c98085016606d44b181a9041a00c20d4c085086e11b40a481a90ef24d2c32941b5804e051c0c980b300120834aca8dda8327051c013800904d2026405c93710aa644e433e815b032a14dc0da819302661a920a3c047004e00241348099028e02cc10a423384d2026410ac03d1b5637746ea81d582a625d201ec355027600f4319419392924c447f84147804e00240a381d503260854a0b83451fea0f4470242159b2225246c4420d9bba25246ea41d584d244b41148d888327051c04c8ddb1bba375c6c28c9104fe27ba0a3c0270012051c0ea8193036a505c1a28fff25b6402a101d417068a3fd20eac437070a4dac1ff84750cfa06d4a0b930b0f023ffc1bd901e836b39c44a48e68828f009c0048099028e048c0ea827b28160e140c981b5013e260c6b041b583aa502c1c282a9028e048c0238027001209a404c84a1036a082c126887683ab051c09c81d5032907863d9909683ab00240138193024609a404c827f036a102417a41b5804e00240c984af07ba047c15a89791fe1069e01380650011051e0138099028e502c994838503aa104c67d8423024e331a0a3c027001204e40c98147032b09ac80a4193845226640b8cb5d1fe9051e04c827f03aa009c0048413028e102411981252a8d051e04c816b1d1e051c31d8280828f21a4aa24139804e002413483ff0cfa0bd204bc269074a04d41db8a8c80cb09a41774027804e02cc6f08027028e02cc0048269048202640208a6500ca04e40428563021e0a7c04b821f1bb636fc6ef855b03de48cc6f2413980ca009c0a3804101662994120810d01660cda086c0852b2a26c40da40ad9b9256544f640658012009c0568065027202cc120810d1bae14dc2308dab1b7e2074a44410d828e010404b80b3048201e41d983530bd6471c22f8dbf01e60bec6eb40f38cca3792032c193015a131c01380b3001201946eb819f1b5501960a38041012e02cc1208269013202fc079830109824ec4ad48329233625841a991c7182a11cc0cb86b900ca4a840b89507021905c66ee8ddf1b7e05640b840ad804e01040a380b314ca02b414f8dda815b02b40c9c027027302cc6f040ad804e051c05980ad041a0cda056c099015a05ac0138147048204e4004417183de2bda09cc3bb016609a410b8dab02a6377c09c85331bb904e633182b90f1a2d5a086c6511c0d02b601381470082025c0598241010a022c18e800904d2026408680bf014e064c07984c1060204149d895a90652466c4b08353238e305423981970d2a1ae4407806504fa4a8402682e3248202b409c879b0f860ac45788177169502b69608a7f126642aa013c00904d2026401380b8811b45c47044071815a3642013c027001209a404c808d02e201c409981951eae054c35f879f113a40aa0cac1c108be08ac9e18889095a3d6a038c1c108d211c409e932900e211ec1e041718012009c04681711cea002471f8153034e39e20b8c1c108d211c41348099027a4ca40388cc307810236013808d02e20654099886f1ea20a347fd4195804e05c4099808d007614dc263800904d2026405f813d265246fc0ca840903c212fc42b882f25f205440ae847b15c6454c622810500d507860048027011a05c409e8099265206542048133098e09a423d821515c6092c0488a93068a)) (q (ReplayFast.packedGroup 6 0xe9409880910f061e848c381890a6612644309086829b3dcc7fa95c520c103d60018e511d26075475e40238072001c0048003004612fc07a80bf0302269c377815d21723fdca0b87850f061f7c3d0814d218905760018181134e00ec25f843501221e143c187df0f4243fc0c383a5031605440b1815d031a260c2948537213628b46b8933110b5062e0018a09060e47441a44187800641b429b917120c210140c541819d8e3ad474985370e1208a409a8181030e134a0c0c135074a207c41087df0f460d244e293f081eb008c21a80390f31008e01c80070012000c01180f5134e1bbc0c0819321720d048604193800602b404887830f4243fc8c38159215e54a422f84610382421a0c0c003040641b207acec703023ad2011c0230072001c04c803b017e04fc874880d13aa038c53c80fd24fe0ebc30f844900f5008e01c80070012000c08280f5098e14dc0c98ec71fee0e544d38023282d064e29b84c7020a064c4d386ef282e4f0c3c187a1031e0e947fc41938a6e3a4c09a832d030f117c23081c11d3d060674989491d7903d60828039000e00240018099020e051c75a80f520da1bbc1d280910f061e840c781890a5202b40a884350de9051e25c813f25ae203497c8886823f0ffc0018983214e4a9c83b4039800e00f401c40658006406a01cc0650072001c00482690006026403c80b9203614dc08f814102a61afc25686c50f3e22740a3845f111208ac8624147838242520a2c21905ce421a0a0c0031eb1048622f81c0823f000c0038e76821f3ad407a8f95023e426a072c1531f4d027e728931b1d3d01e603c81290266394203cd40f1d69019e8088991204610cc7214065813e002413480990172019ca418099027a4ca405f80890072001c0048269000600ec8df80e501c6117c132824b15c6043c25f807910ae4be41a6815d00ca24a40908133133a291c0c08b78824335cc0a282e1080a122a032c0651519043e003800904d202641328003015a0504001899d13220d048114067801209a404c80b9021e001c0e093710076026409e9329293e02fc044800300ce19b4699921a821f527c0448039000e00240878c15024217e44254145a1723ad49ab907e8243117c0019123070a0434090811702734bc409bd2db2145048685780f520fe1eac84d410f8112001c087807900ce23c4865884a821f4f9c09e8039000e000c04c80ad12ca1294260820f070a0434087811702664ce4230953f25b64f1c30290a8822f000c843931120ed043e00190af217241fc84d90fd1fad03d685c822b1d6902b62998537215d00e601c809f800e00f605982048073001c0048269000602640a5809f007a05ac01380ad104602e489c8039070a043407a80c90a76199415c8a69024a3e745ae8f8c821b000c11e8ebc807300ec241832f007237ea01ec14b03b6274c233803d096614f421a85d9067e49d48c540ad813e052c003800904d2000c04c8027015a0eac76580b92272032207acfa32122571486040d9820a061c1ba40c99f4e430cae29094815b05ac53380d9019204940568fa681b33b1c0928fa281933b2c056c6651635027e0a5800904d2026496b90e9013e0d4489d89d314f1027ea4f8089000e00241348099013e212c14485f90a964fec05c409f800e00241348099029612e497c90e900060514406919b14f22b8c12580ff2a36027c0328b9d092a2e8a04fca4900cb0eac816402782a605647ce4007800e009c21b800904d202640328411076e03248fe85930e4e02cc2b28097015a306cade82690806027c15740ad886e47f404287270ac60104134844d12da11c423480ad01b207dc364841d01ea258c8c440d9ab2e55b4162810e815b1c9c7198ff9015a08a451a40c980ca02cc003802708220024134859301b2159404b80c9157202545cf891d021a040a04fc09f123903263938593089a0324081410d84de199404d8db8819347040648c0682073834711819f1b7903d620e850d0c820fba06cc08502921342064c6651fee1c1470f40ad9c660364711409f8cc6199c7194065800e009c00482690132019405c82692272164c1db808d0ac6043420281c104d20ecc064867d049a55fc056810f17460b14ab6408d811224e40a788b880cb001c0138009013201940048269013202e4013800904d20edc0468007004e002413480990b2604844388251015a2e8c04f82f9125a158c3938ba5086e12fc2ee8ba1026e3fdc07a8117062a0e5c08182c7090a149a09bc0d90cca4072090c0c9021b053c48882690cfa45da064c269017e12fc33e824d015a2e8c3b4926d041634d45d08b3b0242162a056cb9b00ea1134524849d173d02360038027001209a433e824d076e164c29e8b9f0a76404c73c83e7200d01961348065011a21c41288269017209a49fd80590b260edc473809f829e244454640978a7614dc711408d80ca027c04b8d95011a387a04bcff7074a011c13493fb070a01649b583ff0d9616ac23f8a250dbe1c9c1db80ad012e053c488956724461fa2056cec9217645c4849409f80ca09a405c826927f601649b583ff144a1b7c3938593076e027c7fc822923b9027e3328097029e244455e409784d20ecc33e824d0c822852032c269007b181c05c4007800e02cc6ee803d012e001c04f80b3004e00240328031262237dc4a48e14813f) (q (ReplayFast.packedGroup 6 0x22400380030062212cab5802922e2008c0324029804600a2018c03b0036008c0018031007e011483f9087068202dc113903c808b04c400180ad016e00d49ba877d0f061e840228461135e415c09b83e107fe016403385bc808b414446990ae807f000c0568eb5021a3af405b83ff03523a1a018c01b0046001c001803f008a41fc8308d570062045a022c02300061d9c0038023006a000c04c8045027a4ca4018901b08c24b6c4d790a2806300ec04483e1070a0ffc9fd89270061011601a906d1fea11844d74043a15e2d7484d403f807602240018cd319a20434749838527f600c6103893a803702240038099097200fc18e8031017e04fc874803b25f210d40a38a7923360b6c07e80e32502144400d83a8807f12e40118089000e000c04c8031082e02fc09f92d721d200ec97c8433086a20348cd82db01fa038c288803f02e2419a01fc353074500c625c8007011202641cd85f1027e4b5c874879903d64acc994922508ce1af422d913705be0e1419f880c8047001c04c8031063a008c01f80450ef617bc04484370736130c21280bf0276242c05e403f804600e60408006804700c400385ef011210dc1cd84c10986129421280990046010c09a803900e2028401f85ef086e4e4c2128ca91c221f2c93e90f30efa1ab201fc5ef011210dc1cd84c1098600fa050c007084a17bc04484370736129426184c10046010c018813500723644038c00701320154038803f87ee055a01cc089084a2a2405b93710382101401f8039080e02fc2b8845f058a0b441f692290b6207644e58ccd25e235da021c023000e17bc0448437073612e426084c3094a10940218e1b000e02640728156808700fc203812e804700c400385ef011210dc1cd84a5084a008c09a80a10086364498b8e048087001c21285ef011210dc1cd84a50062008c05081350a6e0c742608043262e02fc01d80b7206e0e9411393c70122117c3be87830ff21e8487f818f099e041424786fd01d24e9c30e8619253241c416587330709010e00380a1026a14dc18e84370bde3a6423091c3102e206c3f88809016e3a041d280f11d324dac1c283ff1d7211d424183cb093e010c07ac5c5180503c693e8ea4814304d429b815900aa03c40508d8a80ab056429b92f1068a01549a1879d0002059c50640f1826a14dc21b80f5016e03c473d83ff035103d60ac85370143470c02a8816804700c400385ef011210dc1cd84b9094a10940118e1b0a66056402a877d1b1e04c49ba8e028047001c21285ef011210dc1cd84a5098212e401880bf0076008c7579079016e412c11381e1084a17bc0448437073612e46b584c127264dac1c283ff00b2047c0ad4023800e14cc0ac8023026201543be879d26ea02dc8c3903480ab10bc3c488070142140c129872d0fc5008e18e8023016e0e141ff82ab1cfe120c0dd83a500862c5a018c0070bde022421b839b0986109404c80bf00624a8c02a80410276242c3bd80bda8fe0e640f94031800e17bc0448437073613042619393084a026401880bd009203d40ab83f712c61f2c8d3845f0212043c7fa4109894a4bc49898d8c81eb01243d880bf01122a2405b840500720b1416883ed265248a40ec813d02e6352a05ec0070bde022421b839b0982130c2128099017a03d40908ff481eb02f401880f50211057613480b88213362490f92f081eb001c2f78089086e0e6c26084c3084a026409040bd8062001c2f78089086e0e6c25c8425013203d47fa80bd095e45c47ff40f58062001c2f78089086e0e6c212931101ea0424745895f20b5042625c84a5086e0e141ff84751c86042498588170246470c74440f5a622001c2f78089086e0e6c25c8099017a39b48b88ffa8063001c2f78089086e0e6c25c84c10986109404c80f50f620124097815707ee00c20abc5ef086e4e4ca808143817209a41c140e587ee0392097c5ef011210dc1cd84b9151202dc2028039058a0b441f6922910ba35b207ac0070bde022421b839b097203d426084c3084a02646fc8121827a4ca4087c0b90bde10dc9c9823f28ea0cac9af86b3264103d600385ef011210dc1cd84b9084a405401d80bf000e17bc0448437073612e42609393084a03d40878d49048e4dac1c283ff00b2050c08fc20f00f606ac4f4410f800e17bc0448437073612e42128099017a065207ac0f5016e3f7a07ac0070bde022421b839b0972026405b80bd136503969898e0e807317bc21b93930f964dc2011ceaf26263a8a004c0031c41001e00380031bc602cc00382050072001c00480030046039407a89a7023e043c85c8fa30a6e054c35f879f126d043e0048003000e00e401180e501ea269c08f83a50076053c4888269013202443c287830f761e8409085371f2a043c0a983ff00b20f0c0c489ad04a204144c481568243000c49b8f950e1213dca9f855326e23e0208fd06d1ee614dc25686c51112048483040f580063b1c75a8e511d2614dc09740e5804600e40038009000603d429e91390052269c0ae813101ca3e8c0a98983055642a2072c131074a03940b1817d023e56fa0b1c13101221e0c3d0878510160e940018937031a05442918fa70e5a1daa072c0910f061e840018189277e03920aec0031ee63fdc0a9812526fe1e0c3d085930f6a3fe207ac0230072001c0048003004e44e407a89a7029a) (ReplayFast.packedGroup 6 0x10643f140698bde10dc9c982cf10824bd2022c0390036001c00480690186102405b812f008a24440a780f1876e03b63148ab4808b10dc05b936b0812030c278803b0bde4e4c04c8127024604dc2a9856b0aee03c4a468147003a1f6c42f832100f6041c022873705c223a40a98d51197a4ce4a19404580fa14a421b85ef01321f8c2dd8253008a03b430b8142828f17bc20e85672ac61f8a093c409007617bc09390f30c321c6c1b487c1255e01cc2f441278076559c21b80b726d610242f79393013215ac2bb80f10ace5234012801d0fb646fc190807b020e0b8417581271179050e0a183ab1f1e3e5c72992db1f05050e48389a104f224b2093c8e902ee262a076d35f119e087c7c78e53057a3e0a034c007001200e400d803b10e601a4488814f011a03b49c580b700ea0edc31486dd121e462c07d83ac81db002400d8069029e244405b83b70c520aca046c385016e0aac28283b70c52023494e4069800e0264004803910e6006c21b85ef024e03b409b87110f5a050c9c580b700ea051c034913f2286506c9af406980ea1cd42f7843727260a1c1cd80690b0a213c08741478a36051c60a8a588287001c2f784370012006c01c812701da04dc3d6871110e61454286841d016e050c0a991b8828701f42268c830286438c44740ed800e002400d8039024e00ec2f780ed271601dc03a86dd02b6213c87986190e360da43e0415b8486319a0a3c16905b61f9a076c0090036001c01c8127007602dc43985ef025e051c879861904860d8c37e871b06d203b40a9815b049e22ac47a88f70b8a3ac20adc7c1020a14a42f78099050e107423987e301d6461405d8795089a2d5c80b40ed886e03b403e844d028503b6294841d073603b42528e471eee0e347c24147800e00e4004801b024e02dc09784370bde1c443d6841d004a01f48df83b9089a050c0a988e8828700fc1d5898a8277007401295e8825f10dc2f785090a2a0e6c45487e2824f21cc2f78437272602641c293fb016e11e41ff82ab00c606ec28285a90a52143494e87e30b7601f4129946704c20b3c42086930e360afc47d955f06e64614091803f008b054ca1c809a807f3e5c0dc8e528073006c004809902d600e4488814f0a7e4e2c05b8075076e036201cc01b000e17bc21b9393013202dc01c8761080e4dc420281c1271611a4022871110922194a8040398036049c003803f026e006c01c812e826f17bc879836d0c3104be21b85ef014222bc121935e807f006c01f81278a7e030a01fc00700360264004816b007610dc2f780390a7e21cc9c580750dba2d9c60a89e72b921ddc06c817506ea060c0a140398a7e0aaa00dc0070bde006c29e80b7078a0c4443988ed2aea0edc31489931115006e00385ef016e006c0a580390186138c01f4039800e44e404c800902d602dc00d814b024e048c21b85ef025e054c01c83b70c5223941cd412f886e17bc211812f26ea1df43c1927d0f420d3c7c3889f1ed9049e1ff82ab076e1364314898b2539006e0038099001205ac05b801b026e04ec20483b70c52051c0a9812714cd051e0048423156a04c47fa8b5d1ed904ee01d8009000e02640b580b7003604dc15b813b02a6049c2008a6b0a52124c9c580751471049e0938125041a3fd209dc009000e02640b580b7003604dc21b85ef007221cc1db8629069e0e6c46c89f4826f02640b583ff076e18a455a8b1702b218ec0988ff4803744e405b85ef086e4e4c04c81ad0036090c09b81530275050e5208a430922291209fca6d14e21244535413b8e3e17bc30c8437272622bc204856b0aee00bc8fc813991d20e6a09bc0992272006c2f7842310f604be7bd8b5d1eed0486050935e823f1acc2a28590821f141c28b8a5881b305d451c80d914cd042614580b881fb192432685170a360a4489f839a81e310dc2f785770b9e09b436d40e58a260e6a05ec15302b236da056c38508a64fea050c7110f5a4d72040d3930736258c9c7832a80a70ff40d1404f886e17bc3e388af0c3101160e08405016e230c1c2403fa6be0cc430c4039896a120425b84370bde21cc011861909ae136c41c938a8047008c388402f854a0a9c16282cf07720dca011c31306560b548a4401b8bde507c121871f0c324dac1c283ff27f6018c15585a90b2219ec9b0848318221f8a004c0070046006c01c91330166013c01780090006385c9888e28807300e400dc0230112001c00180990036011401f84bf010202fc2c18049086a212c31a85f1001a02844b18cb31c2e3884abd921b0856014c23a924d07ca373c34487fa81430fdc9838a970286486a01fc0030046011400d8007007e00be02487b108660fdc9838a97005e0f6c234940b03fd02061bb801a808b001c00d80230112000c2038045097e4dc421a80b709fe444469895cb059a1b245188d7d227607da022c0450036008c00181c105ce117c033807116ba408a038d0a325e2426a033c0031d6a3af49888eaa808b001c00d925725c9006e0118003003601147058003001a45c471040658006003470580031c52257c7104045800e011421a853d244a1e62022c099027e4ca4011801b000e203416f80290866010e001803f807e2d74714403f8006385a014c4b901120e6c35e81ea8037008c001801b005210cc21a810d0062045c23081388063000c02140298036))))) (q (q (q (ReplayFast.packedGroup 6 0x11340ab404580920114028c44d07b50116ae6801d004a43e4024853d0bde10dc9c985710172113413483d90706486c2a1814f122257a201cc023000e14f400d84370bde02640228039010a010495180b50736158c143841d18ba1f8c59880530bde10dc9c9917d0e5100e600380230a7a006c0048099007243cc02780510a0e04243f140518a7a10dc2f790f90736005405c844d047e014201cc0070046006c2f78099007215ac2bb80550842159c05c826913c1015600380390aee10dc2f7800901320e6c02a844d00d24abc47e9453235a23a4447817b131501a6003844d086e17bc1cd80230a7a0024418801b013202e41348007089a015430b84370bde0e6c87c80390b6e008c00485fb00060c742a180690a1a145464180811386271c447866b01ba21544b487c30d3a0ba41584081802a007401285ef086e4e4c22e88e9102a054c0698cfc80d309a4003844d086e17bc1cd8045004614f42789393001202643f1916d04b601a42449175276603dc348825905ee270c4e7898b06fa25a2034cc830a4e51344474055800e10dc2f7839b002a43e4011853d0036002404c935f0172113411f814f00a3244409d4039808a008c003853d003610dc2f7809910e6102c38887350a1a141c20e80b921f2005401c861722c620ec42782bb038a0a3c0d840458046001c29e8529003610dc2f780090132011404292a3016a0e6c2b1841d076e14143f18b310c92168c0288053a1e61864130923b229e4ec404a80e680a321cc3f182530c52458c9af81f7048a47c4427858f248250ec6de40458046001c00d8099008a141c3f18051021243ca028c007086e17bc01180450a0e19242d187e30a0a12f429e801b013202e422693af05160a3c010935f22c64fbc08f40458046001c00d8099253a0074a16804521e602e422693af051614343f1404f826e053a022c01b013202e4003929d00721acc30b8015003a43e4011853d003610dc22693af07e61434a35847f023e1f8c8ba810b051e0cd201cc0070046006c004809901724d7c29e823f029e244422688bc8047006c00385ef086e4e4c00480990072021402092a3016a0e6c011877b2b3e0ccc10b93cd008a4e2c1fb89632b921bcc18b84c5108e486c22c84cb012a4d7c176835d14ba296492087bf01aa14dc18f875504f21d02022c5ef086e4e4c199853e8047001c21b85ef007202141cd92a30082006c004809900464e2c022840b27ba013c029805121e5014e04c8007003600e4020804500464e2c205804f086e17bc042839b016a00242e885db0c921bcc262845708b22964ad487da809f02144b184370bde0e6c9c9939b0c321c640404045800e008c21b85ef007202141cd92a30082006c0048099008a013c87995a500a3186404a86ed098a211c22b838a809f0264003801b0072008c022872b271610dc2f78085073602d49518041001205ac43a929f048a254c091935f0fb61bb41f584c5108e070c0de845701d204149d891b304c2013c0bf85f702a6056429b8f90809f379c6d6819f108a412a022c4370bde02141cd80b500824e4c0a484b514ca20a43ed85a923da13d42774023800e00e400d853f086e17bc042839b00824e4c0a484c9096a12dc26a844d253e29945b2832b0c3245f42a280231a52469435d89508073006c00384370bde026401c87b1008a4e2c05c83f704d20e0c0278051047e0484879404fa7160fdc3d885830bde10dc9c991db08da15c48fc80a109cd011601c844d132e14fa01cc01b0012026401c80450b6e02e411880111c0a2d7470040458072006c00384370bde002404c840b271602e429f8873009e1c3c27184c9014222f42a08e8e8073001c2f780530036001c2f78009013200e402280b900a2015403490f30c320a5c145871309ba1f8c94e8313276250a2034c4370bde01a438984e509ba43e494e8025002a0234074942905e60bac1da408d8c2e10dc2f793b101aa0c4c3f18649051e071408f406990e64e2c21b85ef26be2e2c14593630fc6193418985a907d24ec42cd846f14b101562f7843727260154879861924b20a2c38987190fc6193418985a9059e0b1c9d8925d226a231a02ac873086e17bc02a842109d20c64275861700d250a44fa80dd06723fe202ac5ef086e4e4c1cd832b0b5201548f6811f008e299202ad35f09de11bc2cd4051813200240b5801b017a24440a78a6d0a6614dc70d40458072026400d8007017214fc21b85ef008a186492c871909c6137c02884c8808b14fc02a84d909c6138494e935f1716009400e801526c6023402280e8811b1aec94c859b05961a342418d1e80ab14fc21b8055003a005421092b3089a4ebc1f98b650b52137c2cd935e80d30bac1da93b505e6231a02ac53f086e17bc1cd84c9096e1354195935f0b52166c35d80e7008b4ec4189828b0fc500e604c800902d6006c003803901721c3c05e8045253a08e44774045800e006c04c8039017221cc11f935f21e6150c387938b0012129443a832b098a211c02382bb07d2115c07580e9106a048c1b293b106260e7c02288451c5501167cf8e5300aa3e5a01cc0990036001c29f870f0171006e05980070132006c01c8045080e4dc420281c10b0602dc2b8846900c7049c046806900c5049e2b885ef086e4e4c38887352a020b443f34063a7160e14031850d028e) (ReplayFast.packedGroup 6 0x1d2c3a2875316462c94a298b16804700e40038009002a000c2a9857b00463184021810d00a60112021c01518c202dc0214023800e00e40048015013205ac02080b90af600ec22580030aa6009c04c82650046043480280538006009c01a83cf20621fb4092878926323e32011c40927f24ba42e98023015901167c09077207a421c7e8812504460de2020c0150012000c05b800d1b76382cae28e288073005401e80410072001c0048015013205ac02280b9000600540038009013205ac01c8041008a009c155810d007e00c400d853b1652014c20b9599107a576c1a19179073d014e59582ab0132113c132807716222bd40eb85c704e61e92022c003004e02dc006806528c20534098801b0a760e9c41f8b2916562c643cf911b053253c42e5908c808300e40038009002a026402080b900060054004809902d6009c01d8053008a0ffc219838527f64ff4474845280a700ec0018015000e002404c816b00720104013801b00a604342268055076e18a458b40558a52052c38f84ed005e186420086bd024a341a029c3ff08660e149fd93fd04ca114c46f88f500fa199c49f40418006009c05b800d00ca518400d814d0262010441f404580ce00fc0184039802a00f401c8553000e002400a8003013201140068065017249a40a681312062382a022c0390aa6001c004801500060aac05b810d007e00c402286170e3e13cc88887970035011600184e709d6117c091814b248e05347c0903d03aa421a01cc01500720812020c79f0f3a1dfc9ba81a51556421a01cc0b30076000c00a8009004e02640b58007089a00e405b810d007e00c4888801b089604e42f986130c224b840fb83b7035a0c6c45a403fa2e2045a01cc0b708660e149fd826527fa114ca1e802391ea01f446f827311b5006e0648eca802b001c04c85ef086e4e4c00d802300724e2c00a858300920fdc01f84b3097612f462e92f50d26186402092a30e4901062f78619086e4e4c05c94750d0d00fe00380150b06008c00d85ef0132573404280b9007e43cc8ed8619051644f43f1403f802a001c01c801b0132008cae68085017209a41c187b110e600949c583f70092160c2f78437272615c41e987290f5a1cd497a957b018a00fc020829715b645d49af40418e1e139c9da8221117d00fe00380150f62006c01c938b07ee21cc00489f5011a014a00ac00700724e2c011801b0bde002404c803f21e6186400a84b3097612f402092a3016a569404a9125076e01141fe862910fe453c39280e70d564ec4ad493b306520984606858f00aa14ec60540559fda09cc5ee4045876e085c314887f229e21cc5a692410f7e14dc09a8aa08083008c00a84b3000e17bc01f861921e600e400d8009013202e40278343052a0a2c11f87e31222146428b82ed0ec607f409f815300d1005600385ef007e186487980392716008c00d8437001202641cd8025002a021405c834324b20a2c11f87e30c9a1cdc39a80450b6e0ff42ea89f500d2054c0208053833a44fc47788f70ee2125c4754045886e17bc1cd8015004a4e2c205887307d2010628f8055235a513441a8451250100fe00380392716008c00d85ef086e4e4c04c803f010a010495180b50736158c14383b7008a0ff462e917c808b02142b1841b016a4a8c8b1862910e64d7c12a824523e23fb44278acf169900fe00380392716008c00d85ef086e4e4c01f84b3097612f402285770ba2176c8be84730c920b4c162810b021d011601f800700724e2c011801b086e17bc20580450a2e2612022c00700724e2c00d840b013200240118873007e12ec25984210172154c2f784372726011437e86b308e629649d8944d00a619340d083f504a6042c00f80132a9a048c05e853b0102054c04d82b90eca2cb2040cdb12062443472440538842047c1f5804707e21c32022c8b110e64e2c21b85ef26be2e2c14b828b047e213ca6282550c9a0c640a789111ff229641f581dd064900fe00380390036026405c800900464e2c21b85ef0736011430b86b3007e0ff42b585d10bb619348b689f500a6040a034cf830022394a02ac51f289a225a029c007086e17bc1cd803901320024011864d22da27d432487c90e6a2da400d80b927261a9c029819d01fa296c08582f70102054c7c18f8f07ce394a029c0550a3d00fe003801b004600e404c80b9008a10dc2f7839b002a00940048553271621cc205805300d2034c88783e9091211fc07e8adb021627d4aa6803f0246054c05088f311ea23dc2df908e81a7014c04c80070012008c00d8039017201142f784372716102c034873522c61cdc43986b30c2e0e6c00a801d004a43e42a9851f1a3e51342c882bb27de038c14c812313ea02f601f8e0d014340c40cf8eb680d325543244053800e00e49c5801b08160264004802310e602e402286b30c2e10dc2f7839b003a4e4c38787130632014c39b8069221e0fa423f80fd15b6042c4fa82f71ff20204046c1531b79020647088e3064e2372034c51f1a3e01560b4944d05a647d452c40538c920fa49e24045886e17bc1cd8015004a4e2c9af8b8b051619342a285d10b22102c35d86b907d203a48d8851e8073008c00385ef086e4e4c04c853d0072160c0228085254602d42b1841d0e4a1f8c598935f0c32558cae74045800e008c01c801b0012026402284bb097a)) (q (ReplayFast.packedGroup 6 0x866055820c81c7050c4b380e2824314cc29d8120842b195432b8102841f10142048101295a3ec2106c0b30215081e3328c3c840b30d42268c6484073f6ca2592d0801f1b4c602400b801e002ca6141ff8206489c0ca41f7845605320f9d58728ad07861db8ba083b7021c31341d98a1e4eba001c0031159075e00186a283ab000c74841d18006337a0e6c00319c507160018ce68387000c76f41bd800636920dcc0031e5906d60018f1a8367000c78641b180063c1a0d7c00319c106ae0018f268353000c76841a780063b4a0d2c0031d99068e0018edc8343000c767419f80063b520cec0031db1066e0018ed6832b000c7854193800633b20c8c0031de1063e0018ef28317000c7704189800636820c3c0031b3906160018eda8307000c795418180063cc20bfc0031c6d05f60018f3682f7000c787417780063d120b8c0031dfd058e0018f2e82b7000c788415980063c7a0abc0031e39054e0018f02829b000c777414980063bea0a3c0031de905160018f228287000c784414180063be209fc0031e6504e60018da2826b000c78b412f80063cd2090c0031e71047e0018f04822f000c792411180063ca2087c0031e8104360018f008217000c6cd410980063cf2081c0031e7d04060018f1881ff000c77540fd80063ba207cc0031dd903de0018f4281d7000c77e40e98006369a073c0031e29038e0018ee481bf000c67840dd800633a206dc00319c903560018cea81a7000c67740c980063372062c1ef0cba0a1200cc2bb0396064400c401f803e004c071402180424ba406d40bd985e177c4f384f1231603fc6278a5316420bc424e8c3d0a1a314c1c480bd0d2a19e435c86b518861cfc62894471106219c17286d5189216dc8a58b56817b279c286850b0a0a313c4e1918b05b60b4c4f384550d9a56fc2398049073604041ed91890a8e4a14a6281b3035e432c2da83c703322fcc4e58bfb0e7e55e462840b5890e209c24089e7059619ec36d8c2e80db02dc03684c70106251a036c003016656fc263808300c238ec03686fd016a3cd42f6822b13c600d489c8f16816b000c38f891d0a763ce2036c0032b7e0aac79180b31c76113c31180bd1e6a01b478b80b5080e166447c40bd8006113c20a84eb0246139c22f95bf016638ec11580910f0a1494409855322fe218478b408984560222041c08300c102d60018f33080e3c5a041c0030cbe3c02030c09f015e0182036c417082a044410f806c80c356fc7f680031e121cbc21686230a6202d40598433070a0b9c71c847510b23c0c1de8061000601f4784816b1d9e04940aa808314e62cbc2f584d9073502d60018f090e5e188c78280b521d23b3c0018f0908ee055458e8859164d02d60018f091e0a11dc39786231dc6438461c40a788ee1ffc32340a18c4613c434b409f813602bc6ed409b80063bda04ac095073502662638040812b0a7428e84bd0de20e6a046c65f2909022604890d72711019602480652a01018e0e0846922724dc42b884070d7210140314085882e107c2ee4081975a11345e3407982960c6c38f8aae80e3000c79d4069895a4c5a033c62d1102094c32c82831a5e480a032c46907b101562f793930f95011e044929d0982130c05f843d0bde4e4c02385730b0a4f940e68618800f022421b8007097217bc1cd40539c6237bc9e18e1c808b21ac6c34043874a1c2411240418e4e0edc3148ff90e021994612403f8b4a037a01ecdf322d638ba01cc71f09b649341244031886e17bc2bc87110f5a066a006c899001a277424e8892801b003424b88a0805b10dc2f785d50bb60dc2013c1850e9e1d4c3a58c04804743942f0401ba4364c1a00ac4370b460ff41f7864921b24942006c10508be126444c4009811212e41cd4007814e0852001c015040a02cc00d800d000e0054004800300f22a240e0845f016e008c7ac8153004e00b438186bf095a1e7c444889d04463f72016ca89080e42d47eb9051217a088c33383ab13221eda013c4072b2e000c6698cd11d863a1c76595cb0da600b44ce895c8047070422f83c900060b9c033807116ba05147ce401ba272003600a80031bc602cc00680150012000c21a801b081202dc4dc95bf0a5201e40118031004e3e02018c14126ea1e0c3d0800302a61b140c69051075642f2011c00300f239447438eb51d96054c07c809e803700340038009002a10d400180b7004601e400d8f811d3e009e81e907f02a61afc3cf889d2129006e0018079003600d49ba87830f4221bc4ab88611f2a054c95b909b24e60ffc83693fd206221842a9846111a242d4828928d1fad008e0018015001a401400a80031cee181c1f390108037000c728819f1d69003600a803d004610540048015013205ac0068041008626e2006c023000e002400a8099003602e4032800d0006107c14d814d1c1604c400193750efa36ec5558e288037001c00480150046000c05b8415084200ec0138045021a00fc01880530aa600e420f887b2bb6006c39c87968073107c26b8618804f0ffc9fe80ac8047005401e80070012005401c8003004e02640b580230082102402a844f18c220f40868045043e4e7c8ca8b1f0a6653dc8514041808221b202ac0150072002404c816b0087102400180270086006a022c003004e3e0483b9087263220b40fa404391d22c842258739164e) (ReplayFast.packedGroup 6 0x443980271bae118c252853b005a228c6d5892100463892016cdd70a7e4e2c205945107c2328c0238e1c804f02ac6c98d911b3214cc011c6670fb10016055802307fa00149f680b8800b008c0138c610a7e008c1fe80ab01724edc6308dd3011a0394013843f0b4e16840028dd7005a06ec33d845b02a2502c02f8529086602146ee93750f061e848c3948f1ff21c7c0a58520805b0a84a0580870866464c97e8393090619ec22c94fb073636ac2f593b90efa377496489211c69009e0118c6107fa02ac29e80b9013e017c21f80a70b4e464c07782630726008c1fe80ab01724edc23c808d010e0884167917d08663184282839b250a0b1c02f80a70a1a039429e8529005a4c8c68585e91bae1184013402d8156499c6eb86c52a7e36ac37e838f0239009e355956d181e3792011c0e5005a00bc29e80231946327496d8276804700b4017853d01ca008c2a985791bae4ce404f402380b600b422680a92646008c37e802705b60b2447e854c804f00b401780e5168a14f405580b9010e1134225852904260c0c2f080f1073610743d8861b094a375c1c680271c45008e02d80a9264600b4226808d005e14f405580e50172021c110852903a617bc04f919700ba03c4011405d85b60b2402e854d2ada03b2054c02d089a00bc29e80ab01ca02e429485e90bca02a4164805d03ce55b404f80ed8c5a0f5c6d586c51bad02a605580e5005a02e4043802f044214f402d844d0bd202a42f2808d1ba604a436180f103a6186c1b680ec81e317bc3a640ed8d5623f4a2982c70ebe03b4879826281db185414392e904c6154434940a9a9ea231202dc02d005e14f405580e50172021c226844b0a52499c2bd8dd701da49b402d85e5038e4b1410f8243273e530431483b70f061e840c681510152079c094814f1569016e076802d089a15ec046802f0a7a02ac07280b9010e0884225820903f61b6c47e816500b619ec0e98621071e0b5c88a841f275a53043148527156a0e5ca3940ed8af600b4226808d005e14f405580e50172021c2f485e103be03c4076814f0253212c212874c81e315ec1c7875104861c6c2da868d250503b6a6080f080b708242bd80ab0172073c1dc805b25fa10943a886c3009e03b2046c2df059a0b6416e86850d8e47642a6857b042500be05580e5005a02e4043844d089604a40468dd70b020f5c2bc84d509be13841cd88c5005e24ac99e408d810a02346ee408582461b0caa78009005207ac04282cd05ba476426f838f042502366e98137084e374c9ba87810fe21df440387f9006a021c0fa847720620f346d583e30aa6117c451859728ba1ce42f08629076e02343638166826f327c64e81611c3104a607287b11bae04a470893031c1d04a607292db1bb500b60728dd3015602e411b80870806375c016812922e2383caba81b70836076c314873b076e386470b865f0d8104a605580b9046e100c6eb8129036e076c38f873b0c2a18a41db8b9f0a763792016c2370806375c05580b9087203946e98137036e1c7c31483b702be00b40b68e2b1c5214ec32f891c805b1c7c231939504ba00b426e8cfb0ec632da0b6c1b70e3e45e404681670d8e0e7c65d408d9962023465b416782ce0586490816082cf3fe40f28161805236aa0afcc9f193a384470c825d22f2023470b41378806375c09b91711c1d04de2018dd702534b6c04f41198bbe279c61740e58156361205fc0ab024604a47208d80815702ac08540a7889a0762052c20d22e205fa051c223114d0156214816e809b00d46eb40398456544c4f1403189921d0a00bc3bf084e4bca002cd0b08720004a368087000a49c42f885f3061628a400d400580020fdc1858439083e00149374013933e374a002d46d0ae215e488984b10b5e28a48c982d50f9605b2000c439010e17bc2319393002600041fb830b0fae16ac9db938b08b200140728619298a0124229400587ee4edc22c8439010e12dc264940b151d000600084630bde02c40438219006243cc01c86188003004c10c80011b02363c6c68d910252044a000c087000200c48794001843e004c5ac8463279a129421c85ef002e1ec4ae4872d009a000400280930efa436c40394db1b6614cc0b0404dab921cb402a804d1c1e044c6da404d8a5e505c3be8783100e1e840538db302aa059c280401788c6087c25280871c36222422f8031234d004e23184a50bde10e410c88a3002e004c026805f00ba028c78987e30c9a1cb48a490f307be087c22f80a500aa386c29b824080ab251402a8e0e814b36346c880558a66029a00bc0b10872021c00b80550b0e15e412282d107da502c6558217276e05ca00bc4390bde4e4c00b83df010e0fc42f7861921e6057c23184c30162086490d80bf29be029200bc5ef0c3243cc0af80b10432005c02580a5849243cc09b835926ba046405287e2848b01541ea83f084834f2470d423d80be50b211cc4ff15a5074e14381d2846f56b4119c20d017106de0db821f273e53ac3c0841f0fe21aa430c4231896614f4a75422f95d23094a0d8bd08453505c880918e808f17bc94680472062154c8798619043e1bf49ba878321fe1e843c287bb006a10dc11493cf231e12942318138845306247118e0f00be199c446404782462d640998dc9008e383a112c52b087210d40a040a7884e029a110c4430c69))) (q (q (ReplayFast.packedGroup 6 0x9c2018dd7008e465422f801b009a00bc0ed92d10bd61bf407989e2805f000c01384030e29009e04280ab0172000c00d8435010a113cadf8529004e027ca0b87850a4a00bc7f68e351026154c01889811bad00c600d80851fda04cc04486ff0e0e505c3c28525102632e465a88510f7613c496d86c528a2155470c8dab081a12a4415805f00cd00be00d80852a1e4f0c6f94027837e000c9f68435089e56fc00d80270062375c9cf878321fe00bc0998461260100be6eb939f0f0a1eecadf801b010a37ac33283ab232a47dc3ba8bad23820a1422f8553005e0edc1b081ed0cd100c600180311946329c07040318006006c04293c3192a344c0704027837e000c7118cbb196e386496d80e11bad000e00d8085004e00c4085803d0266505c3c287830a4a43fc020844d006e21a46eb80431fda000c33183e12b2e2b244db80bc80871c04330860b23ad000e0df8cbb196e000c70c4041807a14dc018801b010a45c46eb80372b2e01047f686610fb1010601e941722e2375c29b878321fe565c01880370f0a1eec2928133003602140008663243201040f8808115ae1f44a0d835706ce0db43688c1717fe2fdc63783a1070e0ac201ec0311bb500de00d808500a500c604280ab017214f400d8435010a076c2f58031089e0fdc6eb804d10d208c46f78e310dfa19944f14031810e14f421a844f2b8e102a017c01b1ba24f0c6e44027808e378c00d8ddf004e1b0c6d5910505fe375c2a991db234e027c22f8904804f009c04280ab27d602e2013c0270036021400085290a7a027c01889ab0131009e00d8001004e027ca6094170f0a1df429287f9005e022440991e1055e154c2ac8187136a375c8f483f71bee01549478dab08ea4cea017c09f282e1e143ef85252982006c0428001015638bc01e8dff0cc6375c0218569074a1c241a5860f1b9e07b4156855300963dba013c01b004e4b443b986fd0246022404881bd1c5e1e140ed86630a4a5292013c45f232a11b46eb401b80023782002c53b0fb1000e9ef801a8003042c058802f008a000c05580051bba36146f18ddf0002027c09980271bae49343eb845f24f63762013c0ab1b0a37940018ddd0002027c2538dd3004e37540998535075601149be89210f0636ac3d09405290500060018ddd1bca374c0558d85192632440858439000205846eb400180020112017c0370215000e001802f1b7d009e3828227004d00be0558d8500ba042c05880051bbe37546e983a50e7637941db802f0da6013a02ed57500b6375c649839080b745c404f404f8ed22e8a000c0052aae1adc02585870fae483c222924d1ba6000401880ab005e1d2430d9283011a1884a9c85f3191632b410d813108a2261a022cdbf0007011400280b1009e01140018004809f1ec402240038b6e02ac0014047810a374a022c0ab1b0a042c02280b11ba5011602280471bb604cc111804f1109011e02d8dd30066011402e8047030e062407481bd047e4d7c37e95870a7204cc2969471027210946d5405b806601140cc82690446000404f8e2f1c6a04ac09987c50125013e3c287bb009e016a022c0851ba6042c01b80310332085c02e80ab005e023404a8045015636643e68d92812b017404280950332085c6e98223168207bc65681ac812b066410b80ab1b1253543df8b40811b02ac310871f1b121cec31481e0810b02c4085405d821602c40728033045a04c46e980930f0a1eec1d2804700b703146ef40479bc600de0588000805f374c0028001006202ac01780b9009e011c01b4031806238c432e8e34809f0eac6f240478246011c04f813300b5011e0ed861513a500de055802f086a00dc05c8087046e087c0008005008e12cc0ed8203012a184c30a804f289208bc59e8bed2836305c60f8759073a38c2023c0371ba6027c6f288950a72506c56b4037805e00146e980ab0a7a027c0238d931b32199c36983ab00b600dc027405b815602fc0bf404f9846506c5734047800200bc29e809f043e00146e980ab0266505c3c287830f761e846f283ab113a08ec0a8810500620a0c129844d0172464c05e8037a2364702018c65f0cce38ba017cde5000200146e983ab006e06f47148e2f010e10e429986670e7200bc01840379ba60eac00080050cbe08cc04384390e7200bc29d8031a382305a017d11b076e208c1b190cd0a76244c2268c2f2492177a016d1951bad009e29c8013826600dc2674001815602e400285ef0026187430c91f10aa6000421280e50d8621cc6e984372726021c2318027271640c46eb89d707ee161c1e982d3046a00b2009c0050156000421280e50d8621cc6e984370bde4e4c0098233010e118c0ed804f029e154c013938b2062375c4eb955b07ee0f4c1698235042e00b6ac78a5c804f021c226841d0a0a4edc3944013815602e4013871f0dfa0014000842501ca1b0c21b85ef2726118c12f84a5005a154c30b801307720b1498f90311bad004e21286c3086e17bc9c98dd306de1c3410b8013122900b643990f30486085c0fe8e1d1f62025c4914027800a000421280e50d8621cc21b8629076e22e455e8abf0c6a106c8b18abb0b8a377a000c2330002375c23184a5010e10dc2f79393000a374c4398027005e40947188cb70a664a340168dd1114621ec01887430d8618a41db84dd157100be1198dd3000a) (ReplayFast.packedGroup 6 0x16dc36b80048007000c027801fa2720002009d595028d000e0228003009e0134018801303ae02dc204802b000e0c44061936b0342050c29492dd023d004e045818f013a02e2001c18f00a6013402780450006004c003801f08120ffc016401f800e011401e803526d6007c9cf877d100e00e401b812f0cca409201cc1850cca070a01bc1f5004900d609f81031242067200fc007086e09a4227939f0f061e8400f819b204a0eac0928bad2382506c564401f886e113c294800702d6007c0aa896f024a29bc01b401f833a00e49b58477016a0812009c00300a601340278045006a0154009810f02fa05dc023866500ad004e02a8035008a09a4018808300ae004c0c280f7124204ba009c03500aa09a401880830a52011401e808b0292006c009926d00b6007c10582112ada01cc9d082510101007e01d92df255e01ec2cf9353003d016e01d838500b24fec42f85d70db6549c3f54013802601cc9cf85e90f0a154ca6640138bda09a40188083185e04642ef845f1312216417d801318a61cbc07c4057a1d227544068a7908b655b408385de80ab00d4022840907fe111c0388109005a187c1074035806a1024038813f0212040c10a80a0806b01b408781770242081a001c053009e000c29e84351371000e026804f00a6015429e84b3008a00d403881090cb2000a02ac3110291014e022808b02b9013e018809a809b00c4026818f043205fc04e81b103660c140d0800703ee0dfc0bd404d841a05fc026916b031d0136000803b036a02cc01881b902fe4a3401a80fd007a023c8ca87850f02117c3dd87f10392154c02681ed12ee05fc04787830f421e143ef8031037209a47fb8f6f02620e94156834706960c1c37e92d725a206144b7812e809b51f407b40318062011610c817e806300fc8b8818f029a011402580eb0aa6505c3c190ff0a6e04cc27b804d0062117ca4480c903a206943018190809b505c3c285250582070422f8889081e4da40ff404ba6e20002023c17702ae24840d1404583ee03aa00bd22f102e201c216852b094e0efc23b80170c4a13f43188c68808700cc0f94041838a0374349403f816e000201ec22b01d500e60ce936b033d00ae030817a8037002c16484090402006c2f285e70aee1b6a00dc02b036607dc00d402b81d608ac00d40259242044200dc2010812002c8fb85530bc9002e013802b0016016a00cc08b033a060c7588068801702dc013802b006a00ec02b81e311e2006c00581df0032065403e81a103d2049405d90312796154c2ae814303161dcc06681ca80330b540f1800b00ae23c4013802b016e0b2400c819d024a4ee443087830f421b7c08183b90a7624841d593bf027e126c29e8c1880330b540f181df0036015c478803b004e00ac16e916b251a009407e8185024a4ee481887850f06154c3ef87a10032072c4d38ff7055a0e944b7834b0d0604ba012c02700564a340f1800b0036015c47880b705921b7c01180f90386049403c90310c52154c012402f824a04c40d4402585920b5405b83b90dbe00ec0ef81e300ae072c0fc821f273e1e043f881c9005e07a40ee859f089a0092017c9a50b92241a016c13f022e534c0ce402b816605fa013c01b004d008e29d8022804f07040c7402587fe015c52c80fb00de1ac200dc00b0036101405b80b302fe1134224806f00ea0b240ef81e300ae0b5416882dd05b623c40b4802503d2033c068802709ea152c2a2839b0056136c259861903aa0ee409081751651009e16a82db02d200940f480cf01820b24a7784730d6a0ee412a80d902660602012c1df03ce0b541648025084244fc03e83b1122e0d8c1b0835b09d64a443e0401b83be015c059817f03c623c401d807b01ae032c09d81250349004e0be80e3025d002e02b840903be02dc00581e3016605fc00988f10076006c03d88ed0195004e0ef81e300ae04cc01d807b01ae04ec065400b8382063c00980b302fe169c005401380ae078c00988f1013e102405b801b089e23b4063920a803710240f181e703be00fc04f95bf016e02cc0bf85a705aa0b2429483b9003606ac0be92dd0345006e041806104ae47041388b5a8027077c20482d505920b4416e803b1889002e29b81e300ae4b6c36288f1033d0016086865b0009000e2f680388003042c0428dd3007a0394099802701221e0c87f8003003600046ee93871ba9000600d803d01ca02140058133004e02443be807f005a000405593e7027a092c459802f0026530c6f1401381ca00f4042800b0266009c048877d00fe00b49f3802f0452006c0558001049604f454985fd1eea198c6ec823d1bbd002e01e800328d203943a38027010a00046ee8dd31bc236ac00993c30a5e05549bf89450d7e4c34035877d104a436c00581150612123c2804013800237840018ddd007a51a407280270e1214bc009403d9bb6039401680031bba00f46eb8377260e1b0c6d581131bb100f600d80851ba600b401e8de50cca03940018ddd004e10e4490939f1b561e1400493e70a4a17ac3048dbe807b00b495680e5004e1b0c6d580910f061e8402380031bba25bc6ea40379ff253b47fa40318806266a017c0031bb900b6016846d01ca117c017402d81ca009c22f802c805f009c0018ddd128a376a013c08500021cf46f0400381563614042801b0e7a021405580b90006)) (q (ReplayFast.packedGroup 5 0x2600283e1002a00240b8810d0b32196c624821d0b5a4fd433c86d716ad00260058015000608340bf84370bde21cc9c5800910f6003c81885530a82132430c4015ab7e00141f08003041a05fc0c980d5002a10dc014802c802b002c002820d02fe00440ca95bf027e11dc081853107c20424397865f0dd202d42e6400f841a00bc0bf400b8016007c0c7400b8016063c00080030b0610dc2f79393000a0f84106817f016e4dc420281c115121ca42b8938b08be11a4093884900ca010406d8cbf1289002e0058003041a05fc0078015002e000420281c11512027c22795bd08be089400c80ff008605f200cc0050b3230ea00bc00507c24fd40254015809200141f0801527ea014200ac00500920f84000840503820054278847713ce274461a85c10b7e2d545b08c36802b000c000801501be034c0be95cb016e565c0bb802300f9005620280050b32312432d865d02f1003e0058001001e005c05b8014802f039c29b8001000a055c2cc8c6b0cba02dc0a94015800a055c2cc81530cba1134624400f800a0f8401385b28017000c106817f0306040406a8193000a0f8403f800b021200049b8840503822a249fa806508be3ec40078435027e279c45d801702b604b4a4f819c801f000c106817f02022a247d8803301aa064c20280650be6070422f9371016e1f2c2278195033a14a4051400b80161014000400b800617bc02480d5032600141f0938b07b601944248728800b002c00281488017051c001800b0bde0054a16801d2539002e0a3800f000a002c0108c6080271ec40c7400b80024fec00c800b00260402010c00f000a08340bf85290a7e00041c293fb013e11fc28784790a0a009400c84610d8a0694001838508ea01641ff820d02fe23c48f98021024627344c493750d9e04142518780803308340bf885b003100960008003004e063c3d88013a4964dc2007c005000608340098147086605c400781af039a04040148c610a7a246401f816b02b204d40a980b90cbe1cbc1c288591669003e2638003041a05fc01f814918c20ff429e80b900b600ec00d93fb139a020c2d08197138602b2002c00f031e004c002400f800200c40158437000600142f780090b6e08340bf802507fe02dc439887b076e00d47f68629001d00d6106817f005e164c81880f51809009621b80030bde0024106817f028a067c05b8025023d00c60158003000a16dc05b853d055621cc08f80230221001600281710062063c04d8003041a05fc23091c50fe643fc29b813327d2134c10f86fd26bd00c601580010006083405b8063080a046a015c171000b051c00093fb0c4616dc00585af0cf2) (q (ReplayFast.packedGroup 3 0x8340bf800d002a13c4009801108ee003c0bd816302ee011c1d590e921c229e489d8c008027004c004810b0812131c05b8083002a13c4004810b081200141f08477016a30d200ac0090216102400995bf0281004e04f800f814a003600180130011002e001820d02fe1dfc3f7939f0392087c2a990f28013002c106817f001245c404d40098292002c001820d02fe002422681b728961c7c00283e10792102c03b8075089200542f78007001e2184818845f0aa607f426e800d073500560058003041a05fc004800507c20f2420580b7089a06dc38f83b728961c4c03b8449021a27d41cf87392b22099c25986710471) (ReplayFast.packedGroup 2 0x80af002a0024085800d09e2030c29f80090006042c00680b70f620014106817f000e002c0a98159034e07d4aa094ec80170024085800d000602dc2f78437000a08340bf801b00161f6c3fd8890801b0024085840900061ec42db800507c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32353 : (runProg 6 (evenMask 217) (s32353,get4 s32353 0) p32353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h16 h21 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7593 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z1025,Z4670,Z1025,Z1025⟩,⟨Z1854,(R Z5709 u36 36),Z1854,Z1854⟩,⟨Z2766,(R Z6839 u4 4),Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3882,(R Z7758 u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1224 u8 8),Z5083,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2217 u108 108),(R Z5870 u120 120),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),Z6977,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4256,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z5213,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2405,Z6274,Z2405,Z2405⟩,⟨Z3172,(R (R (R Z7106 u21 21) u85 85) u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z789 16),Z4490,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1565 27),Z5428,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2583,(R Z6715 u4 4),Z2583,Z2583⟩,⟨Z3375,Z7360,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3749,(R (R Z7624 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1106,(R Z4710 u120 120),Z1106,Z1106⟩,⟨(R u101 Z1902 101),(R Z5743 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6872 u4 4),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z324 u8 8),Z4110,Z7788,(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5120,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6005 u4 4),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R Z7000 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z670,Z4314,Z670,Z670⟩,⟨Z1502,(R (R Z5273 u36 36) u120 120),Z1502,Z1502⟩,⟨Z2431,(R (R Z6425 u21 21) u85 85),Z2431,Z2431⟩,⟨(R Z3205 u128 128),Z7139,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z898,(R Z4538 u120 120),Z898,Z898⟩,⟨(R u16 Z1614 16),(R Z5460 u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2623,(R Z6742 u4 4),Z2623,Z2623⟩,⟨Z3472,Z7392,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3799,Z7654,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1138,Z4929,Z1138,Z1138⟩,⟨(R u101 Z1998 101),(R Z5774 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2843,Z6920,Z2843,Z2843⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4162,Z7846,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨(R u101 Z2320 101),(R (R Z6050 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7031,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z705,(R Z4356 u120 120),Z705,Z705⟩,⟨Z1518,(R Z5323 u120 120),Z1518,Z1518⟩,⟨Z2488,Z6480,Z2488,Z2488⟩,⟨Z3263,Z7170,Z3263,Z3263⟩⟩,⟨⟨Z927,(R Z4570 u36 36),Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5485,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2654,(R Z6794 u4 4),Z2654,Z2654⟩,⟨Z3564,Z7510,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7695,(R u65 Z129 65)⟩,⟨(R Z1195 u85 85),Z5039,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2128 44),(R Z5813 u120 120),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2870,Z6956,Z2870,Z2870⟩⟩,⟨⟨(R u74 Z504 74),Z4202,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),Z5181,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2368,Z6130,Z2368,Z2368⟩,⟨Z3105,Z7083,Z3105,Z3105⟩⟩,⟨⟨Z765,Z4414,Z765,Z765⟩,⟨Z1540,Z5382,Z1540,Z1540⟩,⟨Z2560,Z6578,Z2560,Z2560⟩,⟨Z3280,Z7337,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z973 91),Z4616,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1765,Z5535,Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R (R (R Z6815 u4 4) u21 21) u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3613,(R (R Z7568 u21 21) u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R (R Z7599 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z1030,(R Z4678 u120 120),Z1030,Z1030⟩,⟨(R u104 Z1863 104),(R Z5716 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2776 u38 38),(R Z6845 u4 4),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4054,(R Z7762 u128 128),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,Z5089,Z1229,Z1229⟩,⟨Z2222,(R Z5954 u4 4),Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z6982,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4272,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1469 u21 21),(R Z5218 u120 120),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2412,(R (R Z6349 u21 21) u85 85),Z2412,Z2412⟩,⟨Z3178,Z7113,Z3178,Z3178⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4512,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u27 Z1572 27),Z5441,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2587,(R Z6720 u4 4),Z2587,Z2587⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R (R Z7628 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z1110,(R Z4718 u120 120),Z1110,Z1110⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2811,(R Z6876 u4 4),Z2811,Z2811⟩⟩,⟨⟨Z352,Z4118,Z7794,Z352⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5129,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6010 u4 4),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2956 57),Z7006,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4322,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1506,Z5292,Z1506,Z1506⟩,⟨Z2435,(R (R Z6436 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3209,(R Z7144 u128 128),Z3209,Z3209⟩⟩,⟨⟨Z908,Z4546,Z908,Z908⟩,⟨(R u16 Z1623 16),(R Z5464 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2632,(R Z6765 u4 4),Z2632,Z2632⟩,⟨Z3495,(R (R Z7489 u21 21) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3816,Z7658,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1142 u85 85),Z4955,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R (R Z5779 u36 36) u120 120),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2853 u120 120),Z6926,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4174 u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1380 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2335,Z6066,Z2335,Z2335⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7035 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4368,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1524,Z5333,Z1524,Z1524⟩,⟨(R u121 Z2523 121),Z6510,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z7310,Z3268,Z3268⟩⟩,⟨⟨Z932,(R Z4580 u36 36),Z932,Z932⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨Z2662,(R Z6800 u4 4),Z2662,Z2662⟩,⟨Z3570,Z7522,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3861,Z7719,(R u72 Z174 72)⟩,⟨Z1201,(R Z5063 u36 36),Z1201,Z1201⟩,⟨(R u74 Z2152 74),(R Z5828 u120 120),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2881,(R (R Z6960 u21 21) u85 85),Z2881,Z2881⟩⟩,⟨⟨(R u74 Z509 74),(R Z4214 u36 36),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),(R Z5188 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2377 u102 102),Z6152,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3132 121),Z7092,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4430 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1544,Z5394,Z1544,Z1544⟩,⟨Z2567,(R Z6600 u128 128),Z2567,Z2567⟩,⟨Z3284,Z7341,Z3284,Z3284⟩⟩,⟨⟨(R u91 Z982 91),(R Z4636 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1799,(R Z5555 u120 120),Z1799,Z1799⟩,⟨(R Z2699 u120 120),(R Z6820 u4 4),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3619,(R (R Z7575 u21 21) u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R (R Z7603 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z1035,Z4686,Z1035,Z1035⟩,⟨(R (R u37 Z1888 37) u38 38),Z5724,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2784,(R Z6851 u4 4),Z2784,Z2784⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4084 u36 36),Z7766,(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1235 72),Z5095,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2229 44),(R (R (R Z5978 u4 4) u21 21) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2944 121),Z6989,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,Z4290,Z639,Z639⟩,⟨Z1483,Z5228,Z1483,Z1483⟩,⟨Z2416,(R (R Z6401 u21 21) u85 85),Z2416,Z2416⟩,⟨Z3184,Z7124,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z859 65),Z4520,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5447,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2591,(R Z6726 u4 4),Z2591,Z2591⟩,⟨Z3388,Z7383,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7640,(R u65 Z34 65)⟩,⟨Z1114,Z4726,Z1114,Z1114⟩,⟨(R u37 Z1974 37),(R Z5760 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,(R (R Z6880 u4 4) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4130,(R Z7836 u128 128),(R u104 (R u72 Z389 72) 104)⟩,⟨(R Z1330 u10 10),Z5136,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2296 37),(R Z6022 u4 4),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2976 121),Z7023,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4330 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1510,Z5305,Z1510,Z1510⟩,⟨(R u44 Z2441 44),(R (R Z6442 u21 21) u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3233,(R Z7162 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z914,(R Z4554 u36 36),Z914,Z914⟩,⟨(R Z1653 u80 80),(R Z5472 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2644,(R Z6769 u4 4),Z2644,Z2644⟩,⟨Z3531,(R (R Z7497 u21 21) u85 85),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3824,Z7676,(R u1 Z100 1)⟩,⟨Z1147,Z5005,Z1147,Z1147⟩,⟨Z2064,(R (R Z5784 u36 36) u120 120),Z2064,Z2064⟩,⟨(R Z2857 u120 120),Z6930,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z495 74),Z4179,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1384 91),Z5162,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z6094,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3066 44),Z7057,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z724,(R Z4384 u36 36),Z724,Z724⟩,⟨Z1530,Z5366,Z1530,Z1530⟩,⟨Z2537,Z6550,Z2537,Z2537⟩,⟨Z3272,(R (R Z7322 u21 21) u85 85),Z3272,Z3272⟩⟩,⟨⟨Z936,(R Z4588 u36 36),Z936,Z936⟩,⟨(R Z1737 u38 38),(R Z5504 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2676,(R (R Z6805 u4 4) u128 128),Z2676,Z2676⟩,⟨Z3577,Z7529,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z181,Z3868,Z7736,Z181⟩,⟨Z1206,Z5070,Z1206,Z1206⟩,⟨(R u74 Z2163 74),(R Z5849 u120 120),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2924 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4230,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z5195,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R (R Z7096 u21 21) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4446,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1548,Z5405,Z1548,Z1548⟩,⟨Z2573,Z6666,Z2573,Z2573⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨Z1007,Z4650,Z1007,Z1007⟩,⟨Z1813,Z5606,Z1813,Z1813⟩,⟨(R u101 Z2732 101),(R Z6826 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3635,(R (R Z7579 u21 21) u85 85),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R (R Z7620 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1039,(R Z4696 u120 120),Z1039,Z1039⟩,⟨(R u101 Z1897 101),Z5735,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6855 u4 4) u128 128),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z300,Z4094,Z7784,Z300⟩,⟨(R u72 Z1244 72),Z5108,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u44 Z2236 44),(R Z5990 u4 4),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2948 57),Z6996,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,(R Z4300 u120 120),Z665,Z665⟩,⟨(R Z1498 u85 85),Z5261,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2424,(R (R Z6406 u21 21) u85 85),Z2424,Z2424⟩,⟨Z3201,Z7133,Z3201,Z3201⟩⟩,⟨⟨Z883,Z4528,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5453,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R (R Z6730 u4 4) u128 128),Z2600,Z2600⟩,⟨Z3446,Z7388,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7648,(R u65 Z62 65)⟩,⟨Z1132,Z4904,Z1132,Z1132⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5767 u36 36),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2829,Z6889,Z2829,Z2829⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4146,Z7840,(R (R u72 Z400 72) u80 80)⟩,⟨(R u74 Z1347 74),Z5141,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2311 101),(R (R Z6027 u4 4) u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),Z7027,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z696 u10 10),Z4346,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1514,Z5315,Z1514,Z1514⟩,⟨(R u16 Z2451 16),Z6456,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R Z3258 u128 128),(R Z7166 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z922,(R Z4562 u36 36),Z922,Z922⟩,⟨(R (R Z1657 u80 80) u128 128),Z5479,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2648,(R Z6776 u4 4),Z2648,Z2648⟩,⟨Z3546,Z7503,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,Z7685,(R u65 Z118 65)⟩,⟨Z1181,Z5022,Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z5789,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,Z6949,Z2863,Z2863⟩⟩,⟨⟨(R u74 Z499 74),Z4186,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1389 91),Z5175,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2359,Z6106,Z2359,Z2359⟩,⟨(R Z3100 u128 128),Z7064,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4406 u120 120),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1535,(R Z5377 u36 36),Z1535,Z1535⟩,⟨Z2553,Z6564,Z2553,Z2553⟩,⟨Z3276,(R (R Z7330 u21 21) u85 85),Z3276,Z3276⟩⟩,⟨⟨(R u91 Z964 91),Z4598,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1760 u102 102),Z5508,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2683,(R (R (R Z6809 u4 4) u21 21) u85 85),Z2683,Z2683⟩,⟨Z3594,(R Z7560 u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z187,Z3876,Z7754,Z187⟩,⟨Z1214,Z5076,Z1214,Z1214⟩,⟨Z2207,Z5854,Z2207,Z2207⟩,⟨(R u121 Z2932 121),(R (R (R Z6970 u21 21) u85 85) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4244,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R Z5204 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2395,Z6248,Z2395,Z2395⟩,⟨(R u121 Z3150 121),(R (R Z7102 u21 21) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4464,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1554 27),Z5420,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2579,Z6676,Z2579,Z2579⟩,⟨Z3339,Z7356,Z3339,Z3339⟩⟩,⟨⟨Z1018,Z4662,Z1018,Z1018⟩,⟨Z1847,Z5661,Z1847,Z1847⟩,⟨(R Z2748 u85 85),(R Z6833 u4 4),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3642,(R (R (R Z7587 u21 21) u85 85) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R Z7594 u21 21) u85 85),(R u1 Z5 1)⟩,⟨Z1026,Z4672,Z1026,Z1026⟩,⟨(R u104 Z1856 104),(R (R Z5713 u36 36) u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2768,(R Z6842 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3883,Z7759,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1225 u8 8),(R Z5084 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2219 u108 108),(R Z5871 u120 120),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),Z6978,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z560,Z4258,Z560,Z560⟩,⟨(R u91 Z1429 91),Z5214,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,Z6281,Z2406,Z2406⟩,⟨Z3173,Z7108,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z790 16),(R Z4500 u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1566 27),Z5431,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2584,(R Z6717 u4 4),Z2584,Z2584⟩,⟨Z3376,(R Z7361 u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R (R Z7625 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1107,(R Z4712 u120 120),Z1107,Z1107⟩,⟨(R u101 Z1903 101),(R Z5747 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2806,(R (R Z6873 u4 4) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u72 Z332 72),Z4112,Z7789,(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5125,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2246 44),(R Z6006 u4 4),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2953 57),Z7003,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z4316,Z671,Z671⟩,⟨Z1503,(R Z5274 u36 36),Z1503,Z1503⟩,⟨Z2432,(R (R Z6428 u21 21) u85 85),Z2432,Z2432⟩,⟨(R Z3206 u128 128),Z7140,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z901,(R Z4540 u120 120),Z901,Z901⟩,⟨(R u16 Z1618 16),Z5461,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2626,(R Z6743 u4 4),Z2626,Z2626⟩,⟨Z3475,Z7395,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,Z7655,(R u65 Z67 65)⟩,⟨Z1139,Z4930,Z1139,Z1139⟩,⟨(R u101 Z1999 101),(R (R Z5775 u36 36) u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2847,Z6921,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z443 65),Z4164,(R Z7848 u128 128),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),Z5147,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R Z6052 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7032,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z706,Z4360,Z706,Z706⟩,⟨Z1519,Z5325,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z6484,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3265,(R Z7171 u128 128),Z3265,Z3265⟩⟩,⟨⟨Z929,(R (R Z4574 u36 36) u120 120),Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5486,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,(R Z6795 u4 4),Z2656,Z2656⟩,⟨Z3566,Z7512,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7696 u128 128),(R u65 Z130 65)⟩,⟨(R Z1196 u85 85),Z5058,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2142 u10 10),Z5816,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨Z2872,Z6957,Z2872,Z2872⟩⟩,⟨⟨(R u74 Z506 74),Z4206,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1394,(R Z5183 u120 120),Z1394,Z1394⟩,⟨Z2371,Z6132,Z2371,Z2371⟩,⟨(R u57 Z3106 57),Z7085,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z766,Z4416,Z766,Z766⟩,⟨Z1541,Z5383,Z1541,Z1541⟩,⟨Z2562,Z6579,Z2562,Z2562⟩,⟨Z3281,Z7338,Z3281,Z3281⟩⟩,⟨⟨(R u91 Z977 91),Z4622,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1786 u36 36),(R Z5538 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2695 u120 120),(R (R (R Z6816 u4 4) u21 21) u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3614,(R (R Z7569 u21 21) u85 85),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R (R Z7600 u21 21) u85 85),(R u1 Z12 1)⟩,⟨Z1031,(R Z4680 u120 120),Z1031,Z1031⟩,⟨(R Z1868 u108 108),Z5718,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2777 u38 38),(R Z6846 u4 4),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,Z4078,Z7763,Z247⟩,⟨(R u72 Z1230 72),Z5090,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u44 Z2224 44),(R Z5956 u4 4),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2941 121),Z6983,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4276 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1470,Z5219,Z1470,Z1470⟩,⟨Z2413,(R (R Z6350 u21 21) u85 85),Z2413,Z2413⟩,⟨Z3180,Z7114,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4514 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1580 91),Z5443,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2588,(R Z6721 u4 4),Z2588,Z2588⟩,⟨Z3384,Z7367,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R (R Z7631 u21 21) u85 85) u128 128),(R u65 Z31 65)⟩,⟨Z1111,(R Z4720 u120 120),Z1111,Z1111⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2813,(R (R Z6877 u4 4) u128 128),Z2813,Z2813⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4122,Z7833,(R u104 (R u72 Z383 72) 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5131,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),(R Z6014 u4 4),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2973 121),Z7007,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,Z4324,Z679,Z679⟩,⟨Z1507,(R Z5294 u120 120),Z1507,Z1507⟩,⟨(R u44 Z2436 44),(R (R Z6438 u21 21) u85 85),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3210 u128 128),Z7159,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z910,Z4548,Z910,Z910⟩,⟨(R u16 Z1626 16),(R Z5467 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2639,(R (R (R Z6766 u4 4) u21 21) u85 85),Z2639,Z2639⟩,⟨Z3508,(R (R Z7491 u21 21) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,Z7673,(R u65 Z71 65)⟩,⟨(R Z1144 u85 85),Z4957,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5780 u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2854 u120 120),Z6927,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4176 u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1381 91),(R Z5154 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,Z6082,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7036 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4378,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1526,Z5341,Z1526,Z1526⟩,⟨(R u121 Z2525 121),Z6518,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,Z7317,Z3269,Z3269⟩⟩,⟨⟨Z933,(R Z4582 u36 36),Z933,Z933⟩,⟨(R (R Z1733 u36 36) u38 38),Z5497,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2665,(R Z6801 u4 4),Z2665,Z2665⟩,⟨Z3572,Z7525,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z175,Z3862,Z7720,Z175⟩,⟨Z1202,Z5065,Z1202,Z1202⟩,⟨Z2160,(R Z5843 u120 120),Z2160,Z2160⟩,⟨(R Z2882 u40 40),(R (R Z6961 u21 21) u85 85),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u74 Z510 74),Z4218,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1399 27),Z5190,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2379 u102 102),Z6154,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3136 121),Z7093,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4432 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1545,Z5400,Z1545,Z1545⟩,⟨Z2568,Z6654,Z2568,Z2568⟩,⟨Z3288,Z7343,Z3288,Z3288⟩⟩,⟨⟨Z985,Z4640,Z985,Z985⟩,⟨Z1801,(R Z5568 u120 120),Z1801,Z1801⟩,⟨Z2700,(R Z6823 u4 4),Z2700,Z2700⟩,⟨Z3620,(R (R Z7576 u21 21) u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R (R (R Z7604 u21 21) u85 85) u128 128),(R u65 Z19 65)⟩,⟨Z1036,Z4688,Z1036,Z1036⟩,⟨(R u101 Z1894 101),Z5725,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2786,(R Z6852 u4 4),Z2786,Z2786⟩⟩,⟨⟨(R Z272 u38 38),Z4086,(R Z7767 u128 128),(R Z272 u38 38)⟩,⟨Z1238,(R Z5098 u120 120),Z1238,Z1238⟩,⟨(R u44 Z2230 44),(R (R (R Z5980 u4 4) u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2945 121),Z6990,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z640,Z4292,Z640,Z640⟩,⟨(R Z1494 u85 85),(R Z5231 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2417,(R (R Z6402 u21 21) u85 85),Z2417,Z2417⟩,⟨Z3192,(R Z7127 u128 128),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z866 65),Z4522,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R Z5450 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R Z6727 u4 4),Z2592,Z2592⟩,⟨Z3390,Z7384,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7643,(R u1 Z41 1)⟩,⟨Z1115,Z4728,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5763 u36 36),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2819,(R (R Z6882 u4 4) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4131,Z7837,(R u104 (R u72 Z392 72) 104)⟩,⟨(R Z1331 u10 10),Z5137,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2304 101),(R Z6024 u4 4),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),Z7024,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z686 16),(R Z4332 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1511,(R Z5308 u120 120),Z1511,Z1511⟩,⟨(R u44 (R u16 Z2442 16) 44),(R (R Z6444 u21 21) u85 85),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3234,Z7163,Z3234,Z3234⟩⟩,⟨⟨Z918,(R Z4556 u36 36),Z918,Z918⟩,⟨(R Z1654 u128 128),Z5473,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2645,(R Z6770 u4 4),Z2645,Z2645⟩,⟨Z3540,(R (R Z7498 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3825,Z7678,(R u1 Z101 1)⟩,⟨Z1148,(R (R Z5017 u36 36) u120 120),Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R (R Z5785 u36 36) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R Z6931 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z496 74),Z4180,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1385 91),Z5165,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),Z6096,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3069 44),Z7058,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z726 16),Z4398,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1531,Z5370,Z1531,Z1531⟩,⟨Z2541,Z6554,Z2541,Z2541⟩,⟨Z3273,(R (R Z7326 u21 21) u85 85),Z3273,Z3273⟩⟩,⟨⟨(R u27 Z941 27),Z4592,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1752,(R Z5505 u120 120),Z1752,Z1752⟩,⟨Z2677,(R (R (R Z6806 u4 4) u21 21) u85 85),Z2677,Z2677⟩,⟨Z3589,(R Z7530 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3873,Z7737,(R u72 Z184 72)⟩,⟨Z1208,Z5072,Z1208,Z1208⟩,⟨(R Z2164 u108 108),Z5850,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6967 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4234,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5197,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,(R Z6166 u128 128),Z2388,Z2388⟩,⟨(R u121 Z3143 121),(R (R Z7097 u21 21) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z776,Z4448,Z776,Z776⟩,⟨Z1549,(R Z5408 u120 120),Z1549,Z1549⟩,⟨Z2574,Z6668,Z2574,Z2574⟩,⟨Z3321,Z7351,Z3321,Z3321⟩⟩,⟨⟨(R Z1010 u4 4),Z4652,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1814,(R (R Z5613 u36 36) u120 120),Z1814,Z1814⟩,⟨(R u101 Z2734 101),(R Z6827 u4 4),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3637,(R (R Z7582 u21 21) u85 85),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R (R Z7621 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z1040,Z4700,Z1040,Z1040⟩,⟨(R u101 Z1898 101),Z5736,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6869 u4 4),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4096,Z7785,(R Z321 u8 8)⟩,⟨Z1254,(R Z5111 u120 120),Z1254,Z1254⟩,⟨(R u44 Z2239 44),(R Z5992 u4 4),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2949 57),Z6997,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,Z4304,Z666,Z666⟩,⟨(R Z1499 u85 85),(R Z5264 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2427,(R (R Z6410 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3202,Z7134,Z3202,Z3202⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨(R u91 Z1597 91),(R Z5454 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R (R (R Z6735 u4 4) u21 21) u85 85),Z2616,Z2616⟩,⟨Z3454,Z7389,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3786,Z7649,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1133,Z4910,Z1133,Z1133⟩,⟨(R u101 Z1995 101),(R Z5769 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2830,Z6896,Z2830,Z2830⟩⟩,⟨⟨Z406,Z4148,(R Z7841 u128 128),Z406⟩,⟨(R u74 Z1350 74),Z5142,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u101 Z2313 101),(R (R Z6028 u4 4) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),Z7028,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4348,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1515,Z5316,Z1515,Z1515⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6460,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨(R Z3259 u128 128),Z7167,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z924,(R Z4564 u36 36),Z924,Z924⟩,⟨(R (R Z1658 u80 80) u128 128),Z5480,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2649,(R Z6777 u4 4),Z2649,Z2649⟩,⟨Z3550,Z7506,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3833,Z7688,(R u65 Z125 65)⟩,⟨Z1183,Z5026,Z1183,Z1183⟩,⟨(R u121 Z2106 121),Z5793,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2864,Z6950,Z2864,Z2864⟩⟩,⟨⟨(R u74 Z500 74),Z4190,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1390 91),Z5177,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,(R (R Z6117 u21 21) u85 85),Z2361,Z2361⟩,⟨(R (R Z3101 u108 108) u128 128),Z7065,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z739,(R Z4408 u120 120),Z739,Z739⟩,⟨Z1537,(R (R Z5378 u36 36) u120 120),Z1537,Z1537⟩,⟨Z2554,(R Z6566 u128 128),Z2554,Z2554⟩,⟨Z3277,(R (R (R Z7331 u21 21) u85 85) u128 128),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z967 91),(R Z4608 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1761 u102 102),(R Z5532 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2687,(R (R (R Z6812 u4 4) u21 21) u85 85),Z2687,Z2687⟩,⟨Z3596,(R Z7565 u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z191,Z3879,Z7755,Z191⟩,⟨Z1216,Z5077,Z1216,Z1216⟩,⟨Z2209,(R Z5857 u120 120),Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z6972,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4246,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),Z5208,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z6250,Z2401,Z2401⟩,⟨Z3155,(R (R Z7103 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z783 16),Z4468,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1558 27),(R Z5421 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2580,Z6684,Z2580,Z2580⟩,⟨Z3341,Z7357,Z3341,Z3341⟩⟩,⟨⟨Z1019,Z4664,Z1019,Z1019⟩,⟨Z1848,(R (R Z5668 u36 36) u120 120),Z1848,Z1848⟩,⟨Z2753,(R Z6834 u4 4),Z2753,Z2753⟩,⟨Z3644,(R (R Z7588 u21 21) u85 85),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R (R Z7595 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z1028,Z4674,Z1028,Z1028⟩,⟨(R u104 Z1857 104),(R Z5714 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2771,(R Z6843 u4 4),Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3886,Z7760,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1227 u8 8),Z5085,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2220 u108 108),Z5872,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),Z6979,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z565,Z4260,Z565,Z565⟩,⟨(R u91 Z1430 91),Z5215,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,Z6283,Z2409,Z2409⟩,⟨Z3174,Z7109,Z3174,Z3174⟩⟩,⟨⟨(R u16 Z793 16),Z4504,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1570 27),Z5432,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2585,(R (R (R Z6718 u4 4) u21 21) u85 85),Z2585,Z2585⟩,⟨Z3378,Z7364,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R (R (R Z7626 u21 21) u85 85) u128 128),(R u65 Z28 65)⟩,⟨Z1108,(R Z4714 u120 120),Z1108,Z1108⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5748 u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2808,(R Z6874 u4 4),Z2808,Z2808⟩⟩,⟨⟨(R u72 Z334 72),Z4114,(R Z7790 u128 128),(R u72 Z334 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5127,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z6007 u4 4),Z2276,Z2276⟩,⟨(R u57 Z2954 57),Z7004,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4318,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1504,(R Z5275 u36 36),Z1504,Z1504⟩,⟨Z2433,(R (R Z6433 u21 21) u85 85),Z2433,Z2433⟩,⟨(R Z3207 u128 128),Z7141,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z904,Z4542,Z904,Z904⟩,⟨(R u16 Z1620 16),Z5462,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2627,(R Z6746 u4 4),Z2627,Z2627⟩,⟨Z3489,(R Z7396 u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,Z7656,(R u65 Z68 65)⟩,⟨Z1140,Z4934,Z1140,Z1140⟩,⟨(R u101 Z2000 101),(R Z5776 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,Z6922,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R Z7852 u128 128),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),(R Z5151 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,Z6056,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7033 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z707,Z4362,Z707,Z707⟩,⟨Z1520,Z5326,Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z6488,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3266,(R Z7172 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z930,(R (R Z4576 u36 36) u120 120),Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5488,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2658,(R Z6796 u4 4),Z2658,Z2658⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z7699,Z139⟩,⟨(R Z1197 u85 85),Z5059,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2148,(R Z5819 u120 120),Z2148,Z2148⟩,⟨Z2874,(R Z6958 u128 128),Z2874,Z2874⟩⟩,⟨⟨(R u74 Z507 74),Z4210,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),Z5184,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2374,Z6146,Z2374,Z2374⟩,⟨(R u57 Z3112 57),Z7090,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z768,Z4420,Z768,Z768⟩,⟨Z1542,Z5387,Z1542,Z1542⟩,⟨Z2563,Z6596,Z2563,Z2563⟩,⟨Z3282,Z7339,Z3282,Z3282⟩⟩,⟨⟨(R u91 Z979 91),Z4624,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u36 36),(R (R Z5547 u36 36) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2696 u120 120),(R (R (R (R Z6817 u4 4) u21 21) u85 85) u128 128),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3615,(R (R Z7572 u21 21) u85 85),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R (R Z7601 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z1032,Z4682,Z1032,Z1032⟩,⟨(R u37 Z1879 37),(R Z5721 u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),(R (R Z6847 u4 4) u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4080,Z7764,(R (R Z269 u8 8) u38 38)⟩,⟨Z1232,Z5091,Z1232,Z1232⟩,⟨(R u44 Z2226 44),(R Z5974 u4 4),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,Z4286,Z618,Z618⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2414,Z6362,Z2414,Z2414⟩,⟨Z3181,Z7115,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4516 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1584 91),Z5445,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,(R Z6722 u4 4),Z2589,Z2589⟩,⟨Z3385,Z7368,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R (R (R Z7632 u21 21) u85 85) u128 128),(R u65 Z32 65)⟩,⟨Z1112,Z4722,Z1112,Z1112⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2815,(R Z6878 u4 4),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z385 72),Z4124,Z7834,(R u72 Z385 72)⟩,⟨Z1307,(R Z5134 u120 120),Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z6016 u4 4),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R Z7008 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,Z4326,Z680,Z680⟩,⟨Z1508,Z5295,Z1508,Z1508⟩,⟨Z2438,(R (R Z6440 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3211,Z7160,Z3211,Z3211⟩⟩,⟨⟨Z911,Z4550,Z911,Z911⟩,⟨Z1628,(R (R Z5469 u36 36) u120 120),Z1628,Z1628⟩,⟨Z2641,(R Z6767 u4 4),Z2641,Z2641⟩,⟨Z3512,(R (R Z7492 u21 21) u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3820,Z7674,Z88⟩,⟨(R Z1145 u85 85),Z4963,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5782 u36 36),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z2855 u120 120),Z6928,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z491 74),Z4177,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1382 91),(R Z5155 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z6086,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7055 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z717,Z4380,Z717,Z717⟩,⟨Z1527,Z5364,Z1527,Z1527⟩,⟨(R u121 Z2529 121),Z6533,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,(R (R Z7320 u21 21) u85 85),Z3270,Z3270⟩⟩,⟨⟨Z934,(R Z4584 u36 36),Z934,Z934⟩,⟨(R (R Z1734 u36 36) u38 38),Z5500,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R Z6803 u4 4),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3574,Z7526,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3864,Z7721,(R u72 Z178 72)⟩,⟨Z1203,Z5066,Z1203,Z1203⟩,⟨(R u74 Z2161 74),(R Z5847 u120 120),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2915 57),(R (R Z6962 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4222,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1401 27),Z5193,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2380 u102 102),Z6156,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3137 121),(R Z7094 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4442,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1546,Z5403,Z1546,Z1546⟩,⟨Z2570,Z6658,Z2570,Z2570⟩,⟨Z3289,Z7344,Z3289,Z3289⟩⟩,⟨⟨Z989,Z4642,Z989,Z989⟩,⟨Z1811,Z5587,Z1811,Z1811⟩,⟨(R u37 Z2703 37),(R Z6824 u4 4),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3632,(R (R (R Z7577 u21 21) u85 85) u128 128),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R (R Z7618 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z1037,Z4690,Z1037,Z1037⟩,⟨(R u101 Z1895 101),(R Z5728 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2788,(R Z6853 u4 4),Z2788,Z2788⟩⟩,⟨⟨(R u72 Z287 72),Z4088,(R Z7768 u128 128),(R u72 Z287 72)⟩,⟨(R u72 Z1239 72),Z5104,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2233 44),(R Z5984 u4 4),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨Z642,Z4296,Z642,Z642⟩,⟨(R Z1495 u85 85),Z5233,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2418,(R (R Z6404 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3193,Z7131,Z3193,Z3193⟩⟩,⟨⟨(R u65 Z872 65),Z4524,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z5451,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2593,(R Z6728 u4 4),Z2593,Z2593⟩,⟨Z3441,Z7386,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7646,(R u1 Z42 1)⟩,⟨(R Z1117 u21 21),Z4730,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z5764 u36 36) u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2824,(R (R Z6883 u4 4) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),Z4140,Z7838,(R u104 (R u72 Z395 72) 104)⟩,⟨Z1344,(R Z5138 u36 36),Z1344,Z1344⟩,⟨(R u101 Z2307 101),(R (R Z6025 u4 4) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),Z7025,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4342,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1512,(R Z5309 u120 120),Z1512,Z1512⟩,⟨(R u16 Z2445 16),(R (R (R Z6445 u21 21) u85 85) u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3251,Z7164,Z3251,Z3251⟩⟩,⟨⟨Z920,(R Z4558 u36 36),Z920,Z920⟩,⟨(R (R Z1655 u80 80) u128 128),Z5475,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2646,(R Z6773 u4 4),Z2646,Z2646⟩,⟨Z3543,(R (R (R Z7500 u21 21) u85 85) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3828,Z7679,(R u65 Z116 65)⟩,⟨Z1158,(R Z5020 u36 36),Z1158,Z1158⟩,⟨(R u121 Z2093 121),(R Z5787 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2860,(R (R Z6946 u21 21) u85 85),Z2860,Z2860⟩⟩,⟨⟨(R u74 Z497 74),Z4182,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1387 91),Z5171,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z6098 u128 128),Z2356,Z2356⟩,⟨Z3074,Z7059,Z3074,Z3074⟩⟩,⟨⟨(R u16 Z728 16),Z4400,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1533,(R Z5374 u36 36),Z1533,Z1533⟩,⟨Z2547,Z6556,Z2547,Z2547⟩,⟨Z3274,(R (R Z7327 u21 21) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),Z4594,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1754,Z5506,Z1754,Z1754⟩,⟨Z2681,(R (R (R Z6807 u4 4) u21 21) u85 85),Z2681,Z2681⟩,⟨Z3591,Z7552,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3874,Z7738,(R u72 Z185 72)⟩,⟨Z1210,Z5073,Z1210,Z1210⟩,⟨Z2170,Z5851,Z2170,Z2170⟩,⟨(R u121 Z2930 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4238 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z5201,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,(R Z6168 u128 128),Z2389,Z2389⟩,⟨(R u121 Z3144 121),(R (R Z7098 u21 21) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4456 u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1551,Z5409,Z1551,Z1551⟩,⟨Z2577,(R Z6670 u128 128),Z2577,Z2577⟩,⟨Z3322,(R Z7352 u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1011,(R Z4658 u120 120),Z1011,Z1011⟩,⟨Z1817,(R Z5616 u36 36),Z1817,Z1817⟩,⟨(R u101 Z2738 101),(R Z6829 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3639,(R (R Z7583 u21 21) u85 85),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R (R (R Z7622 u21 21) u85 85) u128 128),(R u65 Z24 65)⟩,⟨Z1041,Z4704,Z1041,Z1041⟩,⟨(R u101 Z1899 101),Z5737,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6870 u4 4),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z4098,(R Z7786 u128 128),(R Z322 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5115,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),(R Z5994 u4 4),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),Z6998,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z668,Z4308,Z668,Z668⟩,⟨Z1500,(R Z5269 u36 36),Z1500,Z1500⟩,⟨Z2429,(R (R Z6412 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3203,Z7135,Z3203,Z3203⟩⟩,⟨⟨Z895,Z4532,Z895,Z895⟩,⟨(R u91 Z1598 91),Z5456,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,(R Z6737 u4 4),Z2618,Z2618⟩,⟨Z3469,Z7390,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7650,(R u65 Z64 65)⟩,⟨Z1134,Z4914,Z1134,Z1134⟩,⟨(R u101 Z1996 101),(R (R Z5770 u36 36) u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2831,(R Z6900 u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4150 u36 36),(R Z7842 u128 128),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1351,(R Z5144 u120 120),Z1351,Z1351⟩,⟨(R u101 Z2316 101),Z6030,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),Z7029,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4352,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1516,Z5318,Z1516,Z1516⟩,⟨(R u104 Z2463 104),Z6472,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3260 u128 128),Z7168,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z925,(R Z4566 u36 36),Z925,Z925⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5482,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2651,(R (R Z6778 u4 4) u128 128),Z2651,Z2651⟩,⟨Z3551,Z7507,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,Z7691,(R u65 Z126 65)⟩,⟨Z1184,Z5029,Z1184,Z1184⟩,⟨Z2112,Z5799,Z2112,Z2112⟩,⟨Z2866,Z6954,Z2866,Z2866⟩⟩,⟨⟨(R u74 Z501 74),Z4194,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1391 91),(R Z5179 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2365,(R (R Z6118 u21 21) u85 85),Z2365,Z2365⟩,⟨(R Z3102 u108 108),Z7066,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,Z4410,Z763,Z763⟩,⟨Z1538,(R Z5379 u36 36),Z1538,Z1538⟩,⟨Z2557,(R Z6568 u128 128),Z2557,Z2557⟩,⟨Z3278,Z7333,Z3278,Z3278⟩⟩,⟨⟨(R u91 Z970 91),Z4610,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1762,Z5533,Z1762,Z1762⟩,⟨Z2688,(R (R (R Z6813 u4 4) u21 21) u85 85),Z2688,Z2688⟩,⟨Z3602,(R Z7566 u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z194,Z3880,Z7756,Z194⟩,⟨Z1219,(R Z5078 u36 36),Z1219,Z1219⟩,⟨Z2211,(R Z5863 u120 120),Z2211,Z2211⟩,⟨(R u121 Z2934 121),Z6973,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4250,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),Z5211,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,Z6254,Z2403,Z2403⟩,⟨Z3158,(R (R Z7104 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z784 16),Z4472,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1560 27),Z5424,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2581,(R Z6712 u128 128),Z2581,Z2581⟩,⟨Z3372,Z7358,Z3372,Z3372⟩⟩,⟨⟨Z1021,Z4666,Z1021,Z1021⟩,⟨(R u104 Z1850 104),(R Z5671 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2755,(R Z6835 u4 4),Z2755,Z2755⟩,⟨Z3645,(R (R Z7591 u21 21) u85 85),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R (R (R Z7596 u21 21) u85 85) u128 128),(R u1 Z10 1)⟩,⟨Z1029,Z4676,Z1029,Z1029⟩,⟨Z1860,(R Z5715 u36 36),Z1860,Z1860⟩,⟨(R Z2774 u38 38),(R Z6844 u4 4),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3891,Z7761,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1228,Z5088,Z1228,Z1228⟩,⟨(R Z2221 u108 108),(R (R Z5902 u21 21) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2939 121),Z6980,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4270,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,Z5216,Z1447,Z1447⟩,⟨Z2411,Z6288,Z2411,Z2411⟩,⟨Z3175,Z7112,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z796 16),Z4506,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u27 Z1571 27),Z5436,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2586,(R Z6719 u4 4),Z2586,Z2586⟩,⟨Z3380,Z7365,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R (R Z7627 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z1109,(R Z4716 u120 120),Z1109,Z1109⟩,⟨(R u37 Z1969 37),(R Z5749 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2810,(R Z6875 u4 4),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z335 72),Z4116,Z7792,(R u72 Z335 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R Z6008 u4 4),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),Z7005,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4320,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1505,(R Z5276 u36 36),Z1505,Z1505⟩,⟨Z2434,(R (R Z6434 u21 21) u85 85),Z2434,Z2434⟩,⟨(R Z3208 u128 128),Z7143,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z906,Z4544,Z906,Z906⟩,⟨(R u16 Z1622 16),Z5463,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2630,(R (R Z6747 u4 4) u128 128),Z2630,Z2630⟩,⟨Z3491,(R Z7397 u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3813,Z7657,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1141,Z4952,Z1141,Z1141⟩,⟨(R u104 Z2042 104),(R Z5778 u36 36),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2852,Z6923,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z486 74),Z4168,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1379 91),(R Z5152 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,Z6058,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7034,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4364,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1521,(R Z5330 u36 36),Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z6494,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3267,Z7308,Z3267,Z3267⟩⟩,⟨⟨Z931,(R Z4578 u36 36),Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5490 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2660,(R Z6797 u4 4),Z2660,Z2660⟩,⟨Z3569,Z7519,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3860,Z7703,(R u72 Z172 72)⟩,⟨(R Z1198 u85 85),Z5062,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u74 Z2150 74),Z5820,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2877,(R (R Z6959 u21 21) u85 85),Z2877,Z2877⟩⟩,⟨⟨(R u74 Z508 74),Z4212,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1396 27),(R Z5187 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2376 u102 102),Z6150,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z3118 57),Z7091,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z770,Z4428,Z770,Z770⟩,⟨Z1543,Z5390,Z1543,Z1543⟩,⟨Z2564,(R Z6598 u128 128),Z2564,Z2564⟩,⟨Z3283,Z7340,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),Z4626,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u36 36),(R Z5550 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2698 u120 120),(R Z6819 u4 4),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3616,(R (R Z7573 u21 21) u85 85),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R (R Z7602 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z1033,Z4684,Z1033,Z1033⟩,⟨(R u37 Z1885 37),Z5723,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2779 u38 38),(R Z6850 u4 4),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4082 u36 36),(R Z7765 u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨(R u72 Z1233 72),(R Z5092 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2227 44),(R (R (R Z5977 u4 4) u21 21) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2943 121),Z6988,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z621,Z4288,Z621,Z621⟩,⟨Z1477,(R Z5225 u36 36),Z1477,Z1477⟩,⟨Z2415,Z6364,Z2415,Z2415⟩,⟨Z3183,Z7116,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4518,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1585 91),Z5446,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2590,(R Z6725 u4 4),Z2590,Z2590⟩,⟨Z3386,(R Z7369 u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7633,(R u65 Z33 65)⟩,⟨Z1113,Z4724,Z1113,Z1113⟩,⟨(R u37 Z1973 37),(R (R Z5757 u36 36) u120 120),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2816,(R Z6879 u4 4),Z2816,Z2816⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4128,Z7835,(R u104 (R u72 Z386 72) 104)⟩,⟨Z1329,Z5135,Z1329,Z1329⟩,⟨(R u37 Z2291 37),(R Z6018 u4 4),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),Z7022,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z681,Z4328,Z681,Z681⟩,⟨Z1509,Z5297,Z1509,Z1509⟩,⟨(R u16 Z2439 16),(R (R Z6441 u21 21) u85 85),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3219,Z7161,Z3219,Z3219⟩⟩,⟨⟨Z913,Z4552,Z913,Z913⟩,⟨Z1634,(R Z5471 u36 36),Z1634,Z1634⟩,⟨Z2642,(R Z6768 u4 4),Z2642,Z2642⟩,⟨Z3515,(R (R Z7495 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,Z7675,(R u1 Z99 1)⟩,⟨(R Z1146 u85 85),(R Z4975 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R Z5783 u36 36) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R Z2856 u120 120),Z6929,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z492 74),Z4178,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1383 91),(R Z5156 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),Z6092,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z7056,Z3052,Z3052⟩⟩,⟨⟨(R Z721 u80 80),(R Z4382 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1528,Z5365,Z1528,Z1528⟩,⟨(R u121 Z2532 121),Z6536,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,(R (R Z7321 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨Z935,(R Z4586 u36 36),Z935,Z935⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5503 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2675,(R Z6804 u4 4),Z2675,Z2675⟩,⟨Z3575,Z7528,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3866,Z7735,(R u72 Z180 72)⟩,⟨Z1205,(R Z5069 u120 120),Z1205,Z1205⟩,⟨(R u74 Z2162 74),(R Z5848 u120 120),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2916 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4226,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),Z5194,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2381 u102 102),Z6162,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3138 121),(R (R Z7095 u21 21) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4444,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,(R Z5404 u120 120),Z1547,Z1547⟩,⟨Z2571,Z6660,Z2571,Z2571⟩,⟨Z3290,Z7347,Z3290,Z3290⟩⟩,⟨⟨Z1002,Z4644,Z1002,Z1002⟩,⟨Z1812,Z5596,Z1812,Z1812⟩,⟨(R u101 Z2729 101),(R Z6825 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3633,(R (R Z7578 u21 21) u85 85),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R (R Z7619 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1038,Z4692,Z1038,Z1038⟩,⟨(R u101 Z1896 101),(R Z5734 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z6854 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R Z298 u102 102),Z4090,Z7782,(R Z298 u102 102)⟩,⟨(R u72 Z1241 72),(R Z5105 u36 36),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2235 44),(R Z5988 u4 4),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2947 57),Z6995,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,(R Z4298 u120 120),Z647,Z647⟩,⟨Z1496,(R Z5258 u36 36),Z1496,Z1496⟩,⟨Z2420,(R (R Z6405 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3194,Z7132,Z3194,Z3194⟩⟩,⟨⟨(R Z878 u85 85),Z4526,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z5452,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R Z6729 u4 4),Z2594,Z2594⟩,⟨Z3443,(R Z7387 u128 128),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7647,(R u1 Z45 1)⟩,⟨(R Z1119 u21 21),Z4732,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5765 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2827,(R (R Z6888 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4142,(R Z7839 u128 128),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u74 Z1345 74),Z5140,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2310 101),(R (R Z6026 u4 4) u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),(R Z7026 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4344,Z691,Z691⟩,⟨Z1513,Z5312,Z1513,Z1513⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6454,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3257,Z7165,Z3257,Z3257⟩⟩,⟨⟨Z921,(R Z4560 u36 36),Z921,Z921⟩,⟨(R (R Z1656 u80 80) u128 128),Z5478,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2647,(R Z6774 u4 4),Z2647,Z2647⟩,⟨Z3545,Z7502,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,Z7680,(R u65 Z117 65)⟩,⟨(R Z1170 u21 21),Z5021,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2096 121),(R Z5788 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,Z6948,Z2861,Z2861⟩⟩,⟨⟨(R u74 Z498 74),Z4184,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1388 91),(R Z5174 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,(R Z6100 u128 128),Z2358,Z2358⟩,⟨(R (R Z3099 u108 108) u128 128),Z7063,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z4404,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1534,(R Z5376 u36 36),Z1534,Z1534⟩,⟨Z2551,Z6562,Z2551,Z2551⟩,⟨Z3275,(R (R Z7329 u21 21) u85 85),Z3275,Z3275⟩⟩,⟨⟨(R u27 Z954 27),Z4596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1759 u102 102),Z5507,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2682,(R (R (R Z6808 u4 4) u21 21) u85 85),Z2682,Z2682⟩,⟨Z3593,Z7555,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3875,Z7739,(R u72 Z186 72)⟩,⟨Z1212,Z5074,Z1212,Z1212⟩,⟨(R u44 Z2175 44),(R Z5853 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4242,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),Z5202,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,(R (R Z6241 u21 21) u85 85),Z2392,Z2392⟩,⟨(R u121 Z3149 121),(R (R Z7101 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4460,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1552,(R Z5412 u120 120),Z1552,Z1552⟩,⟨Z2578,Z6674,Z2578,Z2578⟩,⟨Z3326,Z7353,Z3326,Z3326⟩⟩,⟨⟨(R Z1014 u4 4),(R Z4660 u120 120),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u104 Z1845 104),(R Z5634 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 Z2740 101),(R Z6830 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3641,(R (R Z7585 u21 21) u85 85),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3747,(R (R Z7623 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u101 Z1901 101),(R Z5739 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u102 102),(R Z6871 u4 4),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4106 u120 120),Z7787,(R Z323 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5996 u4 4),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2951 57),Z6999,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,Z4312,Z669,Z669⟩,⟨Z1501,(R Z5270 u36 36),Z1501,Z1501⟩,⟨Z2430,(R (R Z6413 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3204,(R Z7136 u128 128),Z3204,Z3204⟩⟩,⟨⟨Z896,Z4536,Z896,Z896⟩,⟨Z1606,Z5457,Z1606,Z1606⟩,⟨Z2621,(R Z6738 u4 4),Z2621,Z2621⟩,⟨Z3470,(R Z7391 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R Z7651 u128 128),(R u65 Z65 65)⟩,⟨Z1136,Z4922,Z1136,Z1136⟩,⟨(R u101 Z1997 101),(R Z5773 u36 36),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2832,(R (R Z6919 u21 21) u85 85),Z2832,Z2832⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4152 u36 36),Z7843,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1352 74),Z5145,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2317 101),Z6038,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7030 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4354 u120 120),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1517,Z5320,Z1517,Z1517⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6476,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨(R Z3262 u128 128),(R Z7169 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z926,(R Z4568 u36 36),Z926,Z926⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5484 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,(R (R (R Z6793 u4 4) u21 21) u85 85),Z2652,Z2652⟩,⟨Z3563,Z7509,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3837,Z7693,(R u65 Z127 65)⟩,⟨Z1194,Z5033,Z1194,Z1194⟩,⟨Z2117,(R Z5812 u120 120),Z2117,Z2117⟩,⟨Z2868,Z6955,Z2868,Z2868⟩⟩,⟨⟨(R u74 Z503 74),Z4198,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u91 Z1392 91),Z5180,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2367,(R (R Z6120 u21 21) u85 85),Z2367,Z2367⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7067 u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z764,Z4412,Z764,Z764⟩,⟨Z1539,(R Z5381 u36 36),Z1539,Z1539⟩,⟨Z2558,Z6577,Z2558,Z2558⟩,⟨Z3279,Z7334,Z3279,Z3279⟩⟩,⟨⟨(R u91 Z971 91),Z4612,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1763 u102 102),Z5534,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2693,(R (R (R Z6814 u4 4) u21 21) u85 85),Z2693,Z2693⟩,⟨Z3603,(R (R Z7567 u21 21) u85 85),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3881,Z7757,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1222 u8 8),Z5082,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2214,(R Z5869 u120 120),Z2214,Z2214⟩,⟨(R u121 Z2935 121),Z6976,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4254,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z5212 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,⟨Z3166,(R (R Z7105 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u16 Z787 16),Z4488,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u27 Z1564 27),(R Z5427 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,(R Z6713 u4 4),Z2582,Z2582⟩,⟨Z3373,Z7359,Z3373,Z3373⟩⟩,⟨⟨Z1022,Z4668,Z1022,Z1022⟩,⟨(R u104 Z1851 104),(R Z5689 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2764,(R Z6837 u4 4),Z2764,Z2764⟩,⟨Z3647,(R (R Z7592 u21 21) u85 85),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32353 ok32353)
