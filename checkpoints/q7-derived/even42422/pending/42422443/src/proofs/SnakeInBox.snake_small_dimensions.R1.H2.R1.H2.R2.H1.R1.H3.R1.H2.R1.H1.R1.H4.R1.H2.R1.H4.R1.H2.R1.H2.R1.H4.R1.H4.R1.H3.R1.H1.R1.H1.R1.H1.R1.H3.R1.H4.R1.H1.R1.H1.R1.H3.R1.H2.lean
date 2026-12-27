import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (node (lf 7181017123) (lf 1135017067864358942) (lf 7181017123) (lf 7181017123)) (node (lf 127556839325832) (lf 630578719991365640) (lf 127556839325832) (lf 127556839325832)) (node (lf 131407411994799) (lf 120959567364166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 147337511018500) (lf 1835203) (lf 147337511018500) (lf 147337511018500)) (node (lf 417811) (lf 123159665246294) (lf 417811) (lf 417811)) (node (lf 189124053745688) (lf 9445795890026731372552) (lf 189124053745688) (lf 189124053745688)) (node (lf 991351) (lf 8781713136357328388164) (lf 991351) (lf 991351))) (node (node (lf 12416393353) (lf 131955758227542) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311931) (lf 1044912087350706188) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181492323) (lf 9445723834631716569100) (lf 7181492323) (lf 7181492323)) (lf 17249067259)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 70922862567457) (lf 1112497971423395888) (lf 70922862567457) (lf 70922862567457)) (node (lf 136905372803301) (lf 120957017227296) (lf 136905372803301) (lf 136905372803301)) (lf 3293473))) (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 1080990365681238056) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832738501) (lf 87970057289736) (lf 14832738501) (lf 14832738501)) (node (lf 141303419347121) (lf 140753058660456) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 1237139) (lf 1237139)) (node (lf 1515687) (lf 1117015867252473942) (lf 1515687) (lf 1515687)) (node (lf 14698569883) (lf 7231844329804901122060) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 1071977664975962192) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 981886983952621714) (lf 138554572824700) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570745373) (lf 990890334647713818) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604255219359170628) (lf 96767358402586) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304358772929)) (node (node (lf 106113677893785) (lf 17047486590) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 1112497972765573188) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925227) (lf 8117450185926272122912) (lf 1925227) (lf 1925227)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 11142328850567662002214) (lf 963880282963492908) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6107603027) (lf 129751499767816) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 882808886426894396) (lf 2023635) (lf 2023635))) (node (node (lf 810733705035399300) (lf 109964250480692) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362543145) (lf 846775145363636232) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 130851279847436) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 121506840682651) (lf 105563585773596) (lf 121506840682651) (lf 121506840682651)) (node (lf 103915996946589) (lf 1044933530578911264) (lf 103915996946589) (lf 103915996946589)) (node (lf 61029808365639) (lf 7231970438291049119770) (lf 61029808365639) (lf 61029808365639)) (lf 3252619)) (node (node (lf 11342766243) (lf 1117024659184746520) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 990900781685899334) (lf 1613893) (lf 1613893)) (node (lf 1639370194860933164) (lf 8560280130087163756576) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3277117))) (node (node (node (lf 1188972293469052934) (lf 3211649) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751783085) (lf 1144046258291195948) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832804037) (lf 9445615746041636225032) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 8707908141265799938108) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671546503) (lf 1116999922857476160) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 806232303625043980) (lf 4094124059) (lf 4094124059)) (node (lf 17114603679) (lf 8707745985290935238668) (lf 17114603679) (lf 17114603679)) (lf 141304224653533)) (node (node (lf 121508719730829) (lf 13423181868) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523341855) (lf 14764925020) (lf 8523341855) (lf 8523341855)) (node (lf 9076843046387410583718) (lf 8707755000186771390490) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3358995)) (node (node (lf 10920940896786848227366) (lf 9297996768450533867548) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12027736550504854511682) (lf 135805658841168) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855504637150434525356) (lf 107764756545596) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (node (lf 1342130966965370924) (lf 1008900885805629480) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 8781280757807751200776) (lf 876623) (lf 876623)) (node (lf 1080995317913796782) (lf 140750776959046) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112160656171140) (lf 16644595832) (lf 112160656171140) (lf 112160656171140)) (node (lf 1466515) (lf 1117018065336205412) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 6493947545257412608012) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 1062958370958999622) (lf 2040055) (lf 2040055))) (node (node (lf 50029859676187) (lf 126458871177318) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064438813) (lf 806232304564568090) (lf 33539064438813) (lf 33539064438813)) (node (lf 15772475619) (lf 8781713105571002810380) (lf 15772475619) (lf 15772475619)) (lf 17114816751)) (node (node (lf 18144022470681) (lf 125357211287616) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421873) (lf 1112510066051481648) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835899561) (lf 140748226822176) (lf 136904835899561) (lf 136904835899561)) (lf 3457321))) (node (node (node (lf 1597603) (lf 3260781) (lf 1597603) (lf 1597603)) (node (lf 130304007577741) (lf 1080959579623637036) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 720650712538939400) (lf 14832738445) (lf 14832738445)) (node (lf 1153054011731837104) (lf 882802289357127728) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537345171) (lf 878307491728326696) (lf 10537345171) (lf 10537345171)) (node (lf 1466519) (lf 1117024664285020260) (lf 1466519) (lf 1466519)) (node (lf 51133398294557) (lf 8560009903114404757516) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615675) (lf 1153049056546455632) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521691) (lf 1144052856904466556) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557187765) (lf 10737836064) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681093) (lf 10335420442) (lf 130307497681093) (lf 130307497681093)) (lf 141303956250849)) (node (node (lf 8265006124671624773784) (lf 16913399932) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 7121298999747529801888) (lf 990899682174271556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960547) (lf 9445615759235775758368) (lf 7449960547) (lf 7449960547)) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 16040452263) (lf 1144024268058640428) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 792708306576998408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056371) (lf 8117459208518689669180) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519223940) (lf 1135014320561684532) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 8120639529) (lf 98415418146824) (lf 8120639529) (lf 8120639529)) (node (lf 139103053652125) (lf 792710505600253964) (lf 139103053652125) (lf 139103053652125)) (lf 70926889361469)) (node (node (lf 103914386186381) (lf 136349911810076) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 12617932860) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118569510) (lf 8560136011600552755226) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3178761)) (node (node (lf 11745419427) (lf 6641602571436743295004) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259480481796) (lf 1071965574978715718) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104396091627) (lf 9445777888822361391136) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 92919001325701) (lf 13087506460) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751766697) (lf 9298023803242437673012) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 8781541966586139164680) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 8707755023276515573828) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1253401) (lf 117661167542358) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9396215820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114521759) (lf 8560181039900245147660) (lf 17114521759) (lf 17114521759)) (lf 139104664527037)) (node (node (lf 34636831121435) (lf 16107536428) (lf 34636831121435) (lf 34636831121435)) (node (lf 17114341567) (lf 15570231400) (lf 17114341567) (lf 17114341567)) (node (lf 57731273498665) (lf 1062934181703188506) (lf 57731273498665) (lf 57731273498665)) (lf 3293467)) (node (node (lf 128104447402121) (lf 1026930676673052700) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575462789314) (lf 1062970470351863900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3293515)))) (node (node (node (node (lf 548883) (lf 3391845) (lf 548883) (lf 548883)) (node (lf 4094042157) (lf 9298023796645367906344) (lf 4094042157) (lf 4094042157)) (node (lf 1486246157188972610) (lf 6936669400828223897608) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192107241) (lf 15972810832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745353863) (lf 109964250251288) (lf 11745353863) (lf 11745353863)) (node (lf 1387172460663054386) (lf 138554572865660) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12765696388745191374874) (lf 693631313797922828) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2039929) (lf 8707854103567829532742) (lf 2039929) (lf 2039929))) (node (node (lf 10404369013426501156891) (lf 139653010710654) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977629) (lf 806241100657721370) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 6936696432321592819738) (lf 1876069) (lf 1876069)) (lf 70927023841401)) (node (node (lf 10625612834976808796184) (lf 139650862661696) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744817) (lf 1112497972228702268) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789159081) (lf 7231970441589584003104) (lf 132506789159081) (lf 132506789159081)) (lf 3260715))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 129754184654988) (lf 7084387488397454164012) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449747535) (lf 9445453616455050592264) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8781541988576371720240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670931) (lf 1116999921246863400) (lf 14295670931) (lf 14295670931)) (node (lf 1368215) (lf 1144052859924365436) (lf 1368215) (lf 1368215)) (node (lf 1567303803656110108) (lf 96766418878476) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 16980599019) (lf 8781713149551467921500) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477261) (lf 105563317338136) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021045) (lf 846775146974248992) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081079493) (lf 130852219371546) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506747171700960)) (node (node (lf 319523) (lf 7822194189957278826520) (lf 319523) (lf 319523)) (node (lf 9445602264933327044768) (lf 1071964475467087940) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726115) (lf 8707755003485306273824) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 9371900847131911159852) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 8117414143935113560072) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 9445624781828193304636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1112516660436992008) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811278492) (lf 7231970430594467725324) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 114852675792889672658288700)) (node (node (lf 12684894365) (lf 102265856147496) (lf 12684894365) (lf 12684894365)) (node (lf 4362592315) (lf 16577495108) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 882790194729222170) (lf 131407277777095) (lf 131407277777095)) (lf 3293449)) (node (node (lf 15503515783) (lf 9297933718055750565916) (lf 15503515783) (lf 15503515783)) (node (lf 125907571875973) (lf 135804450734160) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104396091621) (lf 107763951239216) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 756688309476966532) (lf 13087703092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080961229026328744) (lf 1080980471284400186) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430036119) (lf 1152996279988125704) (lf 14430036119) (lf 14430036119)) (node (lf 16712114357) (lf 1044942872669454404) (lf 16712114357) (lf 16712114357))) (node (node (lf 31338296188937) (lf 126457260564582) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029082) (lf 882803942651101196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139653010866334) (lf 990868890010124300) (lf 139653010866334) (lf 139653010866334)) (lf 9445872513900345131196)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (node (lf 12819226783) (lf 16577822828) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598295080) (lf 8707854079378573721626) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3522845)) (node (node (lf 128105521160329) (lf 1080981568782778396) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1071986465699643500) (lf 128106595147973) (lf 128106595147973)) (node (lf 13503584176538449985582) (lf 108864805060676) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3244369)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 7315365933) (lf 131954818482216) (lf 7315365933) (lf 7315365933)) (node (lf 1794243) (lf 8117261021547782684680) (lf 1794243) (lf 1794243)) (node (lf 132507192074417) (lf 130856648556636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1425566) (lf 878294296783290396) (lf 1425566) (lf 1425566)) (node (lf 1098981675520925874) (lf 1080990368634028116) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 8781343810401557757964) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 8781713137456840015942) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120407194837147) (lf 131956831969382) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311901) (lf 1112497969947000858) (lf 68723839311901) (lf 68723839311901)) (node (lf 59930430971973) (lf 8117288053041151606810) (lf 59930430971973) (lf 59930430971973)) (lf 1729453183866994752)) (node (node (lf 1297071879269613592) (lf 15034122324) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 141300197728441) (lf 1112510066856788028) (lf 141300197728441) (lf 141300197728441)) (node (lf 8855486620552901755048) (lf 8707709967489032486944) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 3473779) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 22549241934) (lf 108860778528776) (lf 22549241934) (lf 22549241934)) (node (lf 2007251) (lf 1071953475720052784) (lf 2007251) (lf 2007251))) (node (node (lf 12147957893) (lf 109964250431534) (lf 12147957893) (lf 12147957893)) (node (lf 4362543157) (lf 806229004821676040) (lf 4362543157) (lf 4362543157)) (node (lf 123709890978005) (lf 9395896332) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699)) (node (node (lf 10478164998020239958042) (lf 94568469331996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 106115557138605) (lf 98417028759584) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008066820260036) (lf 792718202181648410) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9482770504547611443392)) (node (node (lf 1368103) (lf 123158725328920) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 108857020432435) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 1044923081460154400) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 1026943871886327852) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330785989) (lf 882780299124572168) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121131093) (lf 1071960072789819452) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268893319) (lf 123158390112320) (lf 10268893319) (lf 10268893319)) (node (lf 12416524441) (lf 1153019920025387016) (lf 12416524441) (lf 12416524441)) (node (lf 17114603739) (lf 8560136003903971360780) (lf 17114603739) (lf 17114603739)) (lf 139105067180221)) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228341807) (lf 1466448) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526567) (lf 9445615755937240875034) (lf 131407143526567) (lf 131407143526567)) (lf 3244301)) (node (node (lf 57727112241161) (lf 9297969746852769595420) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670170696942895236) (lf 129754385449040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590605) (lf 127555160834096) (lf 139104127590605) (lf 139104127590605)) (lf 3211591))) (node (node (node (lf 900812294652502150) (lf 1638467) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1466419) (lf 131956429291584) (lf 1466419) (lf 1466419)) (node (lf 8120885273) (lf 9445723832432693313544) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 8560280149878373056580) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 139651400097918) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 135799081926668) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 1152998479011381260) (lf 17248821409) (lf 17248821409)) (lf 9445872510601273245884)) (node (node (lf 12819112095) (lf 105565599039546) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 17181892736) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608659625) (lf 103364830920736) (lf 128108608659625) (lf 128108608659625)) (lf 3178785)) (node (node (lf 1044936279962468488) (lf 1135039057962696732) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 127556839325892) (lf 76974940848136) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507192090799) (lf 129755526299716) (lf 132507192090799) (lf 132507192090799)) (lf 3211609))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 7181131821) (lf 6862963506918730334248) (lf 7181131821) (lf 7181131821)) (node (lf 127556839309448) (lf 8117197971152999383048) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203773485231) (lf 127556637229126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 147337511141389) (lf 15302418532) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482931) (lf 16107962568) (lf 1482931) (lf 1482931)) (node (lf 189124053729304) (lf 9445804897225986129928) (lf 189124053729304) (lf 189124053729304)) (node (lf 1040503) (lf 9445804930211334963268) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278472) (lf 1117010368419266646) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 33539064504365) (lf 1062947927746248716) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 8707908114877520871436) (lf 15504023779) (lf 15504023779)) (lf 17249067247)) (node (node (lf 1302679) (lf 138550948364346) (lf 1302679) (lf 1302679)) (node (lf 70922862469153) (lf 98418102501424) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789388489) (lf 127554087092256) (lf 132506789388489) (lf 132506789388489)) (lf 3326241))) (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 59927477723149) (lf 1117024660258488360) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480325) (lf 6936696422425988169736) (lf 15906480325) (lf 15906480325)) (node (lf 141303419314353) (lf 130857722298476) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269907) (lf 878307491057238046) (lf 1269907) (lf 1269907)) (node (lf 1515671) (lf 1117024663345496150) (lf 1515671) (lf 1515671)) (node (lf 16846119067) (lf 7305631306099873546252) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 1153042459476590672) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 139654084452478) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899919687724) (lf 1062947928685772826) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 13134604257418583777348) (lf 103364428267546) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304224751809)) (node (node (lf 123708011454621) (lf 136354743648356) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 107764152664132) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 8560172043696106668064) (lf 7449976939) (lf 7449976939)) (lf 3375413))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 11879702695) (lf 123158725492780) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 130851011411976) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 8117450201319434911804) (lf 2023603) (lf 2023603))) (node (node (lf 954848893111255172) (lf 123158390014004) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543129) (lf 882803942382665736) (lf 4362543129) (lf 4362543129)) (node (lf 123709890863261) (lf 140746884644876) (lf 123709890863261) (lf 123709890863261)) (lf 70926889607277)) (node (node (lf 10537361549) (lf 13423050780) (lf 10537361549) (lf 10537361549)) (node (lf 139100905971885) (lf 12013928496) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029808136231) (lf 7305757414586021543962) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 11745435815) (lf 7822176177757792567324) (lf 11745435815) (lf 11745435815)) (node (lf 55531042021381) (lf 1112510067527876678) (lf 55531042021381) (lf 55531042021381)) (node (lf 1639378441399517228) (lf 8707854082677108604960) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3309885))) (node (node (node (lf 1188972293469052932) (lf 3309953) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 132503030849709) (lf 1026930677881012270) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443482325) (lf 891787498379329544) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 891820483728162884) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 1112477078286237708) (lf 4228341787) (lf 4228341787)) (node (lf 17114554583) (lf 9445615748240659480588) (lf 17114554583) (lf 17114554583)) (lf 141304224653501)) (node (node (lf 8117414157133615939724) (lf 117659287601196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575611) (lf 16577691740) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 8781541976481743814682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395)) (node (node (lf 10920940896786378440712) (lf 7896071240443822080028) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027664488512300269574) (lf 140749501890640) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9298240007368015970476) (lf 108864268189756) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (node (lf 1342130966965354530) (lf 7084360464600666636328) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745539) (lf 9445363544462503018504) (lf 745539) (lf 745539)) (node (lf 1144046262788374702) (lf 14764703824) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112161729912964) (lf 16913031292) (lf 112161729912964) (lf 112161729912964)) (node (lf 1482805) (lf 131956832010342) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 6936669403027247153164) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 1071965570347958342) (lf 2089207) (lf 2089207))) (node (node (lf 50031738724379) (lf 16107962563) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860077) (lf 1112477079225761818) (lf 68723570860077) (lf 68723570860077)) (node (lf 15504007331) (lf 9445795892225754628108) (lf 15504007331) (lf 15504007331)) (lf 17114718399)) (node (node (lf 35736342749213) (lf 16107700288) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691421857) (lf 882808893070671932) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108474212521) (lf 7231916398394055458848) (lf 128108474212521) (lf 128108474212521)) (lf 3522857))) (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 130304812884109) (lf 6862999537914772619308) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 8117288043145546956808) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731804336) (lf 8117450194722365145136) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147957907) (lf 109964250382376) (lf 12147957907) (lf 12147957907)) (node (lf 1564839) (lf 1117024664419237990) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 8707583855704349605900) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523833435) (lf 1071986461069115472) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537051025421) (lf 94568200896536) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187741) (lf 12013797408) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 120956614574106) (lf 134706081112293) (lf 134706081112293)) (lf 141303956250817)) (node (node (lf 1008911880453079196) (lf 138555109113976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 990899678147739716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 891800692518862880) (lf 8255299691) (lf 8255299691)) (lf 3522869))) (node (node (node (lf 1122439) (lf 3539321) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 7896161321232462676012) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 7231970428395444469768) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 8560181066288524214332) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519273092) (lf 878307492936286266) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8120639513) (lf 135798813491208) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 8117360102938608271372) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68727329366109)) (node (node (lf 121506572230797) (lf 94568603549726) (lf 121506572230797) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 12617441340) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777123) (lf 8707709964190497603610) (lf 131407277777123) (lf 131407277777123)) (lf 3211529)) (node (node (lf 15503515811) (lf 6862963500321660567580) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 1153030368271532102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639781) (lf 9445795903220870905888) (lf 139104127639781) (lf 139104127639781)) (lf 3178821))) (node (node (node (lf 110511187370117) (lf 13087522846) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607917) (lf 1080969476167958586) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151175) (lf 990866690986868744) (lf 5839151175) (lf 5839151175)) (node (lf 16980582645) (lf 8781541999571487998020) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619768329) (lf 15034024003) (lf 18143619768329) (lf 18143619768329)) (node (lf 138001394393243) (lf 16577036300) (lf 138001394393243) (lf 138001394393243)) (node (lf 139653010899158) (lf 8707754992490189996044) (lf 139653010899158) (lf 139653010899158)) (lf 139104664395965)) (node (node (lf 10551816850933027127318) (lf 136350985551916) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12819325103) (lf 16577790056) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 1071941381092147226) (lf 66527500754985) (lf 66527500754985)) (lf 3326235)) (node (node (lf 101716705222793) (lf 131954818383900) (lf 101716705222793) (lf 101716705222793)) (node (lf 963880284776317062) (lf 1071977669606621276) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826438291503) (lf 129754989428796) (lf 69826438291503) (lf 69826438291503)) (lf 3342667)))) (node (node (node (node (lf 548899) (lf 3457381) (lf 548899) (lf 548899)) (node (lf 3288702989) (lf 123158725460008) (lf 3288702989) (lf 3288702989)) (node (lf 1679555) (lf 7231817306008113594376) (lf 1679555) (lf 1679555)) (node (lf 141303419363565) (lf 17180917840) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11678236806) (lf 131954482806808) (lf 11678236806) (lf 11678236806)) (node (lf 12685090997) (lf 1008923978502946900) (lf 12685090997) (lf 12685090997)) (node (lf 1810651) (lf 8117261023746805940236) (lf 1810651) (lf 1810651)) (node (lf 8658034793) (lf 8781641079862801956934) (lf 8658034793) (lf 8658034793))) (node (node (lf 10404369013426366930962) (lf 1035953271707844708) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311925) (lf 846775146571595802) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430972003) (lf 7231844337501482516506) (lf 59930430972003) (lf 59930430972003)) (lf 70927023841345)) (node (node (lf 1297054836638056472) (lf 1835208) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 141300197744801) (lf 103366106153020) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835670185) (lf 7305757417884556427296) (lf 136904835670185) (lf 136904835670185)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025420) (lf 7822257251347178405932) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7449731143) (lf 96766150443016) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 990888681219424304) (lf 2023669) (lf 2023669))) (node (node (lf 10537345157) (lf 1135014319756378152) (lf 10537345157) (lf 10537345157)) (node (lf 2023591) (lf 98415686901772) (lf 2023591) (lf 2023591)) (node (lf 1567320846287716380) (lf 103363488743436) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599003) (lf 8781713156148537688168) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521677) (lf 13423018008) (lf 51129505521677) (lf 51129505521677)) (node (lf 103916399599773) (lf 1112492472791433248) (lf 103916399599773) (lf 103916399599773)) (node (lf 1099008067021611234) (lf 140747824168986) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506747171700928)) (node (node (lf 811043) (lf 7895981166252251250712) (lf 811043) (lf 811043)) (node (lf 9445602263833815416992) (lf 1112519962998456388) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16846266603) (lf 8781541979780278698016) (lf 16846266603) (lf 16846266603)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 35737416605737) (lf 1008923975818592300) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820741) (lf 8707709954294892953608) (lf 6241820741) (lf 6241820741)) (node (lf 2007157) (lf 990895278289190972) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 109964250579008) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 1062947927477813256) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 7305757406889440149516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 114852565098911132447113276)) (node (node (lf 14832378013) (lf 13423149096) (lf 14832378013) (lf 14832378013)) (node (lf 4362592303) (lf 13289021510) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777063) (lf 8117450182627737239578) (lf 131407277777063) (lf 131407277777063)) (lf 3326217)) (node (node (lf 8486285992611741450374) (lf 1080959578549895196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172896167502018) (lf 127555362160720) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507057823949) (lf 108863462883376) (lf 132507057823949) (lf 132507057823949)) (lf 3293509))) (node (node (node (lf 900803497552822404) (lf 12482797626) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1080969475564880044) (lf 1135039059975962682) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 8560280116893024223240) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 1062957271447371844) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797321) (lf 16107765955) (lf 2214797321) (lf 2214797321)) (node (lf 1126004373065261210) (lf 891811141905858572) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139652608213150) (lf 1044912086343876620) (lf 139652608213150) (lf 139652608213150)) (lf 9445872513900345000124)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (node (lf 17114325167) (lf 15973376110) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 8781641055673546145818) (lf 132506789404901) (lf 132506789404901)) (lf 3359007)) (node (node (lf 828759099802173576) (lf 1117015863360159772) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 110514274869385) (lf 1153057310265835630) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538181550126) (lf 13153992772) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3260753)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 7315234829) (lf 1117002670025932840) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 8707556831907562078216) (lf 1925315) (lf 1925315)) (node (lf 141303419363505) (lf 140752253354076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11678236806) (lf 878296495806578716) (lf 11678236806) (lf 11678236806)) (node (lf 93696104730989123072213014) (lf 1117024663211278420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794259) (lf 87970325725196) (lf 1794259) (lf 1794259)) (node (lf 9445854497302812360888) (lf 9445795924111591833670) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981871590655615122) (lf 1117019164512288870) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661785629) (lf 98416626106394) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328745918533) (lf 8560009910810986151962) (lf 64328745918533) (lf 64328745918533)) (lf 1729453183732744256)) (node (node (lf 88521357631641) (lf 1966304) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557105825) (lf 1062952878165819452) (lf 106115557105825) (lf 106115557105825)) (node (lf 9150634525732254580904) (lf 8781496943784004911136) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211569))) (node (node (node (lf 1155205) (lf 3506547) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 1080969475228434476) (lf 3288719399) (lf 3288719399)) (node (lf 22549241934) (lf 9127460872) (lf 22549241934) (lf 22549241934)) (node (lf 2007219) (lf 8560280138883256778800) (lf 2007219) (lf 2007219))) (node (node (lf 14295441541) (lf 1116999921649516590) (lf 14295441541) (lf 14295441541)) (node (lf 3825639465) (lf 12013600776) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 120955675049996) (lf 139103053766813) (lf 139103053766813)) (lf 16846250171)) (node (node (lf 10805813403) (lf 95667980976156) (lf 10805813403) (lf 10805813403)) (node (lf 106115557138589) (lf 135800424103968) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008067021611204) (lf 8117360110635189665818) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 9482761497348356702400)) (node (node (lf 3154452519) (lf 1008922874964770840) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 108863664291910) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 1062937480238071840) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 1035951071141085228) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832804051) (lf 8117450172732132589576) (lf 14832804051) (lf 14832804051)) (node (lf 8121131061) (lf 1153024867290447932) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 1153057303420731400) (lf 16711622825) (lf 16711622825)) (node (lf 15101288607) (lf 8781496932788888633356) (lf 15101288607) (lf 15101288607)) (lf 139105067049149)) (node (node (lf 12684861581) (lf 95669054717996) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 974928) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 891797393983979546) (lf 131407143297191) (lf 131407143297191)) (lf 3260685)) (node (node (lf 31339370061833) (lf 7084387479601361141788) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 129750358917200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573)) (lf 3227975))) (node (node (node (lf 900812294652502148) (lf 1638595) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 434227) (lf 1117024661869101120) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 8781695088973470040072) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 8707854102468317904964) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520954929289) (lf 131955624009812) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026805) (lf 990890333708189708) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345474209) (lf 8560280119092047478796) (lf 141302345474209) (lf 141302345474209)) (lf 2089087)) (node (node (lf 10671579287) (lf 15033909306) (lf 10671579287) (lf 10671579287)) (node (lf 35738222010417) (lf 846775148047990832) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905372803303) (lf 107762877497376) (lf 136905372803303) (lf 136905372803303)) (lf 3211553)) (node (node (lf 8560118009301034123400) (lf 1144046257217454108) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 110514207752328) (lf 6936606350433440595976) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735783) (lf 130855037943876) (lf 140203907735783) (lf 140203907735783)) (lf 3227993))))) (node (node (node (node (node (lf 286725) (lf 3277149) (lf 286725) (lf 286725)) (node (lf 1342104577880981538) (lf 7084324435803647606824) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 647235) (lf 8559919828922833928200) (lf 647235) (lf 647235)) (node (lf 140203773452463) (lf 129755660517446) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1206988891270258692) (lf 15436636262) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1532083) (lf 136354475868280) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 5903651734897633214476) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 990900775847329862) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 1135024766928781398) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1112518859728715788) (lf 33539064504349) (lf 33539064504349)) (node (lf 15772459235) (lf 8781695091172493295628) (lf 15772459235) (lf 15772459235)) (lf 141304358887615)) (node (node (lf 1564831) (lf 13423345728) (lf 1564831) (lf 1564831)) (node (lf 96718788228421268288241712) (lf 135801497845808) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789388457) (lf 129753110380576) (lf 132506789388457) (lf 132506789388457)) (lf 3375401))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 1135039058768003112) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 7231844327605877866504) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011731837160) (lf 140753327095916) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1728659) (lf 109964250300446) (lf 1728659) (lf 1728659)) (node (lf 1564851) (lf 136355549806712) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 720652911562194956) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1062977062656868432) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143888236557) (lf 1135043458626453624) (lf 18143888236557) (lf 18143888236557)) (node (lf 95509714830349899919622172) (lf 1071955127940530202) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307766132963) (lf 107762474844186) (lf 130307766132963) (lf 130307766132963)) (lf 141304224686273)) (node (node (lf 123708011454617) (lf 138553766936676) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 135802840023108) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255283307) (lf 8707745996286051516448) (lf 8255283307) (lf 8255283307)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 12819243183) (lf 1035937877001551916) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 140746616209416) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 8781532987974186729532) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519273106) (lf 131954483036212) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8120705081) (lf 1112496869227397128) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 6936768482219049484300) (lf 139103322218653) (lf 139103322218653)) (lf 70926889492573)) (node (node (lf 12684861595) (lf 15033663516) (lf 12684861595) (lf 12684861595)) (node (lf 7084401006900703232156) (lf 16577331248) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 108203214782563847118798886) (lf 846761397710192666) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 11342766215) (lf 7895963154052764991516) (lf 11342766215) (lf 11342766215)) (node (lf 1459221260487139394) (lf 1062958375723958342) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 8781641058972081029152) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030849705) (lf 7084387492795500675124) (lf 132503030849705) (lf 132503030849705)) (node (lf 16443416773) (lf 8117459179931387346952) (lf 16443416773) (lf 16443416773)) (node (lf 7852564533) (lf 8117459212916736180292) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642887) (lf 1144021520621748288) (lf 14429642887) (lf 14429642887)) (node (lf 8254906427) (lf 9395658764) (lf 8254906427) (lf 8254906427)) (node (lf 14698602655) (lf 891789697402585100) (lf 14698602655) (lf 14698602655)) (lf 141304224522429)) (node (node (lf 1302559) (lf 15033794604) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 15570108467) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 990876586591518746) (lf 1908841) (lf 1908841)) (lf 3195163)) (node (node (lf 97318121824393) (lf 8486367050803601473564) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736546106338197510) (lf 140754065293392) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9298226494919463764140) (lf 12617121852) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244363)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 1342130966965370914) (lf 7084387486198430908456) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876611) (lf 5903651732698609958920) (lf 876611) (lf 876611)) (node (lf 1144046262788341934) (lf 15570108496) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 112161730035853) (lf 17047249022) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387141674337476658) (lf 1117019164847833190) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 6107586587) (lf 7231817308207136849932) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 1153030364848586822) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845128286226) (lf 136354475827320) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860061) (lf 12013748250) (lf 68723570860061) (lf 68723570860061)) (node (lf 15772442787) (lf 87971265249306) (lf 15772442787) (lf 15772442787)) (lf 9445881521099734106302)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744829) (lf 891816092325429308) (lf 141300197744829) (lf 141300197744829)) (node (lf 136905372803273) (lf 792721500716531744) (lf 136905372803273) (lf 136905372803273)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 103365905588364) (lf 7084360466799689891884) (lf 103365905588364) (lf 103365905588364)) (node (lf 1062970472097415308) (lf 8707583853505326350344) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011597586608) (lf 8781532981377116962864) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14295441555) (lf 123158389915688) (lf 14295441555) (lf 14295441555)) (node (lf 1564823) (lf 1135039062928752742) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 8781370831999322030092) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523833403) (lf 1153051255569743952) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069837) (lf 98966247473176) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 10738393120) (lf 139101174472891) (lf 139101174472891)) (node (lf 130307766132933) (lf 127553684439066) (lf 130307766132933) (lf 130307766132933)) (lf 141303956119745)) (node (node (lf 1008911880453079192) (lf 139654620758136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 1112516664463523908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 909419) (lf 8117459193125526880288) (lf 909419) (lf 909419)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 1008922876306948140) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6241820755) (lf 7305757404690416893960) (lf 6241820755) (lf 6241820755)) (node (lf 1859763) (lf 8707755018878469062716) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 109964250529850) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 990890333439754248) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 8707655913298387664908) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 15033679902) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 16577429564) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608643271) (lf 8781496940485470027802) (lf 128108608643271) (lf 128108608643271)) (lf 3227913)) (node (node (lf 11745419399) (lf 7084324429206577840156) (lf 11745419399) (lf 11745419399)) (node (lf 117111747322053) (lf 1153057307581481030) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307900350637) (lf 9445804910420125663264) (lf 130307900350637) (lf 130307900350637)) (lf 3195205))) (node (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (node (lf 132504104607913) (lf 9298023806540972556346) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839052823) (lf 1062924286098538504) (lf 5839052823) (lf 5839052823)) (node (lf 16712114405) (lf 9445624786226239815748) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214797335) (lf 15034024131) (lf 2214797335) (lf 2214797335)) (node (lf 855787295844221082) (lf 806241099718197260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123159933796510) (lf 8781541968785162420236) (lf 123159933796510) (lf 123159933796510)) (lf 139104127525053)) (node (node (lf 1288063580436160534) (lf 138550008840236) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 12819325087) (lf 15838576691) (lf 12819325087) (lf 12819325087)) (node (lf 66527500738601) (lf 1153006175592775706) (lf 66527500738601) (lf 66527500738601)) (lf 3375389)) (node (node (lf 128105521225897) (lf 1080980469271134236) (lf 128105521225897) (lf 128105521225897)) (node (lf 1035937878814244998) (lf 1153049059969204328) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503584176538450182222) (lf 130854501072956) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3178833)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7315267629) (lf 1026930677478359080) (lf 7315267629) (lf 7315267629)) (node (lf 1794253) (lf 7305604282303086018568) (lf 1794253) (lf 1794253)) (node (lf 132507192107185) (lf 127558113624156) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1294470) (lf 1116999920173121560) (lf 1294470) (lf 1294470)) (node (lf 16443187381) (lf 1117015867118256212) (lf 16443187381) (lf 16443187381)) (node (lf 14832853203) (lf 8559982881516640485388) (lf 14832853203) (lf 14832853203)) (node (lf 113643749955258445950943288) (lf 9445723866517553774662) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10404369013426501148690) (lf 131956697751652) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221912093) (lf 882803943590625306) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520133) (lf 7305631313796454940698) (lf 59930162520133) (lf 59930162520133)) (lf 70927023808577)) (node (node (lf 1297071879269629980) (lf 15302459492) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 106115557171377) (lf 135802303152188) (lf 106115557171377) (lf 106115557171377)) (node (lf 9150666052579048063176) (lf 8117414157129253093408) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 129754989961356) (lf 9297996777246626889772) (lf 129754989961356) (lf 129754989961356)) (node (lf 22549241934) (lf 103363220307976) (lf 22549241934) (lf 22549241934)) (node (lf 2056437) (lf 1044931877553176624) (lf 2056437) (lf 2056437))) (node (node (lf 12147990681) (lf 878307491996762156) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361316282518) (lf 806221308240166920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492372788973043740) (lf 107761535320076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 9445795942803289505896) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384602653) (lf 15033630744) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 882803943993278496) (lf 139100906021037) (lf 139100906021037)) (node (lf 1062977070778040516) (lf 7231916395095520575514) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 9482770506747171569856)) (node (node (lf 15235080355) (lf 1008900884731887640) (lf 15235080355) (lf 15235080355)) (node (lf 565315) (lf 1153029268759904324) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 9445624766435030515744) (lf 16040943843) (lf 16040943843)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 11215908654132681343016) (lf 1080981569856520236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7852499029) (lf 8781496930589865377800) (lf 7852499029) (lf 7852499029)) (node (lf 8389599349) (lf 1044938474622943292) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838725143) (lf 954870336271843392) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 1112518859460280328) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976408625308) (lf 846753701128798220) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224768237)) (node (node (lf 103914654638221) (lf 125355600674856) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592287) (lf 16577511494) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 8707745992987516633114) (lf 128108608413863) (lf 128108608413863)) (lf 3178765)) (node (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 7822338331541218279556) (lf 135805256138832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507057823917) (lf 11811815472) (lf 132507057823917) (lf 132507057823917)) (lf 3342661))) (node (node (node (lf 900812293645844612) (lf 13087752250) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1080969475564880040) (lf 1080980471687053376) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120885333) (lf 8707854069482969071624) (lf 8120885333) (lf 8120885333)) (node (lf 16980549845) (lf 1071964470836330564) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825410057) (lf 136352865214584) (lf 3825410057) (lf 3825410057)) (node (lf 1126003273486450842) (lf 1112497969007476748) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17248821469) (lf 1062926485121794060) (lf 17248821469) (lf 17248821469)) (lf 9445872513899808129212)) (node (node (lf 12819112095) (lf 16107601972) (lf 12819112095) (lf 12819112095)) (node (lf 1581121) (lf 16577839214) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 8707908122574102265882) (lf 136904835916005) (lf 136904835916005)) (lf 3440927)) (node (node (lf 1044936280432255142) (lf 1080990364875931676) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128106595147913) (lf 5682227753418909384712) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090855) (lf 120959433146436) (lf 132507192090855) (lf 132507192090855)) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 33538393350157) (lf 1080980470076440616) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925339) (lf 8781343808202534502408) (lf 1925339) (lf 1925339)) (node (lf 141303419347177) (lf 129757942218856) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 1135039061720793172) (lf 1515699) (lf 1515699)) (node (lf 2056411) (lf 6493974566855176880140) (lf 2056411) (lf 2056411)) (node (lf 1153058410315284664) (lf 1044956066809086032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983952629915) (lf 1135033563021803622) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570810925) (lf 84670381948954) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134604257418583777378) (lf 8707583863400931000346) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304358904033)) (node (node (lf 106113677910169) (lf 16644833400) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728433) (lf 1071960077420576828) (lf 141300197728433) (lf 141300197728433)) (node (lf 9150666052579047833768) (lf 7305793446681575456800) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3539315) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 9298023798844391161900) (lf 4228259887) (lf 4228259887)) (node (lf 2752593) (lf 120955406614536) (lf 2752593) (lf 2752593)) (node (lf 2056439) (lf 8707854091473201627184) (lf 2056439) (lf 2056439))) (node (node (lf 14295670937) (lf 1135014320159031342) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 16577003528) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 127552744914956) (lf 123709890928845) (lf 123709890928845)) (lf 16846119099)) (node (node (lf 88521223397517) (lf 98966515908636) (lf 88521223397517) (lf 88521223397517)) (node (lf 139101174472885) (lf 990890335050367008) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892455) (lf 8560081968405024210970) (lf 1892455) (lf 1892455)) (lf 3162371)) (node (node (lf 6912548903) (lf 1008923974476415000) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 108859637760070) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 1071944679627030560) (lf 68726792478765) (lf 68726792478765)) (lf 3506491))) (node (node (node (lf 1188963496369373188) (lf 3408255) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381414440) (lf 131956429127724) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916741) (lf 8560172030501967134728) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8560280145480326545468) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 1035935129564659776) (lf 10671546515) (lf 10671546515)) (node (lf 16711622809) (lf 806229005090111500) (lf 16711622809) (lf 16711622809)) (node (lf 17114603735) (lf 882782498147827724) (lf 17114603735) (lf 17114603735)) (lf 141304224719085)) (node (node (lf 14832345229) (lf 102266124582956) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 2023504) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 8117459189826991996954) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293453)) (node (node (lf 57727649128457) (lf 1008908581581832220) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 135805524607056) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167116) (lf 130853695766576) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293511))) (node (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 1135039060378615872) (lf 483379) (lf 483379)) (node (lf 189121772027928) (lf 9445777875628221857800) (lf 189121772027928) (lf 189121772027928)) (node (lf 16443416757) (lf 8781641078763290329156) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780617) (lf 1117009268907638868) (lf 10805780617) (lf 10805780617)) (node (lf 35738222026797) (lf 1044912086343639052) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589652128) (lf 8707854071681992327180) (lf 140752589652128) (lf 140752589652128)) (lf 14093889002893577470014)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (node (lf 35738221944865) (lf 882803945067020336) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789404873) (lf 108862389141536) (lf 132506789404873) (lf 132506789404873)) (lf 3244321)) (node (node (lf 1044936280432255112) (lf 9298275991627431346204) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1044945627757707400) (lf 7231754255613330292744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192058031) (lf 140750642741316) (lf 132507192058031) (lf 132507192058031)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3293533) (lf 548869) (lf 548869)) (node (lf 1342130966160048162) (lf 7822194198753371848744) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 8707493781512778776584) (lf 745551) (lf 745551)) (node (lf 1144046262788374758) (lf 130855172161606) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 94568470126724) (lf 1966275) (lf 94568470126724) (lf 94568470126724)) (node (lf 1466531) (lf 1035953272043389028) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 84671790792716) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 1044943972181082182) (lf 974935) (lf 974935))) (node (node (lf 32437673631771) (lf 125359359549540) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860085) (lf 1153019920293822476) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789603) (lf 9445777877827245113356) (lf 15369789603) (lf 15369789603)) (lf 17249067199)) (node (node (lf 1318945) (lf 15033958464) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 990890336124108848) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835899593) (lf 130852622024736) (lf 136904835899593) (lf 136904835899593)) (lf 3408169))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 7084333445201925619756) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 7305631303900850290696) (lf 15906611405) (lf 15906611405)) (node (lf 1085498367919587504) (lf 8117414165925346115632) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 1116999920575774750) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 1080990369707769956) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 8117288045344570212364) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 1071984262045827152) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537319477275) (lf 1144050657881211000) (lf 33537319477275) (lf 33537319477275)) (node (lf 95509714830349899516968988) (lf 1112519960179884058) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474425541) (lf 108861986488346) (lf 128108474425541) (lf 128108474425541)) (lf 141304224555201)) (node (node (lf 864779649745649816) (lf 16644964472) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 990899676335603763) (lf 141300197630113) (lf 141300197630113)) (node (lf 893035) (lf 8781532972581023940640) (lf 893035) (lf 893035)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 16040468655) (lf 131954818514988) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 7231916385199915925512) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 891816085681651772) (lf 2056403) (lf 2056403))) (node (node (lf 954862087250788484) (lf 1116999922052169780) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 3825541145) (lf 891811141637423112) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 7305703363693911605260) (lf 139103053717661) (lf 139103053717661)) (lf 70926889492541)) (node (node (lf 14832345243) (lf 16107405340) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697964) (lf 12616958003) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 108203214755541699262988326) (lf 8117414153830718210074) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707)) (node (node (lf 15503532199) (lf 1080956280014962716) (lf 15503532199) (lf 15503532199)) (node (lf 1459212463387459588) (lf 1112518863621029958) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1639378441399468076) (lf 8707908125872637149216) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375425))) (node (node (node (lf 110511187370119) (lf 10469531676) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607919) (lf 9297996781644673400884) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364932) (lf 8707754990291166740488) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 8560181070686570725444) (lf 7852433461) (lf 7852433461))) (node (node (lf 7895918115861830975622) (lf 116561655914580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8254873627) (lf 12013633548) (lf 8254873627) (lf 8254873627)) (node (lf 17114554527) (lf 8117459182130410602508) (lf 17114554527) (lf 17114554527)) (lf 139104664527069)) (node (node (lf 18144022454295) (lf 125355869110316) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953575583) (lf 15570722920) (lf 12953575583) (lf 12953575583)) (node (lf 66527500755045) (lf 1044919782925271066) (lf 66527500755045) (lf 66527500755045)) (lf 3277083)) (node (node (lf 128104984289447) (lf 1080969474154692636) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 1112516666074136668) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007367613317292) (lf 120958896275516) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 900825489865179176) (lf 1417261) (lf 1417261)) (node (lf 876635) (lf 84671522357256) (lf 876635) (lf 876635)) (node (lf 1144045712696983726) (lf 15838576720) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 878307490654584856) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11363716799950966136882) (lf 136355549610104) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8255135771) (lf 7305604284502109274124) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 8560280150977884684358) (lf 2023639) (lf 2023639))) (node (node (lf 10404368998033204142098) (lf 138553499082876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738221977645) (lf 16577151002) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 6493974574551758274586) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 2105473)) (node (node (lf 35736342732825) (lf 138551351017536) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 891816088298897468) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803241) (lf 8117360113933724549152) (lf 136905372803241) (lf 136905372803241)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 129754989985965) (lf 9297969755648862617644) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465223) (lf 8781370829800298774536) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 891809488611885104) (lf 958563) (lf 958563))) (node (node (lf 14295474323) (lf 131954482937896) (lf 14295474323) (lf 14295474323)) (node (lf 2023615) (lf 1135043461646352504) (lf 2023615) (lf 2023615)) (node (lf 1567320846287716436) (lf 9445453618654073847820) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 17114833147) (lf 1153052355081388112) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 102264782405656) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399665325) (lf 16577200160) (lf 103916399665325) (lf 103916399665325)) (node (lf 134705812644037) (lf 129752707727386) (lf 134705812644037) (lf 134705812644037)) (lf 141303419248833)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 1062957276212330564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040960235) (lf 8560181050895361425440) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 5704933445) (lf 846751502105542664) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 8781541995173441486908) (lf 1728691) (lf 1728691))) (node (node (lf 2080579607) (lf 1116999922454822970) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1044933528968298504) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344028) (lf 8781442889593360089100) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 114852675792889672658419772)) (node (node (lf 10805813389) (lf 94569274638376) (lf 10805813389) (lf 10805813389)) (node (lf 1564735) (lf 13154803780) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 7305793443383040573466) (lf 128108608643239) (lf 128108608643239)) (lf 3260681)) (node (node (lf 15503581351) (lf 1080958479038251036) (lf 15503581351) (lf 15503581351)) (node (lf 125908377215173) (lf 120958292295760) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104127639725) (lf 103365904662576) (lf 139104127639725) (lf 139104127639725)) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 13087637548) (lf 110512261243017) (lf 110512261243017)) (node (lf 8855301943827497320616) (lf 1135017069743407162) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14430134471) (lf 1071931485487497224) (lf 14430134471) (lf 14430134471)) (node (lf 16712114389) (lf 990899676335702084) (lf 16712114389) (lf 16712114389))) (node (node (lf 1677910025) (lf 125357748936804) (lf 1677910025) (lf 1677910025)) (node (lf 1126004373065261234) (lf 846775145632071692) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139653010899102) (lf 9445624755439914237964) (lf 139653010899102) (lf 139653010899102)) (lf 9445872513900345131228)) (node (node (lf 10805829787) (lf 139649520484396) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 15839158380) (lf 17114325179) (lf 17114325179)) (node (lf 1621353597059760168) (lf 8560280126788628873242) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3490077)) (node (node (lf 128104984289417) (lf 9298113862040845713436) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035945575395639430) (lf 1153057309863182440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13503516619794991923246) (lf 140750105870396) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 4094009357) (lf 1035937876733116456) (lf 4094009357) (lf 4094009357)) (node (lf 1925325) (lf 693629114774667272) (lf 1925325) (lf 1925325)) (node (lf 141303419363561) (lf 129757136912476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1425542) (lf 1135014318682636312) (lf 1425542) (lf 1425542)) (node (lf 16443220149) (lf 1135030265627770964) (lf 16443220149) (lf 16443220149)) (node (lf 16846135515) (lf 8707556834106585333772) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 8707908146763358076998) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 1135032463510175844) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311917) (lf 891811142845382682) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328745951333) (lf 720660608143589402) (lf 64328745951333) (lf 64328745951333)) (lf 70926889590849)) (node (node (lf 1297071879269629976) (lf 1966280) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 106115557171361) (lf 990895284127760444) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052579048063144) (lf 8560136014899087638560) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440943))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 1062952877965025420) (lf 1008911881190506540) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 22549241934) (lf 107761266884616) (lf 22549241934) (lf 22549241934)) (node (lf 2007267) (lf 1062946276331094064) (lf 2007267) (lf 2007267))) (node (node (lf 14295474329) (lf 878307492130979886) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 1112466082901360648) (lf 1515577) (lf 1515577)) (node (lf 1567320846287667228) (lf 108861046964236) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17114816747) (lf 9445804950002544263272) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569869) (lf 138548666662936) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1112496870838009888) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099005867797004484) (lf 7305703371390492999706) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 9482770506746634698944)) (node (node (lf 124256760676515) (lf 9150359763266782461976) (lf 124256760676515) (lf 124256760676515)) (node (lf 581699) (lf 1153057307447263300) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 990879885126402080) (lf 16846282987) (lf 16846282987)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 1369121227842879528) (lf 9150548925446248644652) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7852433477) (lf 7305793433487435923464) (lf 7852433477) (lf 7852433477)) (node (lf 8121131109) (lf 1062952873400860732) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671562903) (lf 963877535526600768) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 1071955126732570632) (lf 16711688377) (lf 16711688377)) (node (lf 15101288663) (lf 8117414146134136815628) (lf 15101288663) (lf 15101288663)) (lf 139105067180253)) (node (node (lf 121506840682637) (lf 16107503656) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523358271) (lf 655411) (lf 8523358271) (lf 8523358271)) (node (lf 131407143526599) (lf 8781532969282489057306) (lf 131407143526599) (lf 131407143526599)) (lf 3195149)) (node (node (lf 26940786663433) (lf 7084360458003596869660) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 129749620490291) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104396091565) (lf 120958090969136) (lf 139104396091565) (lf 139104396091565)) (lf 3162439))) (node (node (node (lf 7379454317793297612932) (lf 13087801408) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1080969475564863656) (lf 1080981571198697536) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167513) (lf 8781641045777941495816) (lf 5839167513) (lf 5839167513)) (node (lf 16980549813) (lf 1153029265336959044) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 138551888470140) (lf 10805780631) (lf 10805780631)) (node (lf 1126004372998078618) (lf 98415686582284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101304993) (lf 1071933684510752780) (lf 15101304993) (lf 15101304993)) (lf 9335178535360133824700)) (node (node (lf 1319071) (lf 136351522422836) (lf 1319071) (lf 1319071)) (node (lf 35738356260913) (lf 17181335680) (lf 35738356260913) (lf 35738356260913)) (node (lf 128108608659657) (lf 96767761055776) (lf 128108608659657) (lf 128108608659657)) (lf 3490079)) (node (node (lf 1044931881915957384) (lf 1117024659453181980) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595131529) (lf 5903588682303826657288) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735787) (lf 127556503011396) (lf 140203907735787) (lf 140203907735787)) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 1080989266169593896) (lf 59927477755949) (lf 59927477755949)) (node (lf 128657491853506) (lf 9445426594857286320136) (lf 128657491853506) (lf 128657491853506)) (node (lf 132507057856689) (lf 130857453863016) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10109185075051814371347) (lf 1116999920441557020) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564857) (lf 1144046260975550548) (lf 1564857) (lf 1564857)) (node (lf 1794203) (lf 6936696424625011425292) (lf 1794203) (lf 1794203)) (node (lf 1121531563521933496) (lf 1062970465587003472) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 981886983818403986) (lf 136355549569144) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723570810909) (lf 135800021450778) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134568226422340206660) (lf 8781370839695903424538) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304358904001)) (node (node (lf 123708011454623) (lf 16913268860) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728417) (lf 891820490371940420) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052578913616040) (lf 882793493264105504) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309873))) (node (node (node (lf 1613957) (lf 3195253) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 9371810775139363586092) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 127552476479496) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7305793462074738245692) (lf 2023651) (lf 2023651))) (node (node (lf 14295670941) (lf 878307492533633076) (lf 14295670941) (lf 14295670941)) (node (lf 8120639541) (lf 806241099449761800) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 129751768203276) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 103914654638235) (lf 102265050841116) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 1112510064977739808) (lf 139101174472861) (lf 139101174472861)) (node (lf 61029942616135) (lf 8781442897289941483546) (lf 61029942616135) (lf 61029942616135)) (lf 3195139)) (node (node (lf 6912598055) (lf 1117015863091724312) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 135802974240838) (lf 1859779) (lf 1859779)) (node (lf 1639378441399517284) (lf 1153009474127659040) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3522875))) (node (node (node (lf 1188972292462395396) (lf 3441023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 97318524526761) (lf 1117015864433901612) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206597) (lf 8781532959386884407304) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 8781641074365243818044) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429642899) (lf 131954483134528) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1112473779751305228) (lf 1531963) (lf 1531963)) (node (lf 15101255839) (lf 8117450174931155845132) (lf 15101255839) (lf 15101255839)) (lf 141304224719069)) (node (node (lf 14832607389) (lf 105564659515436) (lf 14832607389) (lf 14832607389)) (node (lf 4228243487) (lf 14765416540) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 8560181047596826542106) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326221)) (node (node (lf 57728185999369) (lf 1080966175619760156) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687948871) (lf 130853897093200) (lf 56630687948871) (lf 56630687948871)) (node (lf 9298240007368016167084) (lf 140749300564016) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342663))) (node (node (node (lf 147336437276676) (lf 14362894422) (lf 147336437276676) (lf 147336437276676)) (node (lf 417827) (lf 131955624050772) (lf 417827) (lf 417827)) (node (lf 1549304248285167640) (lf 8781713103371979554824) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 9298276040562678857908) (lf 9445723865418042146884) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416458905) (lf 1135023667417153620) (lf 12416458905) (lf 12416458905)) (node (lf 35738222026781) (lf 1044933529236733964) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 8781641047976964751372) (lf 6913040483) (lf 6913040483)) (lf 14093884496544902529086)) (node (node (lf 1302683) (lf 16107651130) (lf 1302683) (lf 1302683)) (node (lf 70922862567473) (lf 1112496871911751728) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835915977) (lf 10738073632) (lf 136904835915977) (lf 136904835915977)) (lf 3277089)) (node (node (lf 3959808045) (lf 7822194193255813709854) (lf 3959808045) (lf 3959808045)) (node (lf 1044945627757707400) (lf 7305541231908302716936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735727) (lf 13288210502) (lf 140203907735727) (lf 140203907735727)) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p31344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108479346b58d6a0bba81dc3bf0ca140e60798198a05b04f48168088a06f40cc81885c2a06b101c411882b109a202c3b1875d021e000c042503388123fa2818cef5104540be08082b4a05b105408d502b81fa01ca814c23906ea0962813c4091d3233b47cc8e92a04b03fc15a864f08e5408e117808c9fb33f646ff50219ab63f74742501f889612d2801c17f1fb9345680f817f200634540958ca2a03f048c80f8ca31fa2400a80fc123026204dc0958dad1fba345280ec82f0f81406e10f821d19d540661708324a02f1f143af50158256020a809c16503293d8e20381251ec5404638184930852057427a84cd201f3ff4275500d81e60642805c82f0efd40263cd8258a00f08e47f58259200b1e344268798a00704c40938c8e9f4b101c7d288229d2f213c40042f39ac2096412e823903ba3a5c30b860b0b6e0bcc800c2e112fd3ffe3b1868f0926060c0b284070eea0b840888123099a3ff622d84729ff704bc259485f80a611ca40cc819108e217a7fcc4f109363fde34784729feb0b844c14ff39fd6026c30580410c2e017c0ee8e969fe33f1400b80949fdf20a47f6ceeb09653f667f08fd89fd7102411c8fe985c208227f3c49309dd3f8e24987031fc53f9621884091b6a36cc7d487031b5a124c7f1c4f509dd3f8610882151c993f7e09a84b29fbb028c37c4fdb809602527ecc4091c0a170c7ebc8251fab213c7dc4fb7805e3eda7e9c13101053f460518fcf893e046a7e6c0831f971d7c7e4c7c50fee10f27e3ce510e06393a7e2c42902ae02227e1c5f70c513f0601780809f7f10f47dec25d1f773e2c3fa4fb98fde10f27dbc4091f353ed6347868b09e53ece20a868f0d1613aa7d8c2a70c9a157a7d7c6190c11208641083c89f5b01fc3aa8757109a213c3b1874b021e002402f4fab805e017a7d4cdb11f32328a3bac17702fe34523b3c82f0ecd034e088811301a61dd40b64fa78eaa3e964268fa38ec63e8617081109f3f1c0c2774f9d80a20fcc1f64f63904620ac426880b0ec61d747b14f9b9f2602027ccc6cd044604dc059c5c30166020a403cf81100d0e961c983a505693e5e2098f9585120a1c0154f938166170a77dc02f03ba3bea7c8c55107e20fb27c7c6c10b853e36170895c9f17202c3cf4f8982ee13b27c3c7f7101210dc20384b09f0b00fc210846107a93c5e0b98f169f0706f475c4f81901620aa7bfc425011d17de2fb841e85db0a141764f7d993a04b46c74f7b89ee13427bcc44b078d1fae3f584109eef1f343f74f7580663dce0408f71886e3dbe3af87c50fed1ede16880c085db0db4176469d8d121a723b6c7b710b61db409c45938d12164a7b6c8410e991a8634482d70b1a1a827b5c84f10493b6e3448eda9ecb163c7b2471f86d21c7c1d84f69826634ea174c27d020e0ba27b3c27d05d1216642d88589ecb1a2416d869a9ec701fc001810e8f9b213c3e64f619e220f227afcec70ea93d661da8f0380663d6403f45938b263c0a7aec44508e53d6e1da80811eb30f1c7abc75f0f8a1f523d3c8470f4d3d5642d87b6981b04b46064f098a4a1942765c3730c11174633985d08f57078414d8ecb0f091dd614d8f090ee91d163a287aa851f09ec147478990661e227a9c2850d720bda7a8c6730de51abe35786f08ba317443784f4f9af2085c64d4f4d9e7e21127a5c1931e931d5c7a3c84f0ef53d1633b86f29e8735bc67d81251b81206e419881a906b1a2433882d10d351d1e3a388350c613d0628185609e7f21543d247ad8e8e1eb414d481590b6205279ec64905693cee142868b0d72194214cc28305313ce66ed821b19613cde40a885b0f093cd610d85a70b853cce357870c8df3126408d46f58df218d437a4f31850a1ad417a4f018d1219b47804f2f8ce61bdc796c6450a653cae14282ec9e531a2479449bd8cea1bda3e3c29b1d961f1a29dc689137914d634681cb0a16157a1d9c5350c6e14ea1d7c3b3053e0eba794c2db0cde1a7a793c15308c21332792c0a302353c8e0ab8f21807a022278fc14f1e353c7605b8f1b8076022278cc1031e2f05e415a4f1585aa0674081439187460e4415a48218fa615bc3a1c74310413c4e7778ef11e23209c787c8410f9d3c36214803b02ba0222785c2d70d413b063e6884f0ff11e5e01e8ec08483090414d87971e13211c3d843ed87760fb2783c6891e053c1601e842501153c0e16d86a083fb18d4323846683ef07dc15081fc9e030b6c34f49bb937626fa77fc2dd0d4126f616e869e937726f423a89ba9dfb19b434c4efb8102095c77cc757109e1e6a77bc095012e01d403980e306e20b647624ef5909a1e32779c3b50eaa1f2c1e3844b010a048c2694ef1876a146401883c88e8302043ac87410f9e0f22777c5190b813bb63ad8eeb905e2012774c7430f253b9e2d7841e9dcb03f40604ee3893619423c7c84f0f1d3b8624f841e9dbf011c02f4edd8b5a08fc1034edb8cd61a7200dc02100363b660f780749daf01d40398ed585b207d2769c2d507613b4642a88368faf21343eb4ecf8b4e1702766c29b0f463b2e42d87ac9d931e344268754948b14fc5224ec7909a1d8a059c82b10161d72054c0a9016600aa762c68d038e0ad2761c36f0d720bc2760c42507ad181634586051d7f073c2b14aab955615a45114ebd838e157a75dc1ed03ce0ad275cc4ff0a89) (ReplayFast.packedGroup 6 0x102420384051c92367c6a88e7106fa04c47e98f630eba1d7c3aa85c110161f14426879f0fbe1d8c12e810f0ad200241f34e49843e1024203803301021d743aa880b109a20ac3b18eef1b72359c0988fa08e6f1c0c39b4e47843e101c6de837d02623f4c3ae8755101621343cf876304b208e404c816502fe3e846b5474f905e1d3a6a1c0330a321d0242fc1dd103303cc030454981e6064a069c0d31c9a3f647238fe10a9239243628e511032217c27c8d931a863f5471f8425007a3d727eac4071f8f114c21e8b91896228fe74b87ee90bf20640698e47086239347ec85491c921b147e38e511c9e3f845c886c1147e05dc6d7809509e2126c42f4a3f9c9210c4727824f1b261cdc30b8e4b147e38fc212803d1a863d767ea83b90812101c41288010b8212c4288844b07b5350e09181291a862e3e0bf8fd0947f10247eb8eee944f209442787ee8e6f1cdc39882d70752061412584ef083a182a40cc0d31c9a3f642a48e490d8a39447238fe119a6289c27c8818944f034c7238cd3086239347ec85491c921b147e38e511c9e3f843608a2702ee36bc7ed841d189a00bc040875d0eae202c427879f0e9628e430b8e4b03ba3bec02f82390082026a51cc7372052182a513ccd31c9220666c9879d82663f322a4c0d31c8e10c47278fe11c9a3f64360824f0812124c2a48429178e364c3ce84f51ca20ebc1c1898b10320ee401e841f0bee17e47d98c4d087a03cc3f787f10fee213c42087c5104a1fec3c185c1032e14440b283db09e6112c234847c9033391c21e87f510161e7c12c82391f660fec4c2479d9b2610a412786ff1ca20ebc1c189868dff3f8c0c18f5c8a93034c72384930862393c7f08b8f1c9a3f641278cd30f3a13d427b8e511b260ebc3618383209e18b42b28a371c7e0ee4210841f0bee17e42fa8233144e28e451f823b047a152440c86fe946f00cc6d8479d81a6391c66984311c9e3f847268fd90d82093c3ce8a3702ee3f6c626900f805e36c67e580809a2b10846d84a379ca2093c6c983af070608cc51b479d892610246d787031fc6364c0b2818502fe060c6a18f5d1ec6108471f8eef1c96185c68a474d83ba018e1be80f304ba1e74420874d00c3018c0008060a01b114c2585007826e3ffe2298f589fe70ab41d44fe58e9a21043ce4f619dde14647b04db1877236c42654fa988be116457a4e8d87723a3278ac0d71e293a4e3ad900b03313a3601f83da9b63117c22c8fa29a2b1cdc39882d70751328e0e1824c97873ed42768095088a217a179c7cd0ef50bbe14282ee81a73f6436080d305e63a2465186c717852f1e2148ffe97873a3427a87758852124c3ba42f39fb210c47f982f31a2a1b040bb8099012a01540298bc30d9a2f1c5e28e991b623a6a5e1c17717822f0c7498e951b630e9412584f90e061cd40d682dd05690bce7ec8ff31a2a10c47f08fa902ca06140bf8fe51b623a4474c8e9b1ac20df409a8703200e0dec7d9878118ce202c3cf82f29fcb1b346d68fe51ab93ece02580969f533f647f98fdb1f6636c47488c6706fa04d47d44fb38d9a36b4632837d1f66357424f8fa902463c927d9cfb31b593ffe0ab90229ef7124c7bd4ff39e1a034a7f5c04b006a01d27f2c12706f63f267e487829f670df40938fa981e610f40cc87f71f4b1f143c14fa395ea107a7aec49309ea1c0c26584eb1d1f1a3c7ae4af58b6e16d4328477582ba1342069cfd90812406c0698af5194610c43ba90271a2a410c0bb87031b5e3f6c20e849f208200bc040875d0eae202c42787930e963a3c7cc8ff31ac13a3e6ae8feb0136182c020861720923a3a6d7c1771f3d345636386c91d21328e74486cd1d091dd67ec80d315ea406c3ba837d177b04c46514bb982ca0dea57acceb0d9a339a3bac4091f5236b21bdc37d0329034e7ec877501a60dea3c8d03305c21e443b3811086f71b0424984f702a613421bbc44b02a6133a069c77520363f6457a8e8919ca1b1c74684211cc600cc5dd84f71f6605dc7ed80950132318c02a8053047202041d2875d0eaa06ac405884d02461e7c3b18bbd1772061c252840704b2095c1bd830106ee075c0698d5b0282408257ace0508623f6436381771c0e3f8c7044775a0361dd46728dab1fa604c41be875d0eae202c427879f0ef6096411c8dab012e02640258165201a318a3bad01b049e10c468a87751b6233ac74c837d1fa61d5c427877b20263e923bacdaf1fb21b1c68a843120363f64360877515ea0df4651cfd30eba1d5c405884f0f3e1dec12c82392026026257ac49315ea33bc67684f51fc61c0c2658183201d1dd621884931fca328c6da8db30eea405427a87030eaa13ac4268ffe9b5f37fc68a901b049e101c2188daf1b6233ac74c837d01063e943aa816502fe21347d18d609b5f3f643638421082e406c82b89471b5e093c1be8941075e1cbc4a250578986406c127823312c93e967f183af0466257a6d7c4311fca328c6d9877502ca020c7d2875d1b5e202c3c98feaa0ab08e4829c165013536be2048d9d1b6a3bbc3818daf0c2e182a828c5ff209f08cc51d504d84b208e4809809aa09708542e146af89263f8c35784eea093077402f5047804e107a822c0e901853e7e27c8f9ea08710246778e9b1f323a52820c40917fe319c7cc8c64a07f1c0c30544bb8976107a81ec4f71e4f)) (q (ReplayFast.packedGroup 6 0x18c04a8017003e40b404c82391fe2102412c879b109e20941ef878d0b850f7e10883df05c235a23c6c6c70d9a1d8c75145f98166018c04a8017003e40b404c824b01a610bc108805300aa0dfc2fc84728ec7025402984f90e063fe46d745f99e5608e412784090bf21d8c2e14473812a014c5ee8ead09f21c0c6d784f1093611ca3b1c37f06ea208c412884d109e1e343cd825703ba40cc58d8b1f1ada359c15a84f90e06185c34b87388bf30c04117895c8517025400b801f205a026411c8ff108123aac7508d6b043e1b3481b40b380c605dc0698837085e3f6c05981230bf20a2c600812b1fba305a2fcc1230bf233c40978fd1192117e6091812b026e17e2145c7931fc61d8c1454793824633d40958fdd1ad11d8e10886c7131d1bfe3e287a08517048c67c812b051502ce7ed80d3085e20dc10884090dfe300463680b31f3231aa059cfdb08123f8c63886c701651bfe069842f1c1e034c0318861085e20dc108898f085e084420484070d8e1b346788ea3010636bc3ae8755093e202c4268d650dfe1e4c3b14861885e20dc7f18e0f085e0844430898f9f6e32e2430c42f0d8e384a41bc42f086638423efc4450ca11f0607981968f4b001402e4783845e3c123bbc10100e115c628885708e6f3fbc2e143e78c2e3952193c1dd1dbd018e069842f00c6379208ac8370c61018e069842f064e0454031817f1ad205946dd837d1d3e04d4170842f1b76101c39b4063885e08446dd837d1d3e04d41278fdb18da1ddc24f8063075e1bd475686c9131d018e023837d085e10cc75584050e0613cc23480f30332018c3c0878303ba202c3e28ea50f3e1f7c30b825907ce08e429e860c8ec71d8c3a64777885e35a41708dbb06fa0f7c04c474d9c92044a1efc409047209643cd878f04110c9e08a80d3064e0f7a261c03b0286028c0644327898610bc0bf8327024e04d46b24327898605fc0b2837d043e10bc20484070e9a170c4128829109e20bc3bd879b0f82201419286ff064e12d23bac2e1182d0c9e1be83270cce0c94217825904ba064411c8fb30eea406460b477585760d640dd827b01d60a443d288550f5e0a6c1708b1c8e9b0df420386cd1aca1bfc39bc1110ec621343bc8194898710bc2618123024e04d42fccfd11ac9130e1be821f081217e424f8737085e10cc7ed85f9093e1d341be821f0812101436386cd09863a8c6358703008e13cc079806308d206640ea81dd0ef61e0c74e884f0f8a185c41287df131617041f3872d0a2214f42cb474d86fa087c2048ea10d9a1cde2e188251052213c417879b0f820964192823905be026c00f812089873f6c21786cd18d61b1c75186c1098517e61be821f085e102420385f90b8620a441787c1100a0c9425986ff85c235922fcc42f0d9a382a261c21f085e093c39b86170e9a3a721efc21f022a034c2178409080e36dc36685c3104620a4426882f0ec620141ef816502fe345c0978fa087bf034c21781151b6e101c2598123025e3f4468b4323901a1dda08ac0d3022a10bc707411581a61bfc2618115024610a4127902285173f746b6411581a61bfc2618a7d049e0ebc08a837d092610a4219842f0eea0a2c26f815d113a279c4f1841f07be17d44f2428b86fa124c12783af08523ed40ae889d13ce107c7e185f90b6e13cc04d805308e618e422286f109a504562178409080e36ec6df821f0d8e0dfc2e18823104a20a4426884f105e1d8c3c6879b10c21f0438c86fb177a0c94191828b02ca05fc68b81151c93003c105428b8516048c59d849309e600ec12c82390136007c0298ffd01912ef624982df05c2345c0bf8e4c94fb13d437f482b800a082a261c4f5085e39241be84c319ea08745de44c3885e10cc27a8e4906fa124c1278409043e130c0b2817f1ca21b1c2e188251056213c405877b0eba3f4c1bd8a3b824e3242261c3af0132130c0918131024e3f7464844c38eea08cc51d88b5139a17e4261841e8eeb3abc31486c713ce131453e46ff81a61bfc3ba4e4d829604723bacf0d085e124c724837d1c9a33d410e8fd30eba202c3cf8259047202640b2817f0eea35a2726c37d085e102410f8e4d02ca05fc72886c70b8620a4415882f10161f043ae8fd3192239c609390189ca333e43ba8d6c9c9b087c1be824f086610bc204809909de08e472686c70b86209442790089c9b0ebc8288eae9c9310246dd8dbf194a087c36385c31056202c3ae8083024604ac8018d169c8f0ee41fb8f848dff034c219842f0dfe2f747558dbb1fc605940bf81831ad21dd48088cf48eeb049c203821d1f4e3f4a37fc0d30dfe10cc21784931c221c0c7f184eb03061a3c80846ff81a6087c20486ff0b8620ac405875d0eea208c4268763085e101c7f1816502fe391c7e98c91024e3e82723cca51a2e04ac81a4775886610bc6de8fd319ed1bfe37f86c10ee91f3e28885c08dff034c3e786c1043e10cc217849309a2132c37f8cf70896048c20384051b7a0df47e9875d0ebe1d5440587c5109a1e7c3ea876304b208e404c816502fe35ac087846100060f1c73a47cf8d82108410f8433085e093c2048407080a391c6528cf719ba3f8c39b816502fe185c6488cf3024e14647778823104e213442087630f9e043c00183c89c8f108420a8433085e093c72387031fc61cdc275816502fe185c234821f085e) (ReplayFast.packedGroup 6 0x5bc7d0505d86d61ad27ebc03f1fad416682c87a0a0b7084c7e05059906e3f0282bc4270dc21772828c2291e09413e7c58256a0931b042ee50438eaa0212784c52b1e11410628e903790221f8a81ac23904ad40ce04a8053056940a636084b4a04f16bc30a85e0a04b1d9c20850238b5e18442f05021a02e01fa80dc0fd00e1406621185310bca19d41ed50158cea1bca809c03b0191404638184eaa007109478f4ffd8d8217127fcc6c50b8d06a61ba81a89fdf15441f44fe18cf214ca7ecc5111faf112c1ed4fd38d8a170a7e8c0c30cf60b3c14c4fc3800a0f1a7d8cfb1040d3ede02780709f631e543f54f21884a3c827d6c14f010d3e9e08a88169f4304ec79243cb8c8e3fda1c3c03308a60f2a161c2c3070d3e2612282ee9f0b015c11c809a9f0700cc7bcc453078d3d8e24581109ebb11743284f478b863d0620784b290c704ec4314f37893e3e7a1c3c7c7070d3c66763848b1e32043a799c67d05313c8e763848b02263c6600887ae9e2314fc1f247dd8bde20c43ee4f0b85be082a780c02f00fd3bfe210803f08c20f6a77ec247012d3bde01983c69da30fc46354eb984423f0207bc0f701fe0ad26a2c247013128a611f8a289a87015c04d48638146030a42dc55303a5215627788538d720dbc177484f8aa20fb2426c0571f21211e0f281eb0569210602b8094907f11a41f1483d805e3512410c3b5104120ee06b8f189073012c77b483381b6409240fc42f18e1204e2178438901b0ed46a147c98d0a3e0a3e2c6851d71151e34285468a8b1a142a243c7876a0f1a1e5c3b507950f161da83c487930ed41e446958d021a5237ec6830df90f861db83e087cb0edc1f2428d84f60a32148c27b05210f8e1db83e28ec704ec3b146b5850a1ad23dfc7c90f7d1e2e3e4878a8ee31f243b84761908e1d823cac7c50f291dae3e2876a8cd3213c33447b3909e1eca00ac84f0029124640684908edf20343b748119066204a08ac8550229202e42a88528ffb215440847b990aa1ee204fc85b013d1dce42d87728ff7202c43147c390161f0a3f4c841103d1f9e42087fa8fb721043ed47af909a1eba39ec84d0e7919a641f86688c6320f431847e5907618c23f1c8390c6112463fe849088231f9c20847e18fca10423d9c7e308211ec63f484108f5f1f84208429b8f660a6a3b0c7b105351cfe3d7829a813f1d8404f40158e7e005239ec73d00293b0e01c83d68d431cac3504ebf8d163cca75ec68d1e813a863448efe9cb71a2477e4e598d123c2a1f7c3bb07dd0fa61dd83e885ef0a1417b42f5850a0bd2386c68b0e1911261de84488d3f1a2434f469b8d121a6a34cc6890d310f561dc83d48ac31a342b04e578d1a3afa2b1c68d0ac51576346855c94fb1a3475e455f8d1a157a1f5c3bb07d5143e1df850e87a70ee41e943db87720f6a1ecc3b907b10f5e1dc83d6836f0a1c0db46438c863ec22c4c5891e011e5e1dc87968df3125c53e40a782de1be40d5801f014e0e3c1d080931cab090c15a4831901620c2729c5270a5e1942728c3b908020f5a6cac3b91b29393624984f71f11392612386088eaf213c3ab8e40809f01340274e41843602026cac4011f09166629e8598809f013c15a4d478b4617c26a2cfab00ba0b1c3d54d198fde345e42787570436020a688cf3703c1335e78885c099ab00d40444c9f88ee0172645c03300f531c6017807a98d70ee47c247538f8a1d4a627c4211e4501ee7b8807e80f301e400b807a978f101c36684b2977b011c1ef4b95853618c476887ae8f23101c3c84b9380aa092404b4b1d82f60ad253ec4950ca128ee00781128e8300cc3a04a39900e1712500c1f10569279e4f381311475279e652812b1a2d1ed677487688eff0a6c3e487b48ecb213c3b2474f80c21d3c3bf49e593ca04bc09a8d1693cb36dc0938d6490033d1c40049e3931e327c645812919ad263e4c781250266351a4c7cd95025a3442430c1dd00c120de3a5882f909e1d5a412c3bd083d20161078eee8f4300bc19343e7808e0f9a202c40500fd1e7e1428ec28f27201441787d08f1b007c04a476382de3f723afc6cd0b851cde0178fac8e0b3be412c45f9809600dc03844738e0a092c30542f1850a0db417844058eae213c3a583de87cf00bc1efc0f300b90dde1bb8131024e04d4649437786ee04dc0978c8486ef329c0958d188517102420386cd0e6d034e002820681670df412c406381a610cc217824f00c602cc72b8e5902ee3f6c145812307be33545e3809501320ddc729801f002e092c72d86f5205a022479586c51a8a10941fd8a01020e29ba1efc123085e05dc7ed8c4f044200bc7db80810d821d7c3e287d507be394c0968fd11a890f7e21784331cb22e545c9840509ee124c68a84cf1ef23902145c0d3085e02cc03184331cb2395c1278409080e0a2c66a8bc71ca608541bb8e5b0d8a1cda1bbc1770ec50a2e21781771fb6313c02384331cb208840178fb701061b043ae87571016213c3cf874b0516394c3628e5b09f21c0c6d7805f083a07741f38a3885171b0421784331cb22e545c9840509ee124c68a8e4106ee3c0a059c06302ee018c05980d3086610bc2048ff11fb6025404c801f002e08e4816828b042211cc1ef8c6d206e305a1efc0d3085e018c0598433051617e41ef44738f1a3a7c364847287bf034c21782110166))) (q (q (ReplayFast.packedGroup 6 0x12d28d3c42b1e35469608091a3852603028d0c5a704153e8620b84151f4238545468429084e13dc6fb8e0d197a387421b80330fde20bc03f8081024608841118dd91bd20e6c0d54fa1882a46846fb8423084a38747068cbd086e1fbc3f6882f1d2e3e84696848b025a01fc04184b3000e16f43d751a1882a46847d08d2ca34346843f784371c19468624583b5105e1ecc8cc8cbd0856169c70e519f808e0f8a8cec453233710dc7bb83c6a33304b48cbc03300fd465651f843a8f8f10ac3e345e7837a15a40f145df8bbe105c2f3411d893e0472359c02b1f2a072415a46b18d621acc20f51938ace1f120bac24b02ea02628c8c23f04113ca61fa8051109d2a361dc8421083d16262c48f2907b11d061da874095131ab47b34a878cbe12b43684a1b80ae025a50bc313051d28565438a1b142e159c50a4a87951215b42b58a8695132a342b48a88a31f3bc47898f0f08121fc421c518d8b5e178a85bc759105e3c3c85b83c8a317124c20f51898c2a18228c3c43108711f861db87e0a30b1c0c3065183808e460658e917f8fb6204a8bec13300f545ee2249080a2f306c40df8206a16f011c3a587d900ba017c1f282c7216d45de3c487a886db0db4792517183c245c428e41738c3205ca053c141014d45d624984eca2e710742f051718ffa1e1a5cccb99186945be0298390a02313d48084b9997320fea8b6c03b02ba023a8a0c4651eb92e665cc91411bc545ae24590fca28337948a08dcea2d3050c7925167a2b60f7a5cccb9907f545967b89162973337942008b991bc5458e0179161826601fa5ccc42f173232ca8afc42f22bb2ef48add13b086d3c2e3c7882f0b4e086c3d98081090a0014785811ea2b304b48abc48b096120ae3c7882f0b4e086c3d980830102042c415515588223bac257515382e23c925ccc02f1ee201fc0408123041e086c5cc812d171e348a8a8d07f1c4f1a242cb4b99807e37ac2968eff07b6389c5cc8b9708ca117430f907f8bce1784358907ea29f14b4811514d82ee02528a5c1770355452611c8098a28f1fbc21b51458b6616c422f84590ca1450621783b71e423c348a081431bce348c2d39143886e122c89f51419e0a08a46f5513f8f5e1fb23f0cb1d0b461f8289ec7ed086944ee3a987f6a2731c0c2784edf9dbe0f9289bc6e109951f6e3ed87f0a0e316bc30a8247172641c42f05135947e12da899c5a722631704897ca27102544b67c087f5087144ae017912990263dbc040512789161eca892c1771a893b7e2b48edea247140c1f6512187763e8a7b0c3b51ec1447e0188f78a23b16bc305511b89a61ac42dc44c3807a130a88cc67b0531445e86f825f01ae17e288ac00907bd444e2dd822ea22303a406350f18b4e1fac3b5879521e13bbe10a8eeea21f00c4886c4530f2740343c983c6a0e710cc839510b9caa44260c18094a20f140c32850f1a1e2043a882c49d093614a2881c1c9036d4406245900c83fb07f417747e18fb61f82822c031078e017422590448303060417750bb8e8e42ea87fd00d0ffe200c7638f0f021e000c1e34fd19d2e4032261c0a31fa2130a87ec5a70f65423e1fb908ea1f71c0c30350f980062ef287bc1851fb543d62d38215040d43ce2d38206907301441f6883907d543c60078206a1df0afc34a50ed89a2133433a86b10ca10dbe35c836f0e190db61b6811ea1d705fc7ed47c78452022a1c2c7c70709128625184a10a5143a621283b9218b05fc24f80950132107c00f8245218a0482294c5290a621942873c1cb0a1606da872c3f318d5437e0258e55108e437a871c03708c23bfc06180c90cf6040414c50e1856a437e08085f89d830f1c760847c940307a450050dd8ce614ca777c5a71ddd436e00483e29cab025472a8096a1b30dac17750d78266423286ac24904960ad2869c45b2101434623b8192a19f060c0c282b49cab0dc472a4447888e3fda866c1472197028c08f50c9a12a082a863d0c31779431635d82eea1871d2c4178f00a183086c80b8080a17f02942378448a17b086c2e050bb90a21b3a788c05300aa0ad258ec4331e2105f60be8b1c8d6b028c35a8f24a173420420f50b7837a34443e450b58b82168420f50b3a10241d2858c85309e542361db908c809f04040274ec98b4e086c1058ec9010542be27984ed215b1c0c27e50ab906e2ef2854c3bb1dcd429e07c82b4a14b168c2e050a3884e1b9c23184d2a14316bc77046b589a6047c1b686b4a13f0fcc01f84610186032406b909d859e040a84dd08300fd426610d880ca12f14447fe509585c60b9c5ca509388563c7a848c42b04520232836c67120d9423e211852d1d8542362298f02a117030433e80c2a11305dc7ed5087886614fc1f050858102420e7ab83c8a10316cc83fc5b10ca13cce0608f33018541f636084aea0f71be432885b3083d41e62968efe818b00bc06250778a220f2283ac3b90846107a839c5ad0f65209641287a0a0e33af4304506f83aa017a836c2d10d39032e0528448818b114c1e387d5202e416a00cc0cb00320312835cfc1106e3eaa834c82f20cf084c0405065847e3bea831c4230a5214c41e786f909a6172c20f506189421942412c74b105e416a0b9cd45048e2e4c0ba81731e2e3aec1d082748a8b13fc0de85450cc6205c3fe851c8daf109c2ee86e70dae1be44128650a0bf) (ReplayFast.packedGroup 6 0x419a952d1c122794a8e64f83e2a54310dc87e87eea53f02ac015529d88962a8294dc04107bd4a660998ffea52f084c77d503b877a40ea94ac1dd247748ec3ac529380624672948c407086d4a3e0a18b8e9f4719bc34c44b98772116425c8fa28eaf10c421c87570fdd20de10d912a8f4300bc3d0883724114a3625180991f120472945c4e10c194a261f88b98a50f00fc7285285893e417a941c4231d194a060968c70a4ff00e41f983d4a4fb028c090527b88963bda93cc04b1df943be2888efe9e9b06741d6465b8cb63d34877408f8856023a368c6a90da1278e1bb89e28caf195c2b6927785921a5293ac661051d3c1e2c78f068cb7196c1475273859a19de33b82988e471c8c16b8edaa4e3086c6c2526f8f4e0a3a936c6a91ecd1bf638986a50df948961b582f694773bd47638209040a103c51d4f5f891648947af80828d5b1ab437e526b9ede020a934c51121350b4633882d0a4cf1c0c39942d185a21a7a932c2d10ce20a62931c6210dc6178a930ca270b85497e42c8784a4ab1bb42f1502d87760ef48ea4881910200aa3c6c16f0f1a40b2070c37100e601d4070810103860ad2383c83124a905e6383817909dd1ed624582e124561ed48c8525d85b20ad292dc7ef102549660b78fdaa4af04cc04152558b5a17ba929c25705820962928c21d026e020a927c0730b2201c2926c81320d341a43f7524b805e49260409247905e49163f79186a4871bac328524180ae00aa91fc1431e35485e24582e12456003c90b523d86fa04d481c51918b5a464291dcf6d10310d4e0238353102548e60bb8ff0a46f084c0415235836e00aa919c05100e93c8e17085ad1e4548c621a8a3f096548be2c183b2a277106c015483f848e286a3eec83f09e51da60b2837503291036010853507d9102e21987dd24190d4e89d805e84830d4c120401188160044206922b05c21da4916cee9041548ae170812f022548a609a837a909f015c4275227828a2e3a912c12d021d45ce20a9172a4471b342d18f92a44306f42a3c4ff0a8d3ebe1238faea08f015c2ab83ec9dbf00c43f787ed0fe21f343eb8f6d1dbe0f22175c4a305d6411a8e8c5a71e2516ae2d185ab20811ec62d7842723151d9e8e291d08823169c10c82e108221ec43b38ee90226003c8d0521f885608ac046521d86fa097290dc48b0252043a90cc1310109485e7638ef5022208140b29148a42b08542d3843b144e1702909c031078d48461fb8ec2a41f45e43e245c9884e10742e484d2a41b011c1f2520b8d8216fa904c2210101481e1c18198a40b03cc49943a5812a06b402980550749408625990211011480e0ee8faaa3a703cc8e9520182ee2102106c239041947fe1ca826ea3fb1b8c2ef5137892613d489b51fb9082137c4c951f982663bb67768082a3ef10941ea51f59ede204a8f9c17f0241277617089dca3e3084c51b51ef807a0f6a8f6c04700b947ae52f847b149947a67e59196a3cf0eec20f51e589fe2e528f1c125232d478602b83ea875b0b541d651d581b63fda156c2ad053e040a8e9c0611eda1fc421e5047a08e047a8add15b00b928d621083da8fb70f943ed8438945f1084516c03907b5055e2148157011928ae0af8018859710a40b0808e81771a0416580cf0ec102b605d80ad00552736037859108010c5618a831b06122992188c31105fe272417d89cc85ff0c4417f830514590c7e141831f146a28bc18689c88623272c5158311146128d618f8307060a274218fc285050628d4515831f13953316142828323a92a0666291d3150133168f0821b043233128f0d1c3199928f68f08a3d145e0bec51a51e1a3c228c41838a2ca3c30c041898a2aa3bf054c230803f01914776018805ca3b700cc040501385060a2480951d982b2475e37284cea3ab05641cf86e50691474e11091c28fe71d9c3f951d18a320f228e7c6132319473629286f8a13700cc84d51cb81be00aa8e4c55707dd471e1118dcea387376c10e8dea9503470c65f40dd81ba00aa4dcca81137211e454251c59eee10e28e1c221043e32ca877c65b21dd454e2b589f49eb73d544284aa180663d6a54ac68d0d16181a549c519169d26ee4dd8a93154211dc54a4a9388f611e4549513f8aee3af25e3ce0d1f722f1c6fb9153227d47062d184310f5d46fe36680831fda1d6a8a9cbc71bee109465e84211c2a105409191bf025a454c6c14d199a3246ee21e8e0ca27f108c70e84251a2e32f27e3d13f08752f1e5e38e0c9f4308842e14eed9dda12c25e3cfb91f8e38847d08bc7237638545c78d2d081220bc7b59199197a10ac01d8e1d0d8a170c10780869f8f46ec70a8fa10862387c20384151b5e360c8df8fc6978f3e847dc8123105e3a5c8cb8cbd085610a40ad8e1d1c2a2f1c6f44fa19f42048c21b87ef105e3a5c8cb8cbd085610a40ad81431c3a38546f48d2d0d9a122c25951b9a372451a8a9d1531a5946fe0918129171e34b27d0d1bb1c2a10dc3f78e971f42360c5c78d2d237b122c094900c9f4305dc7d051bb9c1a109c70e84211bee10a465e84d5843628da267c4cf082a13528dcc0330ead46de1b8824ca36b0494110808281c3038406b8072a36700cc8b04ed580e601d40e18ed4a18b05fc8628023012946c601a87c6a35f0584112808ca35b1da477482089f273e4c04251ab80720fcc41c51a98d9a)) (q (ReplayFast.packedGroup 6 0x10e43f78e231a5e385c2459072a6ab28ac88490f7006a012c1e09355140201bc9a9864f0c763e547fb846710fe219423b887ca6ab2e4c88490f7006a012c038810116de0ad29a9c03508523354045935182c208ba9a5c4391f76095a9a4c15b010d4d061e0921d87f228ae01a804b264221ec7ca40ed81da32fa42dc03701f20284061483982020a4c51545e78a7e4c8a024c3e107c6000402483c9078e1f14331844f1f4d042e108921c81db32c464d9349085e20e42b2805b08721fbc3fa87ed0fae4d449a48839085e10e43f787f71f4a1fc43f387ed0fae1e3c7b587f50aca012c02d83b50b4e08542f3933b04621ecc2e1823b047e08f428d85150d4e330404d8165021603b49a581e910b503b60b280ed02fe32cc9a08c8681db2b9457482b702020a4c0bf8c870916123465d811514561cfc22580ed08da11f29a5cae7219d042e3608485042a00940d791a105be4d2c659811f190e122c0858cbb032a057c1ba834a823f051408f53518472179e7c5878f1ed6179c40ac5a7042a4cec87a825724a6002c0d881e307ca1e1440a920ea69f144499d534d81ae0ad29a5c30d06f54d260bd8cb68167087c0594eef8862179a41cccb102f632f441c8cb681cf03e405080e6907310bc8968eee900b057c266417b80960eec9a480351fb63ecc7ca883902ca0fd44028ddb1f663f6c0b2804b077600d47ca883907ea201487b8d8502ca00d4025843d0fde1fdc3b28fa51e1a385c229922925ca37ac001815b243634bc051817b1e9a1aca402d34b006a376428c934d0fa61f447878f811dd61fc421a8407269e1024402534f810e022c0918429201a375a9a6c3c508a63c346eb534ba69608e46c190318a3240c29a5c43d0fde1fdc7b58fa51dde2f1c66a92ad02460dec6f450318b4e0854818800519ad4d2665f8cb100964d2479483f507da14f421e87f5106233042189322a69332f428c9347887a1fbc7b5933aa1ff114c245812921fd1046245812f08214d162459328a0633bbc81890f486d70dac126479984221e62991c5ad26454d0e12c8f8582ca3e129a0c12706f54cfe0c2824b1a854cf610f875ea677085476745e78b4620c47c58f81042a08fc85285c30be217bc12b825924a60d5c92f85e6a66f122c99b48018332200425b53399f023fe2995d32b0b8d4cde09484b0a66b092c0c2809aa54b122c9525333a3821fb2998c437265f3c643f6532d8932134a995c25d1ed61e6a994c12708211e661be812705c2096451d8798a64f1ee439f5325893e49f28dbc841236e286a991c23f0bdd4c86025803501c33f6c0708fb2a63f050c08e531d82620652866c4992199263e122809906ce09ca1bbc07d06ee263a584c123025a04cc5c78b08a63704c409b8db6a213014c8845319891604b425953178d161a3c0bb84f2a62b085c62a531387760ff443d5311882a10742f1530f80aa3952986c68d0d1e015c1f745c9884e177c2e485e4a617048c0988b8f131d4c266cd81371b893d5e0428f57078d48b6019812b05c248b40425307886210bc6345305874207b413b530381fa17e26d9c6ed0bbd038e218842f1b6503760368a1b048a090c42083bb009600dc96485f91f2a040486f92d10d1a0fba036ca1b048a210493c804b03de07ac06e806d07da0fac32180e31d8903760f581ef143609141218841077649e40258f9510724b441f7868d0a6a0372980c04b006e0fe403a52ff844e495283dc42720f54bf6219919ea5f710bc76fc0471dbd4be631082470b5e40fa97bc0471639442e025910a9db3012c01b8ed8a5234a4425952f585060a141a652f385120a1408f52f19b0204b468652ef841e4bb62298aa0a5d705bc04a52e982fe2102830c17f0129128e2519060a057012c81552a7a1064a9a973c17f1fb94b961e38f779eee10f2971c41525c310742f252df842624e296ed1b3026620bc3f78fd5086d4b6e3498482a5b3100c1f652d782ee0262205c53f08154b560bf809aa06718d432285369e2f3c5c81952d38b62157a968c68f01c60ad2713c68d1c4d4b3e0a880f7034d4b362188c8aa14f3b1c829810c9f6f429c7db52cb884e1bb40ac8f7a908f0eb413b40dd8096211c03680dca59303e42fc52c38262322a957c0332586204a915c6c10bbd488e21892219ee246ca791c12f1e45427e11192229ebf427c6354bc390822f0a3dac2110f690c560968f5e85ff0c5417f44c3898647ba90cc03107bd20ce34788328cb70afc32d51d9891648aa0bcc4f902f100460098010a3a300bc90c51c7842a47428d2c221238d3d3601b91a4813f0a0404f46fd88564aba356c3671e990d5e1ab86fc86bb0d7435651af8ad2488227dc4fb23b13cde21491ae95130d74544417182e23cda3e4c5690f91335e66b83c8a58f06141b9809aa2db10a48b65273867a49ca8fbc03d23ed47be21291ee935f036c74749ad84fa09fc2d6820a932326b44c88717135d4b169618438a4ab109c92a52c39eee0f22916c75d0b5a48b2960c38304b14afe1098aa0a57b1aec2dc4ecb9d96181a53ec5030af229f295dc493257313dc2664f7f807a3dfa7eec1471fb94ade1f98ec2a56b011c8ee52b3885e48320a6c499029a134a958c171093e04fc08d52af8456022a956c15b19a940ae01b902a85bb0b7434e52ab886e3dbc92b52a980720fdc76c52a78066) (ReplayFast.packedGroup 6 0x124c27786fb16062c147f182491a1603dc0d487189f4f1b347fd473f97f24224024434386ca0eaa076c3650499012607683430e7e01246ea4f8f8d9a169c2e24749a4de1eea37fc37f1b7d169636084ce809335fc024928f1a51012661d8e0f00923bbc7054049806201243e987d51f023ba43a98bbd07be37fc005842909260eec20f85a122da083c5ae8b591dba38447c7845b1f4d01268b6820f02ba124c21480f316b62d5c0188ef1078e0f2422585151f86133436084f51c260e0c37f8dff177a1d2c3a887491ed61fec3eb85c30e3610242d285a308ea012237fc42922da083c1dd841f0b423e3c414882d20161bfc9a181968aef15dc1f753718b4610cc3d753698b4610cc3d94eef8252122c8874d118e5e0eba574cf8b15d11cfe65c834381da1cfc1a18eef1a2210c46ee4d1186864da477783b51a2237746eb92a526db4a3c6904d11886e124c61987ef1ed61f349098ddd089634423f2c469233d124624887e49a23168c7c7476780621d9a3e4c7c9037a03c46884eefa6da0d0c9b8805707823bbc23793731eee484c2298dd6a6e74c345a18fa6a6e335dc3bb8dd2a6df04bc90b4fa78852124c7d3846322414db61a18c32a6d71aec17a53698686376a7d3c429092644847e1916d0dd608ba777c3eb07de15442014545808e10bc01887ef0fda1fc497d87cd0fae3db490983c9241a151402f43439dde00c41a18fa71b024d4e22992e49f4f3bbc9a9834326ce35f47dc83bb08523dac3e6921308963e9a9b3d35510253e9e2498fa723154d563f787cd24261fc47b687ed0fae10bc8cf847725694d4e1a18d84a68310f43f787cd223d46be217919c86873bbc1a191af087a00c49a951af887a1fbc3e6911f1c2d0d0e1a1843c9f4f16847c7d16d1f86083c7c743439dde0d0c3f787cd2426112c7b5904b0d824d021a1c3431ddd3896117916c868710f401883b50fde1fd43f887cd1f1620c47b692130792112c3318e25086208fc99185ad0be21ecc355848508820d0c1ee8fa726c2095a7d3c4ff0d0a46bc5b68fa686874d54074916d02ba3f0c117834300314d5695a8e049c4b388c01887ef0f9a0f24288936722da083c3f88f6d1032015c3f887e70fea3e2c0ea81dd1c3a15441f780f308d2120434885970c2e38941c19354a6cf1ddc702536583aa0d4a9a9c7f11eda1fbc3c780f307be018400590f5047209449a953638c2e13f2825c5a720954d86107916ca6bf11a4760535d824e06629aac25904724d4e3fb8fa50fe23db407983df032e414e02090529ddf2af477751bd88863e9a777ceef184143c687884ee9ddf310421e87ef1d2e3dac7778c3d206230d474b815b171e40be8de8c0e9ddf40bc7778c42a05f10f43f787cd0f1e3dac8b6820f08522aec2d385c30d824d04225846308b60f1c57a800523420b7c249918b205e40ea9a0c4931f854c862a883eea38f087c8bcc6cd2223168c2e150f18df608e42f850cb89ea132a818c21f0d9a3d1e09a8f46a05f1c2435f4fc3885205742694cd786fa2ba611f821104b125d60a190ca8e7f32c464d8cbf01da2fe401889750e7e33024bac5e901da2fe40188ae515d208c42d38215238e335c4b08969197a25d42be8cb700ae21041f784df12c91cfe21891870fde1fd43f887cd1f1620c47b692130792198c28a85a30f9a484c3c78f6b076a085411f89ad21ea082499187b30b86494c12c917900161aa41a886850882477408a80eb0e7d3bbe8c38eef0fe925d628a851b00620ed4409842f06a61fbc3f68f6b0f9a1ecc3eb85c324261104353920d102b045440b87c88eef00c48af417b813a4442076c0ed16ba03b45a28b7102f60acc157824d1f6505ee7d982390bd24c3402d817b085e2d520bdc4390fde1fd43f68f6b0f1e3e2c3eb8b5520622052076c0ed1baa03b40bd8fc312ea1ddc9a98fb3047235fc10a90eb1fb640bc0b283f5076a38447058dff1a5210cc8784975a6423eca3bbcfb326422d647ed818321ee2e4c01a804b056a25d43bb5321847240c4706502f96b24c827e1c0ed197128ae7d887cb1f85195e775910082f7383c076c17b01da4d0432b8a2b1aed3f5624591c09457195c51580e3076a43ac7868d871a1a4a946c04a2b8cae3f6c5c990f71456035c595902e945728ac025803500e24d4c1e0897505120a0c327863b08ce031a515cfb304720f041fc8a2b26412d0628c8d82945740c45a046578cae28ac01a804b21d643dc8848fdb1f6605947ea8f0d047209340e49355041e021c045841301514d561da8dd31a42375c21790f1891604a4878521d8626196a7eac03500962e4c08082b51f2e4d52515c657006a012c1e0807307f2012c01a8071168625d687b91091401195e1e0921d21d6195c2178d2712ea3c34700497582523f5232bc04b006a43dc884935d01d23ecc11c8fdb02ca28ac02d84390fde1fd43fb8f6b1f163e94059936126ca4d7c32b933a909700d49b14657847209340dc82150aca095c92981e30f0e1e2c79f884b051a195c4ba858d12ed4d9601a804b1726040415a93639f2e4ab45a453618706065a9afc101006a02d40558cd508261aca9aec071249e4d74500535785120a0c063534182f64d04076535581164ab41175341a6824d549ab535d910e3e529abd0eb26ad4d6e218842f1d314d660918192a6af4d4c70283b5085e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c5ab87410a2a146c0bf8d2901d7049401980810eb6402c3ac8f6d0eba3ba455080f32432206422781910016010c02282c1219101765ad8b57006602043ac8f6d0eba3ba43a085150a362a8412782390b4e082487982df001606c47d5805d01e203ac0f0883d0f0a0b8c17287471a5211448668e0aa6871f5c3aa5333824a064c996cf4900fd4bee26a92331afd46e621791b8a54705bc09052a1826e04ac6b25233a466135410d8f8ea5374bec409525f8b8e20c43fa9186a46748cc92f83c124020fec96b8263132d497e10d83c124020fec4b0523383de4c0a8ebc519178d2c9e5928b2705692b4636291108b3714e42cd4acf95a22b3c15a51b78d1618328d4d333230d42de20784aea13f1fbc7b59110a10b144484250698b463c4a822c23904dd410e1fa92329fd300cc22981371ead3f1609b909e8b3b167c2ce85030a711f7601987dc993f0b840958a3b20852a160e686b290731b14259477f8066132c268844b02463d5a39fc6830d0a17b22a1c047254502460a3932c809301240488dda86af3dbc78040498092086c7e2835688af1d8c690437b824a34821abcdd50123411470783570122411402482210066150c02b8c3b1f822a843a08b5716b61d743ac845708a6113c28a8ee91eda382c3b18d29012e08e41bd4543844200cc1e083fb18763f045508dff0eaa1d642258453008e1f5c7b68e0b00ba150c0a980e908f6384400c873f09ee41b4542437b8b4e43cc104800b03620b9c171805d0c6203d4077877e86af4224048d0451c1e01241108741208a0d5c1bd8519009200cc90487591eda1d7477482211072383461d83df0122002c834809686f70124019904506ae48243ac8f0f1eda1d747c58f81044220e461d8e11177a2a8488f85a31bfe112c7058fa106f6286c3608de50472057c96084cf09ea384a1bdd2090eb6402c3ac8f6d0eba3e2c09880b306f608e40b28a1b01264a6c6314839a08a35fa2a1d2fd008e327a1abd04500920d5c85b8e0e86af41147078049006641146bf92090eb6402c3ac8f0f0eba3ba45ae8b590a861464110804b00fa08c42d383571c223e0c5508e0b08963fa46f2815f10b620e486a8fb29fd304c41bd816501363f7411c8fe91a510d5e2d38037006648243ae8ee91f163e04110805b047e3b748c88fa101660d5c12c8257035e0b7c3608de51bfe0dd40ea83bb07ea0d1c94f8076a06b075481a50b784421d02834c23921e5411602482131f8b28dc0244d99825604946cc4d4782be475a4afc42f1ee9256e3c481e0831b1b147c9409180a6010400b801f009200cc90487591e1e3db45c9822100fa2a847d5805d208a112c5ac8b5d01d2031c6a3895b0122092c4a582b5031a0b344af495b92b609444b4895f0c2e0cec1d74f8f8e82150e28c8e0c86af00cc904875d10623e2c7c082210b4610cc2f88fa124a609642f7825706ae150c92f81e29a8f0d0411b45c78862171a60fc4311ee91f7621790b68b5701043ee45a98b5216aa515d069230d20ce16682b48fa7015c1f681a99436073c8db40498fa606a402488331a521e3660f878c8fa720cc01d8049106606a47e28d47254221043e98e0b091637541da8e110b46114c6ff843326e2085411f8a2a8fa73f14705848b1fb6114c7c787d30fa23e0477593431bca04bc8d4534382aa021c044820f082a169c7e98daf1c254a860bb80489f1f447c61d4d478352383a419c1a91971201e17091908fbb05dc04d45c78b4617ba2a2c8070b8d06a602481a90fba00ec018935310663f142a2805b1c32461c3fa87ed106210c41e083b502ee480496b83fb0472265c6a391c10c521bec24284f909dd20ce5c9817500b60f040bb9201229a442496b83fb003e265c2ff8f1f029e10542798ff710661114061454580763f142a28f8f240200c49ad919c9f1f3ac4900918726aa3a422a2cfc5268217a490085451d21342e0b28840983f005c97541a7812a007c06082cd034d15162a288128fbb01240d4803b1f1e307c84492a10f1a342c0bb9201229a4b5c02080550fb93f0e7fb84f28fbb0ed412683731f86122c60e8c150fba461a950cfc51f1e307c8448d0b076a05dc900914d25ae31940208055049a0dcc21a87dd8fde1fb487e87d7090a1f72937cfd5086244f27c7cc1f211231fc685803b076a1e347e28c1b18ea122c7c750f1891610c47c7c5ad1f8d307e60f90891865307e7c78c1f1fc7005c8a64c1fa112453402b90f10f1a3f8c2d382151f8612142458daf183e47768968fd2a1e310bc61c4fe39f8a30f27e1c3b525413e3e8448c409a1748049834b038d1e1a2c2784a5d843e3e3a0d4c1a919611cfe0bb8fe28b4b4d4c67f41a98e7e00c40d49353197506a668584311982012439f8d0b086210bc0d48a5d00b60f046768b031f8610f20d4c0311a1233ac0bb933f1a8606a49a98cfc835300c427b843d25ca1fd422587fb02a616940d44d0b9a161cfc018919d19753fee9aa84389a1732fc39f84390fea20c402493551f86342c7fd817709ee124c6a184ef04721bec6a38cc09ff733b40bb84f70926168c878809a9f871fbc3e6921308961fc47b6801f002e01048ee80e902a6030a685c0490e7e32fc02d83c116062976024817709ee124c6a184ef0bfe08c410a8a5c96070fec0bb84f70926026c27785ff150506a60a9817709ee) (ReplayFast.packedGroup 6 0xdc03980b723ed190628285b90c6a14ca103c6931549002e2d6875d0eaa3ba43eb800b040d18f621884c59ee600048c0400b80162c721fac21b196907ae10b8de081bb289c852406da4f201b41fa80dd098a2dd45b981ea8b9308949a444c580da17241fac0372606053c7d9825f010d037601b80dd098a0f04025927907ea17241d9863d101a2d74320480d8c862d9c5a98f950a32211a320c5c903d74e040f5910a8c7b01b41fa85c907823c3406e83b5009610c440681eb2212418441080010c7a39545878b6b16aa2d8c24587e08c7b3c34586884b16564d145af45c987ea01b478684c50782012c0f7889b0b921a34319863d0c7e19043448b6308ce14e42cb84530c4613f43778b790d8a2a5a44dcf0d006e0f04327863b0c92212c7ca8b5f08ce0be436684530dee23fa2e4c1ef0bf20404964804b1ca90fd626283c10b9220340f583f4908f14fc48945c9898a07bc2fc810107eb2dc45b7910a80db0f041fa880d03d601b42e443f583de0fd2410cfb3006a012c0ea81eb04be022c5e38f9723ae3954410853f16a91dfe56f8add056913168d8806d098a07ac2e4caeb15ce442a262d1b107eb01b49648fb3048a2bac57390de878f04cc980439582664bc2036c06d260603741e093851db10dde10b8de880db03740368fb3048a090c76c883d07820fe45b88b6f03de0cfe96490e0832304940998d2a81c700cc41787cd00fe0f241e381230b9101b6071820f00da3ecc1228ed900660f04025809502ca05fc1ca80dd07f207bc30f85f904ee03a4080837503220cfc288803307921f44805819683230ddc9968190872b012c04a817f2212038c1078fb3048a090c76c83c1084e124c06e83f903de187c2fc82770202366417b83950dda057c1a680bd09a50e5610783ad09ea49a2172c12502663592071c0e31db20f0406e83f881c73ecc1228033078207bc30f80e3044e131413b8395210a0cfa071c04b012a05fc884861f03de3ecc1228243006601f401b85f90202038c13b83ad1fd2058c1bb889b010a3e543ac82b51e1e41dc71340e3806e012c04a817f0c3e3b641fa81ef00da3ecc122803300fa2a84040844b0eb23c3c1e485111c4e445c14482831f2e03240b18fe924f207bc2fc8101092603a4025809502ca00cc04087590eb63c3c80583c90a224d64172406d9db20f0403683c1101a038c9bd820f1f660914121861f04ee0e548848b2b2711038e76c83c101c601b6036938481c73ecc1e080e3098a2034113804b012a05fc884824500660f0430f8277072a0cfc28883c90faa405c6c08085161204b458590de898b012c04a817f1f6609141218ed9078249e421384930dda1dfc26f84c507f20eec1f792d3083d13163768427044e00cc1fa861f0e464bfc28885b307920bdc3ea9017010a048c1a684d3017a17e2071c3c1101a44247d9824501c62cc459f90de81c7187c76c83f51f6609142fc8fe91676211c93c8245048644242fc81011b323fa4386849301c64e1c81684ea81c717e4080861f24f213140714b3ba2122ce459d90de81c749e4071937e898b109c2ed84c505c94dfe01b84270c3e012c04a8245006647141e485111c4e177488b841b1f293fa6249842709ea4dfa59fcb3f1fd22cca9c4cb2f05694e1e213841f0b9e1dfa3eec7dd10254e160f783f8a707048408d813f05dd3b667d98ed904ca265a76cced927030f04406537f8dc21dfa921c6db2485166e344868d0c6618fc2cd4f3d843638126ccc63d1e793036610813318792a3e6068133024a3062545cb2b02662d7a088ca8f151615ac50c410d821a0444007840f0415352e6cc8d4b026234721a0c341018d0cae1958120a6fb0f241e385c98a22112c2e4537b842e35e2934c6e124d14de635981cd05694dde10b8c34a4d3109c2ef931124d21342939c2171bc93ede170885a8e47187c2ef85e1204e09dc13885b10e46395c2cb485b880e10243a6433f806e389c2ef86e924e61c8c19f8597039e216c233864f1f6d216e01b885b01920a2415a52b9844e177c374907ea08b124c0a992b898a71b249484599844e47f219ac41d09a50cb62888598840b04c40928c531836433404882df066a0cb48228204a6eb1b2425b5269824649a29b9c20f1b661bb497f852b25ea4c44269845b157a4202202c12508094c060928d70a5f7370c0968d1ca5cb187c1078db30dda109c97f85250a564bd4988841b09a6116c5ae907a86630cc4064522b9eee0f22864d22b2521426641e8dea9f1f124422592e49edf1b041a54c0d981a30aa792cc3d025a303a6d9c61f1b65124637685c880f311ac248404f806e01d40278078967b289c8c34b31967a3fa4598483d84363b6c41e8f8e9db720f402e81ef00964b242fc810116b22d7472a483d80ba086c019924924f22dd45b98833a2160a8c14f90de90330514792480d81ba4c023eecf6f23651d06098813318a1135675d827085cb0b942cb8e57077e142420f42e59db61a7433784d285c70e5413a40f182462e3a075c2831065017684c80eb00ba3832075c05d01d6086c4068c3e81d7017410d80330102093c60f880d0fba1d0428a851b2466387c5a08b6916ca380c2d382471a8605940bf80eb1a59017602e84d5187501762b284d525f6086c02e803301021d647b680f11a862ef46ff40f1a5f6135410d85a702ca)) (q (ReplayFast.packedGroup 6 0xedc4118fd5251e343221ac06d00ba308402e8435040a460c6c14435886a017421983b70c7a08148958ae1106e083c017803f008e3614211861f0a5a0f6c8b9845d08ca10dc3f787ed0fe220bc3eb8f6d1e024acc02f812325e214f40ea92f322a12b862308eff084214442968d8526f6057c843458ba25e444221ac05d0866081421a8c9b005e460c6d1883d1b8e162c8ce8dc08b17460c6d1912b0866083c10b8b0b1b2d10d6102805d086a162c5708d7b005e10cc571d19d1b012b865708ca70916489c6424ae1876e41cc92244518eaa198c22885a90f5d18f602e8c9a886b10d4102805d0866162c31e912b041e36140af86ed1e164bd459b8b3e8c7b2b845718b3f1955162e102805d1e9e44ac64d4435840a017421a821b193510d69258c9a840b35fc02ec20500ba2c2421a803b0f8e366221ac433076e00ec2e4806d0b1610d43f68fd5213e4a3c608458b9e1a12de0368c3c840b18f402e806d1612081425b90df187e461c3f787ed105e1f5c58e8001181a01fa297c5a318d6118477f84210a2242942df82230d8231745cc44b780da301429f852f1aca300a102c03f086601b4102858b1db63104211852d0c3e0f6c21b844b0fde20bc74b8cd9041e177c3608c0d096e30f276dd1870fde20bc10d8cd9a4ae30f22c5c433040a00fc1db806d156e2ad4601858b180e108c296861f07b6112c22e84650b5a42042ee86c122aa312e24290748b1701b42198205180610d43f7858b213e2fea2c5c06d189508160368c6b08c23bfc21085830a2214b42c58bf9086e1fbc4178f6b0f1e081410d8c40840b020404190a5000a081262ec15f09a51c6636483810e3118f602e806d186e017431e90e100da3b6c3ee8c3c98970edc839848b244e2fd2562d0071bc918f602e806d16122b1461b843317f218f441e8033041e31049578c8b0a22048c0988f8f186918f62198f750c7a3172562c06d00ba33645628d7526ee109c30f815f26e52b16036805d161233642198edb238a3dd45628ac3167e312a8e2c433221704c4865cf7101053b6e036805d17f1398629591cc99b333646ccc06d188133660368cd89aeb01b45fc4cd997f23b6c61b4b09a1c2017621983dd00da017466c8f0d007617243e390cb1b3210947828913250e083c2888b092236442c21b91830fda35d47918e60a237168c8984b0996123792865ccd900761f1c2e48f0d00ba15946cc8f051226083c88d90cb086610dc3f6910b1bd63c8c69750cb8866168c8c387ef0fea1fb441887d70e7e4acc97e85410f1e3dac1db846b219641ca88dcde512263c34584c433076e383c5848e0a9b33336401d87c70b923c3402e84331b3237e46fa909f1bc1366602e8df299b310cc6cc907719b1421e2d1918723521fbc2428f6b2416134a66cd1c51b3201b466c9087230632f2843c423007e0f74127852d0c3e3bfc1ed83d708961174232908717322bac57392b8a10f10cc65d8aeb15ce10dc09a90810fde177474b908499b347146cc805d076e446c29791870fde1fb474b8f6b0fae4acc97b86850a82340c57e8cfb1faa3254843922719b1421e2d181350d9a12cc2df84b7090e12243319086a237366488d9269230e1fb41db8cbf19763f54939d227190d49a62199268a19716b44d690caa4d332fc65d909f1965446e8e28d9918d63bfc210851124d217a45758ae7223549a6036824f07ba16b45cc8cbf043244c28e2c05d1b3210cc83b8cb4a1bf0f746ca452f87ba01b46ca426f807e057c63584611dfe10842c185270a5e162c37c826f09a60cf492180a50191366602e91c51be632e46cc822724d22d749398e0d21be382a939c15f0dda4bd48eb52699b322d745ac92689b3300bc6f292731b3149a6211803f0a5a187c1ed845d2571475e1dc815f18d6418c77f51c59972451c707511b82be118477f84210a4e14bc37c911b1519451e01790ab1c8101768a3805d22bb00ec2e4405d8eee0172585c03102be1bb48e2937c80bb32e402e92991c1501768a38cb90062057c02e82270dda038c3ec92f726fa1f5480b808125ca383202ec3c100da2c2c02e8e0e96172c2c67a51478eee451a84fc219213d451e8a3803b0f8e0f045858e0ea28f1ddc0238de5197204c48cb91178eb23db490c510b9bea414470b509f8d9a427c21a50e180da30ea86fd2f72686458a276c49f02fe13b2865d0a50b861a9c32e90878e8e203c29050858d8212da83bc02f22b93fa602387ef0fda1fc43e687d71eda0f24959805f0a2214f40ea85969e17038c8a34ed98a22482a568d187144e2b4272ac4932195366685591d09acb461c3f787f50fda20c43eb908708d210cc1db85ad20e617b4242848b0df62fd40bf84f296e314b41e94b3f8dda057c11384270c3e36cc97f93110a4a14ac20d84d308b641ea59dc49f02fe046a598c42b045200ec0454b0f82fe4c92585cdf308660edc6bf883d197200ec78685c91c1637949478b09a68a34a208fc0a3023d2b7e245812910711f8602384330fc12b7636684b6952f04940414833843618f2383c0a31e1501b6419806d24f22dd2036c833261a2d5454b8431009601b4954883316d614fc7d9881304721c1c3fa4a9796ba20ca036c83300da2d42489c1431e4120ce036804b10662d3c44dc3b900723e52425c48b00224ca2423d18710433c8c3f6480d9e42) (ReplayFast.packedGroup 6 0x40c21b93570fde112c2308e9722ae2b32202c03f00da0a9c152829d05520a141418289080a10bc41c8b0f0efe040c9ab80c1089611840918afb086e122c5c84405877200fc7ca8041050a2bcc0178b0f080a2c5a41cc42f20ed0d5e37692f4803317245a18b4f050a0064866806d06ae20e45138ab4907301b441e884b125a1ddc41c8b16925b01b459b8ac70c2a16bc21792ff158223ae10b8f7490972f143bb8ad286af0064573883d06ae124c5b78657884e42a21abcb730cae10c414290cd10960d5c591484b8862307c1078b0b0f57085c5a4465780da2aea00cc06d054e0a9414e82a9050a006457d8ab515e22c3c777877e80331eac03682850cae2b0c5d78ba9161e04cc8b18b150eb6122c8058eeb096612c4360844b15860a7415482850506040c00c903902c60dd411383468caf01b4142884b159a2c3c09991b31572195c3ad484ba5320a145878b21107304947e58f008f5702b43d58ba9107a2bea3d5c06d0c760a7414287ab15862bc45d89163161e04cc12387550eb62c543eb8eeb09164c6441c86c10d9a2ed45c5861b073a1c0c30687330a7a1a7c9598551173d1eae03682a7054a0a741548285161e20f43bf8eef156917265a1806d050a1eac1238d451dfa286c0b2801710962c3c2e447f3885e24b22e4c7c70c9218ec78685c90dee23ac3f98b13171a2e6c5cb842f0b4e24b64098129265d1fce4968b2317d22f1409382e110261fcc7b1492d925a0b8458b8777162924b614289830d9a2d7a475cab9158e2b4c5608acd076e10bc9a2484b96861eac77e80170f8e091c50d806d1e0a0894489884b15722b1c5698ac1076e10bc78693451599212e5a18f05044a10943e386490c763c3437b88eb125a03cc425492d850a0a0c079892d125e0c1c49b484b973224ca3d5c285161e0a1c144884b02ca1eac1dd8057007600aa3d5cb2700ba2c5c2d684311e1a1eac5e04b27979210bc01d8b26909721044258bc9085e025400b8b278f8e0a9414e82a705522c9c78685c917d6122c59f484b908210c402e8b171e1a2f04245803b1a8a21043e385c9167e2c5c5e28b8d0432212a59fc2a7054a0a7415483b700ba2fc45ce9329164d2cde0368ad700ba2b1a584c53d15c3091c2d79188944f1ddc579494182ba404a2e3c3bb00a2171a49ec04b113523ae14e82a9020520de1428283127e24f417d89408e7f040c06046418456023a2f6c49925e5171e01b8f948abf00cc10b8085245a1d54007852f9d8e4762295c0c3059e0322172c42720fe1b9c2ef420d8a5641ea056c20505ca02b41068cb6895310c484f420d8862168c036820d1aca12a463281331f3210dc62687ef0fda489c4178c15106e01fa254c43100da093c2498439144e14ba227c1251ab90836036820d0862459441e8e6525ce0d5c6a7420d907a315a056c4a91aea12a422782e5015a157c10685ed1975083601f8c87230e1fbc3c780570776168c051817f264a00ac6a182df035e08322afc2e5089e12a405685bb0bd2145677f84930213190454640ad8b7617a4056842d0a2a461c3f787cd0e7e17b466f8ef119f502b602b83bb086216ec2f4806d25ce100c8f083ed081a14f421c87ef0fea1f3441885c70472350c26f873f021203cc2af8a831266049c31280ad1a8e3342084cef102111cfe6468ef1192912a6172806d09521cfc47591870fde1fb44178b09151e01fc0038ae11faa30f2584c03f00ae0eec03680a3244e05fc992802b0e822cfa570c06d181d23ae39f843122ca10e43f7882f1e02048c0928b8f1a551cfe2188eff0a2210e43f78f6b161112a62dd85e900da3594254842d0a2a20f460985ed18b512a6218806d25ce20f421b8c130fde049468b4357887204941ab444f85ca01b422783f118d61cfc59b84a918062fd42f6c4310b46342c3d544a980ae0fb429e91e108d210c42d191870fea1fc43fb88310fce3e942e385ed0472350c0b284df09521eac0798481032e2a0c38a86231a011eae09493308953461c3fb8fa50fe21f9c3f68c9301e6064c475847d0952470239fc3f118d601b459b8edb086245948c387ef105e3c040928d2a889f0b946cb8d75086216ec2f4844f085a461c3f687f11eda145428d8cdf191a122c9528dc1000e0f7a28dd1870fde1f3488f8cba8a2b489c0bf932515c2350c3228f88889f159465a8109a5ce10c42d1824f006210e43f787f50fda1fc43fb87cd10623db47d2921307921cfc28a851b01e60f7c2278061008a010c6e08ae5190e04243d54dc1801a47021c8c3910e71365e6b2806d0eae00cc61b4d65805e1d5a606c5111ffa132a172c2051bfe0b948704b1d88c23bfc210815f092642fc54684d30a0a490a56ecec704323edc791495b826a2b72172ccb912b600fc606802f163a0b9403f8cd98eb6402c4208c8582ca1522606c0570776028c0bf8b8f264a00ac0918b3f85be06bc7644b3780ae0fc41f6854d0aaa0eec01f80a324692c7658e90c110592c7677f85111613168c85e4ae18776127c0bf9325257a107a4adc83d1be520de0038fd48fc7342c0c9455fa30e1fd43fb8fa51062064c7c285c68a1314242af41098212123c0cb87e30582256a3d5c19903260b041aa87aa8c7b14445cc8796840b10d401d87c700ba3614102843500761724786805d1b0218f46bc86cd0432444231ecf0d1b02))) (q (q (ReplayFast.packedGroup 6 0x195e17880091b062f1c7f1808885e300246c18bc70cae0bc21c3cb6b16ce144488283871bed195e0918213010617de41787ef2375174624d849d083a1c0c30991cf0bc2181c36e9106899b0eec1dc83f910f50bc678f8cbc82e300246c192390012360c249824f178e32f410984cd1bd208b4437841f0b5616842db8e1d0ba238847cf817105e23e3469645d19bd21c3c363896d1f3625a401985d11dfe37da266c0091b0613dc249824f178e2dac5b381591ef6133437686db0dd608c481d8969083e17dc2da90ed088a13aa004cedb1c2a124c0048df7130a093c024865707f13c0e7868cbc9db700246fb824f1a8e2f1c7068049086e1fbc3f6882f0eca46cc65e8f4f00761bf4947808b1bd234b4107921680133b6c70a89851a8e383421b87ef0fda1fdc74b87650fae3e9478183f31c06012c83080951a5a0594094921b00120f8c7ed90eb02ca34b486891569e07351c70684370fee3e943f7882f187e10048b180f3197a3c8409187e29db7261476d8239012e286c02584009db70ee45e384930b56387410a8b6b16ce46ec3f787f51ed63e2c82592c10d82388427a8d14930b261470a8edb178e21ec2d54edb930a38541278b6b16ce38748dd87ef105e3c0c65e8edb23ee3d067d48c1e9e070884040803318d637da777cd47086d26164c28cbd1c1a351c21b8dc18fde20bc3b54d97886e1fbc74b8f6b20613576016919c930b12940c3824f1dde365c6f4837d1b82264c4c287030b5e184c303860b039e2f1c39385dd1aba3af26e0c4fd075e261a6cbcbc71b2e37047104eef9c1a093c6a38e1d242a14443cb8edb809237da6e0c22b0dc6473a6cbc70f09fa264a6a3cd4700ae365c70e8e0d0862387c6e08d831db638547818c3f1dde32f47a78efd1bb201246fb80f3087a1fbc3f887f71d2e3dac7b68fa51e8201827a7c129251e34b27a0c409080e12c481c844b04a61f3c8f74f03978e2cdc6fb8ec907e6411a777ce0d1dcb3f2c8b14c85848e32146a14edb9c1a10c470f8d4700ae3b6c77e8dd89db7351c1dd8e0d0862387c5e38493231616d46cb8e1d16d62d9c1278215009237dc7648c3f087a1fbc4178f6b1f82412c99d8cbd0d8214448f78d1508be12e2764d2b71fc249fa6e0d2011a8d365e6cb8d479a8e380a6d8c6c119bd365e70684311c3e35765e390a900ae210450d84db09ca0fbc2fe899a9a8f10bc7064d17a20a41d2680c12d1e01337e09693191012405c5f48083005e30fc03682131bb133468eb8e149927109c89b49db8096026a4ebc1cb0a16158240acf410b890cc60af80a306624332228c12d076a4664781845121350c4616b866d0e5a1a7215ec7172439078e147917703c50a4615e829085ff1a1427f881481b30c4417f80d913aa0bf44eb40d9861e0c0c4ed40d781ae036404a4c8d8a524ada60fc3b90842462a5f8c09706e202525f4c12d00fd2f1621791648f2b19bc34e476b8426495a3a6c76b0f2a1d325d8c7650f1e216c3d94b9d80322e8a5cdd17f25652e6641180051dea4682415c82f1c82001c4154b9780ae0fb2590c03b1e1a053c5c84305860a2c845a74b918c76193c141828908ce03225c6d1870fde3dcc3c78b71800a3b725b7c03708ce2dc2586c0371dc91eae8958b9e860b2dbc1828b8d17222c343d592ec961b2dbc1828b9116922dbc1828b8d042e2d7c5c68033010200640a087551d8e1d747748b0d05c204ac42d8f74972300640a8828505060e6c1138344971b00645738941829e42422f6c0330a224a9a2d5c5af23150c162f68b6f15760c142888031171a0f2457387d5202e2e42182c5ab0c760a9c14e81f316ce2aec0188b8d15ce0c147b9912908622d4c5b985af0c2215444a0869d0b2d2e461828080971b424c00c45ab8032424c00c8b4315ce2aec18281dd1df641ac11c85aa971710c45e44b3f82aa487a143c28705120eec92045ed806e2cfa0a0c1410bd92dc607e9356967f2c8400c863b0c9e0a0c14480fd01824d5c0a98466966f01b40244b0b850a0a0c1128b0a964f0064591c2830512477a590cb2116452c4e2118b12964700fc5b78b2707720a1c144802b00ae2cdc1828b22966f24f455d4b278846006478f8ae6964300fc5b7905107720a1c144802b00ae01b4590820f15ce2aec591d12b16a52c86211801920a20ee414382890056015c036912515ce2aec5a98b73005e460c5b3852d26ca1c8a589c52d07e20f5a585c39b06892a2e76e823f200a095a182c213168501a603480650055006600c830515cd006600c8b2b1f96020c0918125151617b45864ad39f7610f2560c0311fd125c6211852d0bb925062a890fa80330c1400c8ae6906f101c3c940198426006239fc49309a50c16182873f080b00ec37e430596920064182837d16550c1600c824f054a0a741d48285050625c44bc830505c2101441b48b586fa22d239fc019049e1cfc0248b4e8e7f250421292ad128200f414e82a905060a240ad873e944f056c7bf498383ba0d4a4a0c0191656093c152829d07522d24497804b00320df414e82a91576040c0798930926f11844a0492f877200f47ca492d843636c22e4c02f1ee50d5e0af8356880b050c586401996562d0c14382890b9200641dc840500ae212e01f802a8eff108c1f88b70880b01b41428405156a2b1c587842f1572049401f829d0552) (ReplayFast.packedGroup 6 0x5947e48192926724cc2128eda9e4f1b1498c4f1d892e12542948efe8d3300c48418fc08cd71a6472d866b0bb9004e3c790fd047e004c87a40d7806a022a039c04b172601cc03a8bf101ae49724eac1c1005520de0af84908dc3114c41b919c89a3109c24986e11926134422589d49e1713f42764f03a26a10da777cdd71c4230f276dcf1d23ed0ffe1dc83fe9b4737841708d24853f0a7c6d14dc788ca47ba68cc6351e592d0628381b6902b3a5c7b58814954f0f045a0829f1b8d2886325863708cd287e5538a1f0ace2882553c56d0ad62a9a14fcd850a3235ea0f9c2ab053e07ca533c74d105929961dc9105217127863a6880893b344148b945cda20a173483a49d582463d6242ac49f264a206442a46cf8b5e41d2190c44b210900360069166863b108c93f40dd81ba461a18dc0471a310c2e35486cf1eb63d9a15ec56d05790c261848303063a0c6c4f04309861227541908a6686130c2c18489d8861f0c741858a6485fb0bf418b830f14cd3b2615082b1020532362118c8c9d8730d4710c1dd0011195e210865680bb061c02e4db3844e36ca261c14309852f661db907296170554585436d81460db2148c6670521166624d90be888f24f48d540e78c421662026c04d01cd037e06f84469673006459c44bd860a2f6225cc4bd0971387e13e9094972b0ee483145019e963c02089c48b0252044c08784b10f6612cc81c835b0d52115428082c11729080e03f80830916000c3d98203022538765c981751e2d38561db93709c1b46542584e03895630fa6fbc2131ee537a67f58585132d14960ee91d2841b14941064dd9807a2c4a6d8cedd000a2ef226acefd00a6091c30c898f09a9360e77e805720e1351e77e8b9322dd34b67c8801716253466217915a99bf192c2994cd1841e2a8265ec03f162532161c18dee987f168c7d04bc79cb63e8c7464b6b84724a5a5b4c6cd1bdd2d9e83680c096cb114c95f4a7d8bfe0dcc38649858576078a43cd1a52385219e1108e1684cb099465146018c0232f23abc2211ba1180628c8cbe8a1318040e785088dd7015c97546dba56e0fcc02891231d9119ce0518f5e8caf00e4051814708c2438c198c331029917de28891ee8b5747bc2ee8451889641f2222cf49190910d6877933a87d7183c30487030c590dde2d9805124fe323422283ea8597124c81e417184560b2a046d14515190026706808d197a10d461f802f02e237dc0048e1f16d62d9c3ab8e1d1dde1fbc4178f010102048c1bb8b8f1a5a2fa46684435811a32f40b88df708a238341f98e030012387c844804b086a360c8308dd91a5a084c8c3812524d511460b88df708a231ac70a4451801205c46fb8039178e3b0c2288e031c1a21e470f8d47086e1fbc839848b21d634b2228c05107da29f403a4387847e084c3b583830e0905c6706808d197a00cc0048e1f1a8e2d945b484511c2a05c41c34451811a32f401980091c3e1d5c70e8451011a32f40198d471ee511466a3820f06ee1bb478543879a5a4a148be8d8282e3122c228408d811a2f1c0a5c15b1e3502367868e15178e3c6c0a18d2d0076022c10781230012387c04680571c060edc2458de91a8e16b417081058e9a1faa046cbc70076022c1078f1b028634b40918f0d1c2a37a40048e1f012a025c0b282390b5a0b848d68f6280132f1c0048123011a3c6c65e408d801202346c1812501e234b2046c08d1c2a124c0048123178e13dc7bd81051bd21bb470e81711e4e37da082c12b1db50236004808d197a04cc7a78d82811b048c5e38f1a801338340828cbd001237645e38b6b16ce052c70e85af0f8e08a430a801d204e02348c685ab0d62107c33985d102b61bca0a5c105197a00246ec8bc7070e388430d8887128e17dc70a8f372316052c6f48d2d26d640022fbc5a71a8e056c6f486cd043244b42e14387820a32f42fb83871c2917de0828f02870f351c5e386c508761fbc74b8f6b0966103c24585c31a5a083c0468219029237a2082c1051a323872178c17f09dd05c6004883d1bb104160048dd9178e16bc30a82f10bba14440828d2d093e41d484d8df6820b00246ec85af178e185417885dd02e22dac5b38105070e38542d58c1f206640ea1c3cbc701061d6478784cd070e107a082c0091bb216bc5e386150bc6089c6f482e1020a18d417a897e85e300246ec861505e2089c6f485f71a5a3cc480045f7801237645e390c485e305c40048dd90c2a25a20b8c0091bb218542d78bc716d62d9c1079027231a1b0433983770dda1b6470a903b1dc2337c6964009978e2dac5b380091b0605c470a8657197a1b6c7a782f11a5a1bac2d79075220a17dc041820f1b621792375c1711c2a0bc4696848b0012360c32b8cbd1e9e1bac70e82211dd90bc60048d8302e2385432b8cbd1e9e1b6c1dc82f1049e2f1c4c246eb8012360c0b88e150cae32f47a788670f961bac76d4f4f825a3b6e9428d2c90cf1b6c1dc8657197a0bc41278bc710ce34b44c2cee10b5e08c496f486788961b6c0b88e150cae32f45e386eb0eaa020c5f48221005a38741ed85af070e41d2375c1711c2a122c17888670db60ee432b8cbd0012360c6a38bc716d62d9c3d785a1083e1bac28891051c3a0884041875d1f023fe471084f912891bae2258bc71d191b6e0b88e150cae32f40048d831bee4a1469685f72331)) (q (ReplayFast.packedGroup 6 0x12b450e872d14fd0e363978a250e5a2a420e5c1a1067a069405e872f0cb226641ce8721071a1c3c167810324ee15ac4a284ad14fe072c54c49458e421cbc0d0838d0e1e069405e833d128a2a7232cc6590caa2a724ccc72f03420ce419d832913be273c4cc81ff13a526660d0833b0e1e1cbc167833d0652067439089df13ee27ec4fc894d108619547bd8999138e1cb44f54999a2a649da4a6c85906b925160d0833d059e196493b856b15222ab408181cb80ce072a396c06f1ebd0e7639681a1073a069419c833b059e040c27a84eb10cd1cb60d0872f067225a2393d02d0e59067603587270339219e65d82131bad113e6d6844f19cd20d64a68cba8e5b0ee41df84131f3e14e2035c0bd00d519c620a836706d213ca2cfc129190d153e10a8f3889d700d404344918e5e18b21e3c2151bad07461e392fa80d70b3c27581a5020601ac0d084eb034a074418582cf050602e4036804b09fa0e34397849109df3b5404b44eb80d6264a0e8c06b033b19c434481a1059e0a0c168869d073e0e3408180eb03d2013a035c30b033a068419c833b067a0b3c03586710d421a741ce872d0172021c277808709d501ae03581d10616068419c883512c901ae2a781d10616068419c833b10ce167c4a2806b010e32ec185819d129b086c70b4945861606740d0833906760b3c08180b90736021c71e821b1995219e1858835834a13f22cfc1a106760cf44a3454f861606740d0833906760cf42a781a50172021c4b289471069153e0e8830b033a068419c833b067a02e4043854f0b3e20d64338cba8b3f13f44a3454f89fa25920e8c30b033a068419c833b067a0b3c1cf839d020602e4037806703a2259404384cf09d7251c65d41d183420e34390872f0a9e13ac0e5c1a1052e02ac05c8329067a0a0c34680eb0396167c89d86bf207607422a7c1a1052e02ac05c8329067a0a0c2cb8e2701d6153c0e5859f22763e3481681d08b3f1064015430b89260c2a248c59f1d8a1652185c1a1067a0c2c0d280bd0676134c2098491059e13d405c80ab0bbe3ed4025809b06ca1aca2efc36700da0ec2277c4cf12d113ae50f8008899f084c79c449186160d3e0d2909c8617068419d833d017a133a0cec1a106720cec0ce80bd092106764cc81a1067625140d0833d067213bc7c4899905060b3c971819d06ce4b44275419d83420cf4194833909de3e240ce82f913320d3c2ef88350b760c2c4a6835b12f50d3e2ef85bb059e187c30e83b1069e0d9c836830b929a267c4ce897b1342041c32a8711061526660d0833d067213bc7c4819d0bbe1cbc27e42719e8609c464a81331a3509c64cc8f42833b06940ce827085670acc9874999825204b465444ef83420cf419c8677059e02e4055805509dd251e7ad89448ee300cc9a944ef85560acc27746778826106c2f244ef8d66025a1d5c42307b50d8e02a809484e33fa497084ee83430b3c33b81a084670fec4cb41a183420b3c138823305560ea40d2836312f506864a382cf04e208cc15583a9034a06841d5870f033a2664256865f061a1b4442b877113f90ba61ad82e893fb061c09c810712992666167827104660aac1d481a5133d251e167827104660aac1d481a5017a2662368c30d0da106861388233059e0aac0d083a88467251c05a82331289251e05a823304e20a644a347278b0e0b42156c6590cbe27f20d0c1a50342251214cc1a51a2108ce7a7836706c6048c08e80bd053209c40d283af0e4e048c1568417059e3e2464f872f1e3608ca156c2cf017a09c47c48c9f053206941d7872f0e4e08cc0918f4f1452446455484f1085233541564aa988561772514c2cf017a09c47c48c9f053206941d7872f0e4e08cc51481231fa928a613891128467048c4f183350c1608cc88c9056846708cc1c98aa90432347468f8a29191204c46874d1f993204c468f4d1d8432049c0958c9d145232b2554cdcf042a28a46a68d9b024a336a1c9cd4b1bd50a661c98299077642740288aa889e313c46f58135025e3472278cdeb1b86049c6b842999e9e0d9c7c482cf053218e48ea84f09a273f246898da1024e354a7e4ce431a8204a46c84d13826a04bc6894f5b9eb6267a7a2cc19180604ac6284aab9b9e04dc0978c8887270d8c7c48f4f06ce0e4c7e4906d12f626744d084ef093a3d144cf830d15553fa620a84ee9f93048c05e82cf1f913d3e1678f4f01d5327e13882cf06ca0ea407581a5033a2c0a554c2cf05323d2c31b81b6950b085c64f41cd86ca073407546ad87e20022138c2cf04e20e9c554463393f21c444fd4271859e0a64319827101d60e3c03682ac84e31ab404941c5815602e41308365059e03ac0e28a8504e13f8e098812b1a253f5605c80869e9f18cc14c4d4b9a963d3a7e4c677099d20d639588349f7708146134335882e0cd27d4c9e71bc93e864fb9153138d3e7e2f1931122f53e3e26984fc9f1b112435f86509f131a2c1b480ea9ef70d9434681cf01d53d7e0d281029e9f325c0938caa95571c446f74aa980da040a0e8c1cb03a10d8e16783631e9e0a6250fca1f15562aa20e8c1d11e953d6e2568998848711d443f409380aa090c0494f4f8c6a0bba0e2c2cf05060ad40e281c11e9702e494f49d5838a27527a4c02f26653cde2ff824c9e6316dc20f480d87ee012c4064f2d8962486c86890da9db7) (q (ReplayFast.packedGroup 6 0x8149198b2115cd019605581570c4616ec032864d0c9218ec14282830776286c13382630b7209ac1a383450dde132425d426b8b76192431d828505061bc415641fb84f22e8a0abcb5903f616ec055815704c6286c03681e504d62aec9258ae684d7193431d8425007a14cc72841fb8b76019431280ab02ae098c0fd92d70031055e2dd80ab00da079403286490c760a14141862504d607ec15280191616055c1d386f7055b28f45a442a58b4609e441e8ab51e262bfa13ccaf124962b0a0fdc0ab00da07ec5d1426b81563c1403681e5054e0a9414e82a916b209ac567924b15fd09ae5ac801924023c1457380650c8602ac03681e504d629149258ac684d702ac0368400846f15a400441fb83ca02ac3108ac917a641a425e41f3a0062b9a0f2c06516e5072e12692d682ab13fc05cc8170ffa1482055cb591686019400c83050b7618a405581530032019418285bb0c522d0c0558cc5017245b488983048173019418285bb0c520a14141823716920364392831e8157006405580b902aa048c0a88fcd15dd0556055815516e506861418289161905561828019169205543608b3d222105561428283073e0d2205cc019029e00ec8018b9081572dcc5af83050b462cf499e4067850a0a0c5058307141901960ce84bd01d6019414e863b0156186c34d80b900ce193432482a716161bc40fc8533001206840aa8b7716921b1c4ac41a1850a0a0c4b9897d12ce26944d1826b060e06844c44155850a0a0c2b6898112ee26ac1838b488157019400480b91576019c05c806502aa0a7415381fb03ba253c5ac81dd0c9a18ec00c81870a662554055822e82ab192431d8285157e2e0c00c918f16fa3c846278155027a2e1c37b8b7b16221b347fa41a18e2e37ba075c01916b102e603380eb033a02e2075c0eb0031019e0338b591686449400c406780ce06762dd819b860a2d62033c24f00ca0124033893d21122e7208ad12f2675019e14e82a7049e07ec0338231129d03ae8018b2081732cdc49e8ba281572a4c595806b82aa3c82033ce211575019630c861100ca185c0338b590032193c154920102ee4b5c2ff8ff709e6105478f4069850a0a24242848b23e62c6a033c4bd0bd20124033884f07e22b0c578900f1745019e033806917062bdc5f18ac9005e3f042d38f9b0eba1b147c08435179d01a62b2827900d22bb45798ab3156a0edc21780471736204c2d387ef0fda44c47b5878f21fa1f5c90784ff20961a9c1f188170cba110c08a4069a01e2b1c56c842f0b4e2c9c8ee8acc80cf2b0c57887ab174501963088065006a2cdc0258fdb127a2e747cb924f03363352032c6110c3200dc118804b10de3e52027c53114c9006e0d0833906763f540d0839b0616006c19c833b067a02f44a3886712c9006e035867b03420ce419d833d059e0a0c0d280bd0396013c39680b90156019c0ce8069069e01940758f8f03ca104c01583b10a0e006c29941e5855e1c9c0e2cb41005503ae15581e5076101a60ce806b009e02ac05c82cf0e5a02f433d81a1083210544ea83d50a7218fc28380eb00d20e240f9419d83420cf419d8339034a02f4167806b0396013c03381ff09f9019e136858507620aac0fa404f8396069405e806b03420cec19e8067055a013c0d281c506ba068419c833b065202e4043838d093e047a027c2cf034a072c03380bd00d619ec0d0833b067a0a0c05c8103066a06942ef8493151a134c7da922f0a720ecc027864b20863fdc33840678396069405e806b0cf6068419c833b067a0b3c0ce8f5f00ce0e7427e833509262a3429c83bf0a0e3d2a1ced3111f1e109c27e419d83420ce419e833b00d619ec0ce81a5017a0e740e584fc873b0cd463592550b3a0eca1c6c835072a167c64d42ad89fa174c39f41ff866a49520e2c1c503420cec0ce8948838b068419d82cf034a072c0ff836706ca0ec405e82ad1132270c23a89c50d1e0712156c1a1067606740d282cf039607fc1b38f7b1f42068419e833b033a069405e82cf03960d941d8824f06ce3dec15684dd13da11d44f842ad85920ab4319927710921e244fa81bd03c107fe0d0833b12760d740d0833b065207fa156c2ad0caa27ba0ffc1ff127d0d760d0833906760d7449c436786ca099c1d8435d83420ce419e896d033a068419c896b03420ce4194895d06ba068419c894f0d5209f4340865f095a072c0d280bd00d6068419c833b067a0be4164836706b60ba43dd87bf10ae1b4436987110b760e747c484dd03721d8406a8a55071a29021cec1cb034a02f403581a106720cec19e8a61149213f419a8493151a48ba1b3c1a106720be41ce836712dd0e760d0833909c2252a1c6c4fd066a13642698a8d0ba648ba1b3c6a90e222a1c4a6885086bb072c0d280bd033a068419c832905f20b3c5038a4f14660b24354839d14a21c441c6835d05d22a244ff8129025a0d9c657915d07610d763dc885d06b90e7605e81a106520ce4519827d033a293c34082f91f12137427081b9149627fc1ad82e901aa4c9a1c6c1a5017a0684194833914661aa40ce8a4f0caa072c17c82cf0da221447aa82e90206177c4ff41cb93320e74390872f0e1e02f40ce81a106520cf41c681cb1086216432c84ad15620d745394659953e0d74538438d955e12b454d41cb93320e7439781a1017a0cf416781cb071a) (ReplayFast.packedGroup 6 0x4aca04bce130df237bc1078131012e377c6f7837d0262020c3ad900b0eba3e2c011825904722ee404d4097841e020c3aa87d708360ee41dd806d012e1c7c7368c6100ba4acc74187258a7a392238fc0830eb23c3c01983c9107a1c7a04bc02304c6025a38fc511010620bc3f7875b1dd6106c20983bb0e3e1f7494890491d351c7e00d80190e4a1ddc56d871e8e4b106c1df83bb179a3a6c36b8e948e3f106c1df8c810dae31e237cc01b0c76384c1dc83bb19c632bc67786f900da1ddc60546f98c76006c6578def1bbe0ebc37c463b803a1c7c6ef87c70e3e18ec6ef4721816a21c231dc413003a008c04a809701160224130863b044a21dc43a8def0602222c0ae86f48e3f006c6c486e9049e012400d824f080a0ebc6f786f986fa21da37bc01b1b1103ee20d80fa8de30eec70446d58426257a0f7c02f2499006e0f7801b1bbe01b436a41ef8036377c00e802300de07bc80d401b88263c7c00d8cc284a70754074807081f72a545f9401b803601be1dc83bb07f621ea00dc4cd10f6006c444858d110d006e43d84cd0dd21bc4037886d077a0eec8ea887f01f6159437b821d04a6196c43b801b10e11bde23a8aa08de30074011924f110d1ba61dc8dfc8db30eec1dc83f88dab0ee498946d3877e0ee41de8bb5176e490a368c45306e11a7e44e88cb061a238a34dc49d1e61013e211804e8d33084c83241cf839e3af430341118d1a1a24088467199c6318440f8e6c8ccb37bc10e8dde8cb3084c34c464f8a72108c1eb464d818e0d049324545a3ee1e5c22585110a8a12d2324c3f11fdd190e7b58e970d8a42dc7e942d997f220f462042d3876a1faa0e1c2d9038509b6169826d0e3d18fe38886a5150d0d960ab81a103ca2cd219cc8bd0e2e22ea178c49f05e1034e10d80d31c81036e16a836506720ad406d84f2863f0ae418f44c7898e26f231dc333022d09a61698269075118ce3b6926c82d7041c0b5462f9e22026a0f1c66503c518a62c183f8839f181c0e7860a8c4b108c1ea45f78b5e184430345eb884a052a291c61d0daa177228fc51f0c5e148a2efc5190011133e2a784cf197d176618389c88ba7158477345cb82ee2f0a0e1c1c3067107fe37681fe8b7f110c19a41ffa4aa110c0ff45bd81c6496a2cec693132226ac389898c8a9b17ec39a44979cb63e8c51a44959ee248221f4c68f0d1a0fa21f6d2331bd50f4e2108495092e394c1e9845f083a1be42a6850f00420fb22b8c6152319116637c845915ea2a322b6c5cb0bb2107a1a0c34101850cc601f842108c20cc22b0c495041914e688286ce89b30e142f144d180624b121c2c6d90dd240ea191c40f0b7d09460a482251efd077e0df85eb0f8905ae1ad8f6702d60c8c3de41bb837609440f0416982d207660368c3482d337940b48de11e1a379c01886e10246136478d4169849e10940368c3502d2400c0048d79251213420b4c06d186a00f46f28f0d1bce2d1c5a5824f1e0a3c843e3820f024637ac2d390031af203cc21e87ef0fe21fdc7b58f6d1f4a244c2e180610326066469186c503be07640b48167070913666f28f0d1bce1364218842f1bda20fc6f144d9885637ac2128de1076a10dc3f790fd09164a3c69144d181e624ca25fd05f02de04ec94644bba4e2326a25cc3170965110e20e90a321a510d627a84d080b301642ad83ec87a34a1c23c85708763169c10c875e873f10c4949439d88be12e21cac21316e2419a1c6c48b025a0edc21b87ef105e3a5c3d980830b7a4c621c4c423191a117493f433d88a60dc477b87d5202e00cc370812320ce0cf21b8c033025a122c3c9435d884600fc1d58599009d0d3e20191e0868f12941ca433d971e343a19dc613207d0ce61b8934c863f198450b430b8cde0b7208bc11705d9039607291ca859f08448c842a5889617da142cf0526a23c8213cc1e50342055c59a8285026604945d490cd1629055e0f281a116860a945d7827902ae2bc2157c6c120410a960d081e50b760c145d14289897e119a0d0c1a103350a0e2d684330fd506865ac8b43003248cc5738279003103ae07581e50c76193c0d0815316dd09e659081e5968601b45ac830503e601f40f28b4303e607e45ac8019249244945b9426b8d82407a0fcc02f157506765a1819d224a091c00c81f914362eea0fcc2470c9a159415383dd0ac20aa414e81030c9e3fdc31d869f013207e420089b883f30194945419d968609ac00c85650c86019431d82a7053a2f7c1028bbb050e2e5c1e881f9033909ae135920104f216ec1828ac917762f7c5e792f700d22f643ec4279a40209ac0f984bd04f20a9414182ad051204b415782cf061631c4563430b8b460edc7e342cf9792207c56b42af885e2e2a156c285161d0a0e242848b05060a22152cbc1159a460c5f5428995722c5c8c18b2485070a1414492a284f32f3c0348ac917761f845ef426b84d64804075426b8aca0a7432782a91fee100472680191672040c9028ac883e72d640f98018833b1a7c50f4065833a01941358b59041e00647828b2084d712f403281e584362b9a0abd233169d02ae02b92d880cb066c055815703ca188c0328b59003201b41358ad92496400c583426b803201b45688b27159a492c8018afa83f713dc0bb8fe680cb02ac0ab862300da07940328b53040a09ac5d18bb503f62b4491c8ba884d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230413d82bb023e23a47fb902d09be033444888a505220d84766411f857606f4476865d0d4a10fc08f87450f1611dc14781e111220be41278298823f13fc341881d0c62077c13d827d11722304466826706520d0a068c08111be1be446940818036034437d87130bc6020437c88f681a30dd400d80d11252063c07d892503c6245c08f85650ace0e140a6411f81a224a400d818f06ea249416281e3122e047c07d83b9077605b42ff8237067220743c583f90b2206ec193416d81a224a400d818f08360dd449282c503c6245c08f84dd120a03ec1dc83bb06de234423c847507f60fe444b88ff00b615f42c880bd029a0c9c0b688c8846f03ec2f485ff0bf60ce40a681bf0f89078e00d8375031e047c0c7801b06ea03ec1dc83bb0c51063e068818f11ee161c36c418f81a2063c49041b9803a009c185879503721eda0c7c0d1031e163447b418f81a224a40c7891d11ee164c48b82371165063e2bd838482db15a40de82fb03c5034600d818f065e034432c890b14fa18d47b282b881a30cbc0b6818f052e0d5418f86f90cca23e426e8a7d0c6a1a8c35c82dd1eca22ac47388ef112223a446688f1058206f432f80d10d0e10fc13e835123c90c7e1aa801b077e0eec04088fb122a1374302865f11e6240448c85930d0e10fc1a084ff20da231413d831f0f461ea43a388110d8614721aac01b0cda0b74132808111f6224c26e86d2865f063c00d855d065e138404086f911f10cbe00d865912163c1c15cc32f05720994483432f9216163447642b9915a0e1411b8908852f0ee41de866f03721ba423342658b020cba0dcc3b9077a1304378418f8c76006a0c5c18b0bf617fc0a681bf0671062e0dc801b01f60efc1dd8563029a06fc0de8339064e0dcc132416d80361c5c00e802702460c6439a841b0bc61c540b680c1112a422c0618297031e233c1a8872d07720ef40838633094a119a0b6c12300361cd420d85e30e2a0c6438b83bb09c2229c0c5873f06aa02f44d788c712060ae493a80d50f461dcc0b6473f83160c64091801d004e032447e8297095a233c1a881070c651cd6091801d004e1cd4185906d01911cd6091801d004e2d9a396c4e1114d0a5e1df83bd0f3e0a5c79d47158832009c270811a8bc7178c38b871512511c9e37c887a8e3f23bc37cc3b9077616341fc46f18cde119a374c01b0832104c00e80271142134c38b889f06162d9a369c477120119de1fa8df8870b0efc1dd83848ce32ba43fa4665877e0eec2fe8e568cb3243c38989108c771c5c444441b8836243a2f6c01d004e031a144c6750511178e493871312491576011809a8a6f01c41fd44d988ea235220dc71712190ffe23a88d6870b17ec2ae43418ad222ba19cc339116d0c9e19388b2865f0efc1dc866d0a6d05360a6891c864f22a438b88b0829b246c38b88dc823f234c47a871711ed03ee490891f0e2e237a04bc1571739020649187131241006e1dc863b0102338c374801b1b520eec07d8def0262025a07dc3b901021ba431d83bb029a025e3388e7681031ba437c80810de2006c3934081823e0c9c04b80810c3e1b4c6ef4081823e00cc04b841b082617842889083023e03ec20d80970826178c019808116ee2de41c2866481f7106c04b84130bc214442f1811f00661bc400d824f03420d0484d83c90f9608143eb80fb0e3e0e1419743418dd20ffc1a08c4487ff006c6df4341823e00cc20d80970826178428883c90faa1d4c5de86f0864f1ba431d83271816341c378929b19f10c9e01983ff1bbe0c9c26c83410bda18b21a0c01b0de219941a091291b7d17b6374806500661bc404b85ed0cee31141c2898317c91366193806500361ba41ff8ddf0df2025c20d84131b9231f45f786591d690c9e1ff86f9012e006c20d8413064e37245f68bef1d6a13641a043278dd20ffc6ef80330de2025c20d84130e5a17842f1851107921f5480b875323b60c9c3328adb15b20e12396c6e907fe377c37c86f1104a3202393cead19021ddc6e543ff8e4e0ffc479472787fe1be4378801b0e4e3ad430a82051d6d1c9e1dd86e90df21bc41df87270c2a1574478853f1d5e4a6c64147279d5a4a6c64043ff87761ba41ff46f9823e1bc4374801b07721be46d4914718c11c9685580808df3047c41e863b1986377c110809710dd19661a083850bca144432c46f788d242c2086c2e102190d063328ddf012e006c1a08dee8dd31ba40368dde8dd3047c04b86d3842621ba1a0c3af11690cbe0988dee85d700a400e8023004e220208fc63b1985025e31d8cc3012e0bac1a0844b08320074013811f028a0cbc064434199a21ba2175c34105d6083c37491db105e1fbc4098d6c8683083c37491db0eb23c3c93d86e90066083c8ed87591eda0bac00e8027012e0d0407491ed0832104c1df83bd0dee1be456d8c7915b21b4a37cc09705d6083c37491db105e1fbc20c8413166e204c5f28be3070a317475146f78dd20bac37b812521190bae1dd8bcd1796083c37480970832104c1df83bd1542112c1758e950da7490c62e42eba5de1ba20a6c3b90c76338c5db801b1b522ed42098133024a0bac73f8d5920761b4c231814c85d70ee431d8ce3003636a420d8413024604941758d58812f006c709820f07720eec37c80971b6a257c6d4471f80360eec6da841b00da08146188dcd0e4a) (ReplayFast.packedGroup 6 0x122c8758d0c85c707b4171430780361ec217fc12f01aa1f2c3ff83c9096614443608aa885f716b424582e10e9a0532175c6c724c2204a16bc225144d0ae634691b68523091c00c8b931a8a1864148408b9dfa005c30c84d50116105c54a42978b5e187c5708a950a960a5a141d0ad09e506e66be81b90012011c16b8c9b2302361c895820f165e0ae41418019053212ea0dcc2d719360ae41418d7d04fe361c0dc91f509763f020dccae1020e14f410781b885af0ae41418d7d05d6361440987ef1ed60b5c6c08f05044a0ec40b442eb8572414414142e9a19e18ba15cc2b91af90b760b2848522d10b1e21792c52336204c94d8b9b06a613fc33187f1037a3db48b882c725690a0e1418d768537124c80842839afa07bc64d8d7d05060a6c16b82b8817313fc05c920e85af006c2108d8522da3bfc10785112316168489842d190262e6c3f787ed1ed61e3c3eb82150b4e412c99d90fd241e467c353865d09fe46f2164c22d22e50aee1bf825c853735dc16482bb1afa0a0c164829b1306493483c8ca885370a6c409924d26aa3282164c2831afa006415c8b2f058b31ac0ae8b951dfd0a0e1418d851afa204c3f7842f076e36047b583b121fa35e424582c0857f43f42438f6b21fa412c99d8489057d0b069138d0c857f1b2c17f42b990264d546bd42839aee35f414182b8857b13f44cd42b985720aee0178c9a857310bc6fb8c9a853700bc0188ca085070a6c141842b1afa10bc02d82b9001235dc40981dd0fea1fb43f887430fae3db48cf83d100c10ae62d7842f0c2214b46c084370fde3a5c07fc0ff090a1b3a141c29b1afa011c1418d8723020022141cd811aee204c6c3842f0fda1fbc3c78283041e08ac6bc91911e460b7c5878d0c850714b48f7844b05063dfa14dc29b006235ea14dcd7b1afa46bc2178ffb1b410a662118539204d0a5e00d85af084e174c36b42919a8e09d40f690ce851f1b342e1828b22590a0e1418436851310f41bf8fbc85071fbc74b81230962050c2458d0c850310e43f78f6b076109fe1028d7c84f701b47dd8c2e8277006c051884a823b04ec08e426d84fe0a0439e41c7838e15e475e42678b6241d451042658cf21f7a128c43b048728fc257423781e61d3c81c41e383c604947b441e39efa34320efc54d0e7506fe1f991e08377296c52c8569141106e695993431f81069e6e8821f1bc1069609882230105068e21787da833f0a8c7f9419d849e0122011c9e51bc900760a486408037221c393801b003a21ea00dc01b05d5007644383b907760fe400e802307f6493c8168889048621f205ec21f1b09006e00d83b9077a0a22037c2171b9d006e445801b033a0074011806f00e201d402d8887034602f4394872b033e1634168853b0ca622b448388c311b206f42b48313130902f605e88888347221c0ce801d004601bc03a888507720eec2be83f8817b0bac0ce801d004601bc038902d003601d444383b907761cbc31483f90aca068c43b801b11160b240ce801d004601bc038888710fe220c05e82bd0e4221a205ec3190e1e195434a884510161c74446863f08f221f4432865b017a21c20d1c19d10d906860d28ed2833f19b400e802300ea01c42c3853a833b221c266859110f502fe09780be831f061c985418b86e63cda0c4c5b30a4505b6108880682d7089c931414d876e0a0a0a0c317061d047e12890e8820f108c8a740978342025a075c0eb033903fe21585aa81f703fc0d340d59d8e4dba068c0331de5033e20b8376819b10542e840bf9dea2b7205dd1fb23c102b62178c8a814f04ac2af4081830e02b2032c3b726d100a610b922c804f0504053401b91160bac443801b004e020416a836710f60eec4e6802300520ee41fc857d03a60fec1de91d500ca0334446868b06d2138402682b48103033444680270036221c43d826d0772007401183bb0a6d006e068808111c2236405d88bf057e09ec06688e509ba138446b88a30036232c3548307017e11e4447401b81aa02044708681003603ec06688e5077e0ef435c8f3b06de29f42f485fb067205341af81bf0536206c8c9847511b619e446a40bf8102033447288e111b2137446b84e1017e02dc26c40bf8102228c47080bb117e0afc330811f113902ee066808111ca0efc1de906d11c2236405f889d019e3cec08388d709c2228c05d8189111e02f426c41398b760122083c0cd0102239426e88d8819f0204013906d11b202fc20c84130cfa3e3a05fc081019a239405f88d511c213741ff40278102009c43b40bb8102228c46586a9113a1a7c17481070f761ef43d3876f027212b446a80bb111e02f445f82bf24e902ee1ad827d019a0204472801b01f6062c05d4027819a00a400e8023004e22040c78123030e1064013819f034a046c435888d10ca033c0b68874819f033c354830d02d5063e17581a310d105b61b48f52823f1d2417440cd819a222c00d87111111033606880cd121606e447d906d02da23243338e590622159408f88f682db033448581b911f6197c0688e5906221594479811f8b2615fc00d89210d061a944628915115e246413d82bb09fe047c8168901087e1d1c3d1880f051e1b1c28e411f889617b2066c0d10d4223dc132871f01a21a8406688ed0372239a066c0d105ae1a0c1de83bb11da39642b2857b0b1e23c445581bd20da)) (q (ReplayFast.packedGroup 6 0x3fc0c4831905ba06e421784370fda0ce41e8842b01ae046410780d51a790f460dc8339085e10dc3fb8fa5245205947ed4339885e10dc3fb8fa50fda1f5c3f787651d2e10ac7908fdb06de04640918165090a3cb46a44319975a0fe41e842dd8456035a07fc0090b5e10bc30884370fde3a5c16e852d01fd0b760dc8dd10c2210fa0ccc01d030232ec0dc801903320ffc0c4c019080a06220ccc019033239e45f38401007a193a0ccc42b0b5e18446fa8971020e1b04107822b037230f46eb8de701e60df40cc83691a5506660938e7103321f0c3c0401d830206e418c801d05ba0ce40dc81810632007465a42dd8632002400c82dc883313f449a4413886e1fbc74b813526ea3c0c60586c10c3a25c216ecbf915d632d4409915f0a5a1fbc01683ab1d2e112c22e8465266e420483a849f190d00760dc801d06720b721e1c3bb0fdd0b7621784370fea3e2c01a8dd11bf61bf420c401d801206e421784370fde3a5c00e8dd1007a14b41d5844b266e4db200ec1b9085e10dc3fb8fa50fde3a5c20f803d0a5a0eac22593370786303c16e801d18690b7699b8c0f026a48a416e84b0878710bc21b87ef1d2e4cdc3f887e71eda1fb43eb80f325660184241853d03aa1a442cb861d080a4a3c6918d33026a4dd218cc31919750ce684780088633101470c8dd71bce068e21e837d0ce1060621781b9030216bc18c88130fde3a5c19c919d08a6000499b81a30012321c29e86110bee3b2c3848b0f244e0bba19cc405001210ac0dc88130fde1f3474b85af085e18448ce8453078a4cdc1e1813506d2348a18cc181197606e418c8777082631ca18cc40503721ddc00c8c3d031310ac18c4181801206e40c0818910261fbc74b840508a64cdc9394189880a32ea0c0c4c103720ce40c088130fee3e943f687d70fde3a5c2178cb1196604d4914919d08a640340b28001266e12141f18c870dee2c3a0c0c8130fde1f3474b84c51b9e04d42158453201a0f1499b9375090a14446908ddf22d225d40c48180898b204c3f78e97085e46742298005266e10ac40987ef0f1e035c91f820f1dba34c219cc1b91bae204c3fa8f8b06723862260c3c107f6264c27e861d132d12ee1be8c84890f00d402584ee88cf2a547718270887f30dc40987ed0fee1f5c7d292b30a7a10146f08135245205942028de10b5e182430388530472084498f8d251b4628ea20fc1b90fea3e2c6fd841b880a106666b8de0882700641ffce3b17ce00d4215804b1fb6035c66a81190dfa2e4c5f881171ade397419f837d05c209a44bc43c38a220f0c8428aa887a300d403943bf826a04a460843bda44e32ca1ddc48b17b10ce666b8de6837306e46be432f8dda1772160d0fd1e6a12ac86541b9867206e20e2c4db09ce1ce20dccd7703720cbc1608213085e071440990cb0fde048c5c7882b1a1907160e2821318d63bfc21780192196048c5978b951b090716109842f1b0a108c1b790cb093e4bc200dc01b03890ee600d869a873b006c2b6438580364de2072c01b01c90dde00d89d486df006c773436980364282106c01b04190d9e00d907a86c3006c7ca435f80361ac21adc01b23150d5600d86b286a7006c77042718036107a054c01b015100ae00d802a837335dc1a9832f058210bc13d821303720d6c1aa918721961fbc0918f6b214a2e3c2888eff04e10d6e00d835f102610843f78f6b1dfe124c28890b483730d4c19781b9058230841fb835a86bf10bc6e2838d21963434913930886b7361c6358213085e461c86587ef1b023dac701806486ab4604000924c86a70cbc16081b9184235dc6c2908f042610bc6c384c500110c2e7b590fd2676412c24285110d8228d41ce8d14858306e4160832f061620f40368c2486170b04197830b2372362c10982f9085e0edc4098f7321961fbc002833d8f1e3dac825882b21fa43cc8d084ab047a18ca185c42f076e46e46c882231026432c3f781230e0e3f8a160c1b905820cf41858d7a8657127c1958fce86170cbc185835306531bb41944353865e00cc2178ae28583361413d830b065e0b043768d7b065316f4107895e858310bc1948d8b1b42084c865812d05810d468c387ef068720bc3c78394865300cc2178df70652363a1a0c45307890b2600d8611084e3b9c2b082c8867b01b4616430b86160ce60dc806d18410cbe13d8c9a861709ec1854329867a3272185c42f1aee326c6bd830b1ee90c7e19e8d8085a71d341694311847e001487a430b842235e213dc1b9061601b418881b9061601b413d8efd002e1f1c6168d45184e0c7c8ae8c22863f10bc1db8411061f05fc686430b9e1a0c7c2f5830b061e0c7c7828329023208ba194c31f1e0a08bc18f8f211a1a0c2c1878fb304723f6c0b281231e0a083c194842f0f22364a194cf05041e34346c0832901aa44f2194c01b084a3b9c2428f21024600645998e0d089614e48f7431f9e1a0c3c01a831f0dfa01246d28d9d1b42169c1db842f21d6450c686431f9aee35f418790eb063d046600d8fdb08563b9c08c8cd4863f0c2c187831f061e0c9e7d9803500960fe476a431f9a1a360421780191af20c6421580491b4a08541894319a1ee3f6c5c980d7045e16bc3088a95067e07c486743178d7a0bd2189c01108210c467868c2a861f06e4610430b9e1a06e46be8c211b0e36048c387ef17b2) (ReplayFast.packedGroup 6 0xc6403284b68633019418c85230b7601f41ee8565003a053c01d83b7230e49bc3fa8f8b0f1a012460980871a6a4c0c7d9820f20690c66032852300fa0f742b2801d0b7601248448c5a80cb01f41ee8565003a053c01d842f076e0f0c291806522ba021c10783191c321e340b484111a610f1e72284111aad0c661ee805b0b160f1c18c8ad116d10c662d1831902d10f1e311823280cb159426c83c30a46019421783c701724a4c71643c7a6ce39f2032c07d07ba00740a7803b076e1e340248087041e446c2c5865d078e2e6c2a08685230e1fbc20c8ba700ca1484246848f206d02e605c88128787136403e83dd0aca00740a785230a6e1e34191915d078637aa17dc12f05f50f0e02d83dd07f6250c70b812f1a5d0c8e19180491aaa0f0c21e453789b2148c2178e8125263ac2291c07d07ba1594801801c89b301f41ee856521260072253c61b2309120e9138b0f093e05fc858444387a2261a129c7f71f4a1fd47c5825281730edc21787ef21fa169c7b5933b2096085436584a701710b469478c1281731fb43eb87ef0f9a1e3c9599213017104e62f4842f076e04e45d58ba718b60b4471544198092354a197cfa524790c8e0248e7a80bf017c152895a862303cc20c42c98b5a449a02fc6cd06460cb200ec0090372007426c831100be06e400c8cb508420ee4210849315d63d04164852317f10b26575842f086e1fb43eb915f233e00b42348a350196394a14bc4270b5e184414b836f152a0cba02fc5e9059216ec02f42c980121ddc00c8cbf15d62fe4213836f1cc20b2202fc8130fe23db43f687d70fde1f3459b804917f2093c02f42c9966e01b421385af0c222a542ee86ed05910cbe1648e61065d0c4600484430372007426c8cc1090632d421085bb01020c445fc92110a22133c06e4311810232c421784370fde1e3c188915e890716ec2418cc08887136400e84430371148e01c83f707a9110e00c8cbf198208146588cc1047e124c213827115d64b9c643879919661bb40af844309a513362668c368a3b1fbc7b585a102ba45b42308eff066a083c84b44ef86161fba26ccf0d003912ee0048dfb211e310a241c20500910b7616e8c6a87a312ec6ef83811b9d0b7683c8400857f10a41ad416d8b9e16fa045c78f02d9007600482bf003a022c0368cb1057e0b7426c83d1003a022c24181b9085e365c1de448380da0fdc277854f090513be21783b719824a9464342dd803a022c15f8b3719690afe0dc84d907a2007404582dd057e32c45fc82470c3210bc1db88130fde1fb43eb92b3233e14f42348faf0c1a16848938c870e063c2a15fcbf9085e10ec3f785e9076e2e6c57282bf23a50b7616e8cb1085e365c659842f076e3304952927289b300740458cba890708c45219363148d0f4600e808b197d044e2d382190225076e0b48dce8117076c1e8808a841708e47d941db8416076c241808a89ab1b3421b87ef1d2e3dac7a344cd80da3742129c03500963ecc7ed823902ca095c12981928983280419f4483885e10ec24190eb087d120e3f7842f08db0edc8b5443f966e3492105c08b0416107e212806d0827035c2f5822e87a3109400483f71bd24842105c20b0115038602580e084172cdc6fc41db8116002459b880d1be9022e045800883ab0f042ef83b307fa2652089c6cd007a10948fb83d70896144451c895a811706e40ed808b0226082c0ea432d8d9a3f7a105c42f08761fbc21783b70b4e449c15e41d58372022c0ed8c410227044c40987ed0fae4acc29e87ef085e082c1e8820510261fc47b687f71f4a1fbc21783b708261864079806103aa091c6a2832d1e41104e48985a7224e34c21e8c3b7040a37ec30c8e490b4e105c893923f1a49082e40987f11eda0f44079806110261fbc21783b704164a3c8b58d208417204c3f687d72566457c002842f0fde0edc3c78215057e169c13e820a87ff112c99b43d1876e49bc8af800526da204c3f7878f03110f1e9378339a51e3492196c1230ed209d2089c8130fda1f5c95986850fe23db4217919f0fee3e943f787651d2e0edc5b6915f01e611b4235800300c206f494781131a5d076e04581db03710a468f78dc71eb9076e61e8df516c6385c0ed82051e0a386410782250522169c6f3831985d6386a0edcb61085e375c40987ef0fda2e6c7b5878f0fae467c8af846d08d6474c00281db03ae4a3c69583c7242a412c8d084ff0cba387a0ccc37d26b9062611f90f4811706e40c4804910261fc47b687ed0fae1fbc3e6824f003206642f4808b00be35140b285a70fe60af69478c0e80bf011c018831b2566017c3e483c8811718643f787cd188200ec018831b24262b040458efd01d2112c00f864c833308143bb8c4283134d9c61e401d803a01b40c4801d057a066460288130fda1f5c959853d040a2b846824199803a062415e842f0372066416e85af06322ff4211852d020e3f5c113841317f50c6640987ed0fae2c2495942dd840a33020ccc01d0c3e062415e842f0782204c1fd819917f10af615e801901fd0af615e8229040a3c146fd41998fe23db4023803120de066215ec42f1aba1f1a0ccc7ef0fda1f343eb83c9065a0f920c4c01d166232ea0c0c35f08cd03fe21582290116360a00ec181003a066407f8cb5001216bc308897103121b8c15e4189845a041a07fc0190856))) (q (q (ReplayFast.packedGroup 6 0xf74110834118860fdc6358e1925560e340dc92851a6101961ee801d005a017c65a8065059632ea032c05f198210bc21b87ef250a0eec643402d817200b46e88b4300be00245a284111bae0a5c22c8c3300720fdc032445980be133c8954411885e0f7421b87ef105e0db46198411211e06e46ed83c78436495a1b6c3dd107234040dc92851a4100b605c802d00be10bc1ee800906da0f1c14b8df90eae432c84492e70372049421f436d885e0f746fa84370fde20bc1b690890ed606e21b6c42f06da30da032c42107aa0f5c22f852708b100b602f800900ca0a5c723802d03de3102016c42f076e0d0424a881315762af401684ee80cb017c21783dd00ca104484781b9086e1fbc41783231c2e11462679256864708840d291b524ae379c9138d2a80cb10bc03285af0c22108c0838971041e1b048958c3d06d210dc1918c0e80cb10bc1ee81ef187a3104110838d2556019460743199c8e002205cc31900be32c400483dd003a017c208845101710a5e2dd8305052d11462178bf910261fb43eb87e51c9910461fb902a81730f7400e805f085e0edc65d84370fde3a5c8448bf9250a321c24591270b4202e465f8611084614b42ee8451250502e62f480b8878f30dc5a78341052e37e21b6c02f1bed0d06217802f09290cee16581b8864f16bc19d4323947e4c6218cc05f196904f609e8f2085d7058478d42d78dc618aa0ead04f0ea1042e035878281d30ff44a94065a50a06e202fcf0d01d201b403281d501d2017c01d83dd0216109494385111e0a1f1c10791331c2d042e03281d501d20db402f803b07ba0ff462d87c722ba39ec72185a70432460c17589971cfa186c73f405f80da0f7408584251e3e06e459882d71e0a244c1078169085e10dc3f88f6d0fda1fbc7b58e9700be0c8c18c8d2e8647035460d410b966245740b4842f068103a619384250216035c2f5822f064e042c48985eb084a035c025900300320f740dc80e9007604545c48dcf1a760b8487b80950b9a3cac1ed8dc712f6117426d90b2822b0c8c21e410b864e03a40858dd700ca10941ee92870a22045470b410b80ca0c9c1ee80e91dde400c0dc84051bae2b4c0858de6864f07540748df486331d9487c91d881d30db40ea806501d20c642128413084a10bc1ee92870a220c9c80181b9086e1fbc74b8f6b078e083c7bf815b1b9e017c6ed43c78fde3dac7678dda864f0f7480181b910261fbc7b5933b0a4a310218cc31907ba0c9a18ccdd107ba0ff40fb83b3186e07745cd8a19142614f43168729142903a61b681d500ca10bc1ee8405078e123480181b9086e1fb43fb8fa50822373c09a8319009643dc04a8fb302ca328c0c980e90bf10c662f48318882310bc1ee806503aa0db41e3848d200606e42088436891b16ec182840508560f7494390930372469c0a1848d168a30cc8c185391bb9123621784370fea3e2c3f785bb060a0edc24681dd2306042c6f68b4d0a71123655e8c0f224e168468b4419879e130a1e3c405085610bc1ee91a7029e050c0dc84370fda0f1c2088dcf1a6a035c10780d4882310ac19143c787ba07dc1fe8dd107ba06e46f08c3706fa07745078a191a22284a1e1c42500760f6c148844b0b6a12c4242827085030a046a04341850237e2105c539250d07560ea8b37068207541ee842b1e3e06e420291b11bae379c91f8d2b04161e621a0c1d506822cda1b6c06500110d060ea842b236210bc21b87ed080a0d041b68dcf247e3c8c690436d8bd210ac78f83dd098a09ea1a0d1b1085e10dc3f6840506820c646e7434188563c7c1ee827b085e10dc191cf1b01ae048c1078252863346c42158ddd01ae046410780d51a410b4637d871883ab01f421783dd03aa007418c82d10ece30f2168c31900fa0f740ea801d05a24a6c63a431980fa0f740ea801d05a210bc21b87ef0f9a0c8c03e83dd003a10bc21b8edf18810756168806507ba0c640ea8e168633053c168806507820f741fe831922ba07544a18deb025e4a1469743238a320d0218cc04905a3424c18c807d07ba0b4400e431980fa0f74849801d037210bc21b87ef1dbe469c0a18e97205d0b4694d8c3c81fb10ac59b406580fa0f742b2801d01fa0c1416880650c323c7c20b813885a301f41ee8565003a053c16891a700910b4607e807d07ba159400e9003212637e20c0c3b903021bcc2a590fa81fb01f41ee8565003a422403e83dd0aca007403280fd1e3e105c12781570c3204e654a817281fb04e401d807d07ba159400e814f0a462e442dd806501fa0b440248c4685a310bc949814f00762dfc70e817701f503f609c8523085e0edc21c87ef01fa16ec2d3912700920b4207ec13901fa019209cc0650a46159409c41fd89163e9a0f8cf6b1ff23f6432141e98d9a42dc99e40fd8bd2159405c4087893a09c2032c07d07ba159400e808700ca3c7c2158e2280cb021c032807d07ba159400e814f01fa42446cc40fd80fa0f742b2801d1e3e148c043842b0f1a0c8a043c1e900fa0f742b2801d010e16ec032842f076e386407e8b37188503f601d814f1e3e1054801915d18be0f1c07e886312ea0db40fe41e9810e16ec032807d07ba159400e814f0076148c5c8804918be2ecc98190f703e207a478b408780fa0f742b2801d029e00ec18c915d010e083c1e18b3d0b46170c36681688787) (ReplayFast.packedGroup 6 0x5fc91384f305a232ca03ccbf90a4a32c202ec09300be00b40008cbf10261fbc5758ae7085e0edc59b806d196a32c401c805d005a017c0368cb1003a000465f88130fde3dac74b842f206232cc939846d197d01761858cba803b017c016800110261fb43eb87ef085e0f740dc908917f2467c2348cbf085e0edc7268cbb250a45ac6434001803a00b402f8000803b00b402f801d002a10bc660853f230e1fd4418820500f1000600083071975007602f802d000232ec00e83071981007600a802d00be42248c18bf88003017c01680150126000402d8aeb15ce15941ee929b196a108c1054001802a10bc1ee802d00be2fe484481b9086e1fdc7d287f51f161fbc0498aeb15ce15941db806d1962007405c8cc3000232d4211805d06d2321a000c383002a10bc21b87f71f4a1fb43eb87f50ff61fbc3e680eb0ad615a438d83c9078a12b4000920708ee0f8a075c42f086e1fb43eb87ef0f9a0f940008f7881730054016805f009610bc1ee9089037210dc3f687d70fde024c2d78aeb15ce15941db86130e06181c29e89d707ca00048ce8cb500ba04ec643401d80da32c42d780b907060df46618cb30c260c9c3818239039e095c107801c817301b4658825b0472276c0b2817f0b3e0652049c02d002a017c2178cc10a7e460c8c38bf90fea20c40368079a64632c202ec4231d2e449c99b85a1089641d48828a2c805b00b400a9183103e048c02e812d00f20f745e281b9005e260c8fa912506d901e65c78d3080bb00b401780151306207c13c812307ba460c02e8839037201e489283071bad01e6016845907ba00b400a802f1306207c13c91830246017441c9125037101761ee8e191bba2dd441c81b909ee05dc8a58093071e0e8478b402d805a02e402e9125005a02e402e80f50b5e185454a824f00f2005421784370fde1f347c184cd01d620bc1ee81b924ae083c14c40b9805a01e400a842f086e1fbc4179181000201fc5f480b881eb00b403c842f086e1fbc41783dd1b3203d402e9125078e06e207ac02d1b3220cc00a4079805a005425b849300f2366421380f506de017203cc42f076e204c10d85a70fde1fb47b987b31ed61e3c41587d7000a000479a85c123420f941f186a70a2e144c13e868500f103d600a842f0a7e461c3f687d707c211a4726820480bb01b4621402d80ba03d40168c33002a10bc21b87ef0f9a3e0c6e884231d2e20bc5a285bb060a0f7484481b922fa495c00082172302373c6ee92270a7234841ff8a2c805b017440987ef105e1e3c07a842f07ba1dac109839503723dd4865812d005a108c0ab83690289055e8448c42828b422460740f580ba017c21783b701ea376c40987ef1ed6133c16040f580ba10bc1db83dd10261fbc417876b0426419c0dc90cb000a04dc096833d1a5e4964620405d802a0f7407a805d1866375c18390891bba06e48c391810fde0004417807f25ce0dea02ec42f07ba204c1098f7312be432c3f7800502461e3c76e8145187a2e3c844805d1a55051618384271bf6118477f8493073a134a07ac05f085e133c7ba80f51866375c6ed8dd110261fbc41586571a4103d602f84cf085e204c7b990cb0fde00144178f6b0f1e03d470b8f35234220ac8798323061a0d6431940f5885e005402f84cf1ee6204c3f687d700020f8c23480f50462159414d862d12d103d602f8231099e00542b2862712d102e6091806d171e303a02ec125037100b69428d24803b184c8fe40158012017c00a842f005a0f7400e80b900ba00c4575824f02ae05dc96b914d06c6091400b8f17233a32ec0a980fa80bb02e401683dd002a007402f842f076e449466085ad00ba32ec21b87ef0f66449c242905f190d017602e805b059633841fd92d7132e098c1fa896081730054016805f1ae9017630f84f71335005600a802d049e20f402e8033058d0176004802d002a01b441e8c410c3e0f041ee8232802b005441c802d002a02e421784370fde20bc07a800900da310402e90790a5a108c25d84b72046083c92b40f5802a00b400480b9085e10dc3f7882f034a061c00c8145186a0174621824701ea2af41378331041e2a5c6074145885e10dc3f7882f07ee31ac07ac3c7096d02e612788390999027e9428c0e802b02e4016824f06ca0f740dc8009085e0edc1658145008e00bc89591f5041e3c0410d8173086e340409b87ef0fda1fc418d87d704da3db407a80ef241a467c7d585430d0a06f4235847903c21e143c3809f1e7e1ff400a828d0a3e06cc10087b3091212ac334874682e72d8c70b861f0a5a108c884898f1d761c8a0a2c06d187a449462184370fde4a142d69127181d02e6004802d16a2093c1b283dd0372017c266912b041e0fd46fc861f03d60e6c1398277048a442475d40ad83ce07b417440658c32091c15c8172805b017c0328cb1017201940168033085e02b48ce8dd6815b0f741948dcf015a04c4095845703710196016806500be05149b38bf8828b0f74844801c8173012401640658daa00b6032802d00be32c2016c065005a377403281ef017230cc6eb91f506d902e60f780b900ca10bc1db80091bae423c6ed85a31f32373c1c684371a421fbc0a2870683df02e403283dd03de30cc41c833a83df0c6405ccdd100cb019401680b906a237ea05cc065005a0d4400480b91c4607bc25d40b9885e)) (q (ReplayFast.packedGroup 6 0xaba028c5bb060a014206bd16503710146033826f1ccd00d637080f10252323a016c067005a00d42158119060e3c6c7ed814f02ca37fc6bf8e0b1a52111c87f8df2806b0c1c0288035005a035c5b28e0a81af00b40368dd480a300b465c4035806a00b46f985c7053500d601680671bfd00b6025806d00ce16ec182802d0856046401a8f1b01ae3f6c7d990f7020e0dbc0a7822b047209240e1827b1ba6349c3cc8de2805b0c1c0fa806700a2081c036802d0416422418f92dd1a5609667e591e2841732ec643848b2112326c14e843c805b01b492c802d063e4b744338a36805b496465d8c9b087a1fd43fb8f8b1f4a489c65982110059081e18385bb060a081c14d8df4840f4224103820b046f370421e420b8b760c1414d8cb4840f16ec182829b1af507d60338051196e07d46f88771060e38020facb550b760c142d790751e3a423c10981f51a4e16bc83a84850072012c700812d01061d6c7759089040e06e41058e0883eb16bc83a84850072108c5aa85bb060a496412c818b0372380411b83aa80a301b46e98cb100a2111c183806d1ba200cc69082c11bad014603685af24b209640288d771bae4b746e841c3a61a0cfc27281c303ea0b6c8e484db036e00ac05789ba820f3ecc12490f70b5e184454a9109020d0b06245812d22190a6e01c829a81e303c437042a999e61a4c67c4299944206da028c0510846226c14c9074853b1fbc0948fd085370fcc1f4864e85334adc1f983e909410a5e211818b256d0a361be931c84f31444864426b9ba608446f14269996e085c6f14233825e08ca103c4230b5e184c38181cf040e0eaa119c48b08a6443413c84b0819b16bc066827083cb0ddc0fa4107809600dc1344067820e019c0b9c24f012e03fa083c17300ce16bc30a81e525fe09ac113810700020a3414b87591e1e00041198f831be50a5e6f98d7f2366382a146c06703ca16bc30a92ff04d6093c04b813883cb0794033827d8c2a091c0bf849f223a214c93e4259884e09620f2c0011a520c1c13e8163000237944f280670c2a091c88e879f03c909f6033830704d6093c04b86150b5e04e20f2c2e113bd025e0f2809684f31ffc001852e83e704bc6484067800237541838067080a10ac13c823304d600042d7835304e21214849802303e630ec8878df283e710146f2842b0c2216bc29689711b8e07cc0c0847305520a7459c8ac902060ea4079837d126109e6183803704d618442d78a95009643dc5c9910904d30d84260406780ce05ca12cc49906dd019e033830704d1019e12c8067060e08ca033cb650002019c61d427784f23a32033c02f0002129403382770c2216bc833875b1dd637cc21189711d1a41d4360844b090a12ba134c23304d6000484782691c52423409681331a7249646c6426984d6423c134427986be450213bc52d1be509ce1dc846684df108c139426b80ce08ca100cbe922c23432033c20100ce079421183dd04d609bc139d2870c2a16bc54a853884df01b4135426d845a07be21185af203217842f2861303dd09ae100825880cf16ec033820104b200048928df30002435c6bf425980023752119c0011c1508061008008840f09ac2ee42018b76019c12c80010b76019c100826d0426108c03e824f0b5e08cc2f085dd045a1b8c8448e0b084613f4335826f040e36fa137c04b0416384a136c5bb00ce09a600082131c164bb40008df284b300041099059187508ce21185af06de24f454a9104805b0df40169228841704cc92b875d0eb63e2c80583832099080600486130b76019c00082010426082c70586130466384a11bc44b23f108ce2d79075090a184c844842309fa2f1c3498a5f0baa28b42258eed026635fa100c0010426416461d90890401082e1ee842304161754943420b8426093c00081bd040707dc4a742019c26382c6f98d7f236604cc1c1875d0eb63e2c805819502ca026411c821304b107b6051802a83cf077409a837d046d062e250827080cf019c0008e0e82af1094209406783ce019c0ab822902e5055e000815703d903a67618dce80cf05cc202842b212616bc00083dd031607dc0de80e9250e019c3098703039d019e6f283af038a28142ea85db1422019c11941c584023792074c00102e6062c0de81f707ba03a20c5c40508560dbc849803b0b5e012c06b8fb3090e3f6c87b83610492082c0c58613152a0cfc0fa826905b607120c5c42b247e10147d98249047200ec0258361000237948498bc70466062c10142338b5e2a5429c81f28317101484983af085613f406b85d70316110c2ce8dbe84170f741fc42039c6a359c3cc8db884030f4437f8d8c83e710ac8f78aa90cea07be1af86f2837b06f461d41e783ce083c00081571c1e07b61278001012e03fc65c41e78002383c0008173080a37941088dd483c343fc64b41bd9c4237520d2c2111c5105ce0008cb882af07cc7828cf515c21a3414c41458eca20bc096820281eb303c0968f4481d7084c03740b9870a18ba049c213171901e603c8dea810f08748854079842e432a02fc46321a501762d786130c0d00b60b2914904b10076249808c802b16cc043400180be00b402e8bf9002a0004409801d0fda1f5c217919f08d24a6c65a8b9b0a7a460c66087f50ff61fbc74b856507ba01e46ca8cba80f332fc03c8247094e330c56f8c87093e) (q (ReplayFast.packedGroup 6 0xd6419643578566101c7b943138626378a1a9c12f06ad0d060168d84867f0fc43cb852723ee109432483b904c90a0661b8341067e0d9414089411bf10a068ae878d08620d4c1404365868210c419f836506d234348ae8d9116620d3c6d24369840a10c4252915d1a262cc41b6848b06d239a46f588410b5a0b840b282ed10e640947b1436d9a8212a46aa436988620034937436586ca081404792e91cd10d968ae8431086e1fbc7b583b11bc10d6617089e086af086419443539bc20d3e10c8312867f0cfc65a41c38c3215440e1860c867f30dc1a0834f067e0d021a7c0011be210c47b88d011af61bac6924341800237ec41f8df0851704d4145417b8fee3e943f787651d2e04a499b921b0326112c0bd433f88624592126c21d043e33d20e4c04b085643dc7d98f1b049a328c2fc81c901510cf6057802a8677086c7cc840f05650ca6366828a864f3ba4763885a864700ac32581b6863f0004700431b8c5a00b4315428f843a1c14041428b851e0a2c207923086331464915430d872e0e2c15a430b8842303451a4309876e122c3d787ff03f90c0e22980fe84ab3be412a400d800e0032180c001198d02ce1be80b30472350c0b287c085ff06e40988e3e85fb4c345d042d18002381a163c001196d0b160008df0858738848e941e994ba0a940f442c18ce63f7215dc79106250ace09b91be856309c428483ee847b18e466f4173868a05ca11dc12d1f2503be12b8061047a08ec07782c2855f1e5c8fb8b970a063f82136c2210f390236136808d0efd0a9e0008dd2853f0d8c78b429d84b63c5a14dc383052308fc10983432011043610b810c851338fc62b827d82623c0213dc22703fd09e621888ea84ef00b46fd40f580fa03d20f1c07d03c507fe1ab81fe84cb1a3c132425b854e096a0ffc15f03fd09ce01683ea81a7169c069426d87e20f4a12dc2b10565081e553829e819f0fcc06741f3837236aa0f7c1771f85066e0cd8dcf0426334a0cdc211042e331a0c5d1eb136906060bf832a82e703646f24141931625fc18089a881ff00cc7ab40cd9bca4a840f98cf0818b0c244e885d91395019e7d28f8680bb017451e814114d20c0c536405d86ea0bf451e402d80ba019c0168dfe80a324dc162402d80a2062c028840500ba031401681bd03ee014421590a9019a34a46f2831705c22542066c051085648fa062c17300a101761838051080a0144016806700ba30e406286111c02378c5aa85bb060a10ac2d7836f01fe121413583690772126c6938f091552060431b82071be200c417f40c580ce017401680511872378c2dd830501fe374c0fb826b1c420a24704861312ad0176028818b00a216ec18280cd08560da4854802d24020c5c02e83af018a311461e8c35181e30cc364837f05c208445368a310bae29aa062c5bb060a0174028842b21520da418b9201261a033424d83b904b6031401e852903dd031602892010b760c1402e85af08560ee48548369019a00b418b825b0336031202ed30d00a210ac854849b077216bc309870300ba181c29485570521096e107825b1c4209b46bc82891b1109b61e88fbe84b70ebc6e78d771a420f441708978831710ac8548057031508a61be8fbe819b10ac2d78271077218541148a950199023e114808e840f16bc308852d152a09b202ec61300b9033606680c4833702ac2fe8d4309ca0d3a0c5c5510bee138c1f740c58bc23d44988405d80a210ac854802d0b5e1c0c02e855704e61b74554866d0e62135c1a7408f8076050c0474051860e00b40c5805100ce37fc0628df31a5a00246ea8cb9040e30ea062c05103163754705802d1876031465c418b84b601447058cb9005a30ec0178b5d0b76066c2d7822704ee37cc21190270ae2062c3608d29025a122c810427780a2382c65c9125253235fa12dc0511972382c6f2813704ee09e46f98051197200b461d802f1baa01fc3ae8f8b00ce37fc6968de5043a06f415d8e130c2607dc2118b5d0b76066c2d78473045a17840c5825b1a5109e60288e0b158a32e213bc05100ce20fc6ff426f8eb6402c2a4426d884609dc2ee425b85c208b47958a028457100c4a94051860e00b40288067187220fc619822b186e2fe461e84230b5e0d4c607812d087a1fbc4179236845700b40288067187220fc61e8bf916ca30ca028c051197608ac433900e84570144033820b907e38020fac7ef020f20bc8f1405180ce014465b8aeb0b760c142d7933f020e32c450d8239268232d42118d2d20ea14e41a983b91c42121417b91d3193610f43f787f5007e3a3474b8f8b04da112c12b825b02a212bc10783751edd041e0fa8423268232d2028c20b00ce01441158df116aa00bc2dd83050a7209bc2d7842306a6349c0968611020d09be1058423005a4a1a115c06716ca374a028c20b005e019c11580671be216ec182802d00a21594137422b805e185497c91251c1206e48b081330eb620bc84d8eeb0fde314c13c82271bc5082e41f802f087a1fbc4178f011a02048c8338b8f1a41081e5b58a1a84033f2c10041f58c2a091c1b78d4309ce44720e1c4e907dd04e6096848b0e6d046694c81b880a316bc30a82470c160ae457085bb060a019c02881390aa606e48b081330eb63bac08392f90e1639b405682e9023238fc13e86c92632353a08cc22723fd041e83a8971090a) (ReplayFast.packedGroup 6 0x1fbc4178f010fe21f9c017843105fa0b747348427056606e417f81ff024a03cc37686211a9e39b4048844b25b50b760008d651cd50a266fd800105fa100c5cb91e105ba09ee213849304e216c42848d4300be0a020f5ccb51bea000417e830f03d639ac0dc8431010239a430f81ff800200bc21b8f730fde083c41781ff051107ae65a8df5061e07ac6d3884101e605940bf8f491aad07ae65a8df50626000417e861f04f610c401781eb1ee5083602b820d08de15dc8f0431385ba32d2187c001005e0aca16ed2470cee3f02159d201053a4b5c3b18e3f04722a146a7429d82b20e6c27b914a844b001c112831f058e0b7416880011e7a492a112c007012e0894768930d09262a3414e85148563085c58e8dea853b45141ae428189260a02149c5b109264c3402b8a1b108214241f7828188de137c1b382678dce132a130cb1d07250946249842109be132c86e8efe844b089465d8e170846005470c9201005e10c46c0807b06f60642112c225048700bc496422599fe02049008ca6822f1fbc4178f6b1e02048c08b41ef8082459a08bc42108c23bfc76c84d2800f001c08b8c3282f710240b54117822e001c153416b8252122c10c832c822f001c6e88007022e05ac016814b884a3c140a5822e82d7480408b802d00ae4c3404b88411726059483090cf02d600fc149843d094a1fbc417817b03c63c020bdcc9d02f6322208bc11701770fc405d416b9f722aac6e7882f1d2e3c0464481fd199905164208a1b00ae136c26f82b0828304d40978d0c822f015c42081170c4e266c26f80c4822f210402b930d094a025c082c13f09ca03160d483ee801b440c0154007801a001c02740ad97f62fd41a78c068113045c63f404f800230e2003c00d0502001c7828425007a414410782250112076409183291881001e41f8281001a4ba404b8c43020a480498684a50862013c09d8a8f015a122c00340ad9a1a020460d4007a61a10c402780ad18360314003843a809f04f4252813f044e0d74027848525c6112c36082508277301c0408bf6820b480425289e3261a04146048c1d18aa122c1598c7f06ba112c98a8eec820b12944f1930d0862041400880810275004660d848b0021041621884a503dd00462528c071bd6306c07a85ad042e0b8400881048277308c1a78d0c822f0d3c60e40078fde001c0a24103805a310a073c7ef1ed61fb48bc80d99e46306a06bc16b01ce14c484040c588761fbc4178be9181d02b621891a9000e01ea04ed187147e07f2006c281094a02b406b800d1e0a109401e833d20a2089450d884101120fc41318261022e0d640a081da801b0a0405680d7012e027406b800d2402489c0408d0d230e1fbc4178d011935003606b9227012e48049868431018a03648b2843101b2325c21b87ef0b5a003489340d99a1a4a0465540c5894a089c1ae813f0896121488292e30d82090c8c3409d813a02042d18431094a210490084370fda03140918b8f13c503160b28f19061d02769008057261a129401f813b02c6278c04e83f116262e5c8f08deb0aaa11c4237884105da139426f84e9219e439c0158103016208d406c80c507461bd2081c3d507b2105c2ba85731ca61afc1c886f4813b1294900813b02c600fc02b85e910820594081802b013a099c6f5829d1956343410b8314853b10c48b284371042325a133c4a513c64c3421881ef86ba04fc22584851c19040e01f8057261a009429a840d07de139406183cd04e214340f780250306040c79941ef854206da061c0c30a563b2441d413f884600541ae8267228104ee02b813b02fe0dec6a18645220504f622e859881af04f41029003027a025c09f80d7062608141db85a308624b5c12281ef05390c4e09e8097027e035c10283b70b4610c40bb8095003e4ac414ed143190d04f604b813f01ae10c414e8f05084a083c112813d0372037426a863c827b025c06b813d027d0a76040813d037104fe09f829d040a16b496b82390816002214ec0d7027e0814801829d040a17a425283130846187c2968177012a4b5c884801506c6005c12283ab1d1e0d9420e917312e2097c80a8e2709f20dde07b83a486cb05dc2e584f309f21c32189c205076e10c42d692d7048a07bc8a18c9683df05dc04a801f2212127c587938310a6191c0f7429d840a01ac189861f0a5a089c8b9898f260a4c5c14e4313840a2c141cd826982ee4b5c1b18245259d04fe06b8cb720a2381206bc431027e035a111c0011a4d04fe000807d086204fc13485c8827f10c494080011a4e04fc5c7413d886232dc782813d00d6083c1898d26815b0a041b280ad06ee088c6c380f31982109401e80891082048c76d4357824604a45c78c9884470d941bf8ee5005e088c6cd92270401088e111835686ff0dfc711905119810cf65cb8057084a00f48fb808921ce0cf21bfcee51b0d0dee0bf8b0f244e43646a14377815a0b421b7c44b062300fc94186250a5a1002056c83f0502091c0168365094a025c0dc836f058e10946a28b93015a100494391f71d7a3f842da860f09ce09c2056cd45048e186415c8185015a09d46a38f150621043e07981930ef61df43b28f6d222a043a1b7c3650372091c1b6c02f22c604cc1b4c7590eb63db480580f307be414c0c94365a24a48041684359884a0d7c2638f2f23dd0ace11182b2865b))))) (q (q (q (ReplayFast.packedGroup 6 0x460648035186a00440688045006a001c04b878d187a022460780e71886053c1e0812f107e01941fe85df076627a2073c431014a083c0738436811308cc60d401181a2011401a80070112004425f804481130fb45fd4011800e00d402280d10022300c9198c74802344949009307015a022441e801081a301144a08007008a00d425f80d118062fec1198bf481a300b407a8fff259a31da03dcc0900661b8463b4045986600d601a80070092011403d82bf006a000404b80d11702030a068c04500f60afc04b930d018705740b6916c80f700d403d8045000e00b4000809725ce030c66381b904b234da061c493084e09c42d8930d1082015c0d4805f05020fba03dc045006a001c9658dcf084e00b482292850896484c78787f1230e333c69f812b1eb1013e94781410dc1011601a81191bad010e38186170c0d00d601a8f0d006a001c04b8043008a013c03d802d25ce00047038431044607d421b407b858e013e1e0930d0262083430f8db3009e4c34106802d084e124c13885b1002a4b9c02f859905ca194410785cf214603440918ec71dea3dd42188ded1eea10c47db8d30809f109c00a92e705ea32cc8008c86808b124c213802d008a06e472681fb09ee4b5c8848e8f099609146498ebe808b0f0498692010262083430f8db319364c34213849304e216c400a802d25ce017c2cc82e50ca2083c2e790a301a2048c7638ef51eea10c40c7404380f6000401a800725ce010c0278ceb1ac2049402280c31d31013e000883d196d010e01a92e700f6001c0218cbf008a20fc7114045886210dc3f781071a5d010e04b800700f6015c98683c1107a02046608247028e4cd46a180ab0c020ecc0b2855b05d20adc003803107921f543a987d120160f0407992190806013c0cb80450086298c5808afd0481030e12380c280f700d400380c900f63612064c4931c9a05dc90084f7262e054c96b9109229a037c0d58e8f002e0734064407b907a326a033c02d198100d6003800100ce00d4016883f1d2235140b28001107e00b4892817f037243fc6b0403580ce00d400380970002043c03d915d01e22cc46f58e9926b6211c6b0407b821e01ec8ae805720c200c459884f10dc1043e5988e1680cf00d40038097021e3bf40298017003e35140b2883f000244940c2817f0372082c02780671abe169c8ae816b1c95019e5c982470c320ae415a8ebb04ea351c16682e306ea06e41d680668183169c0b540678182031c091844b00ce065209dc52b053207b2087c13b006a001c087915d038603c601880f08387070c69881c300621b8409481411b35070e1da926f0952348a087c03522ba000470c85a3230e076c70087ef021e015c50d878f20c208e410482e11a5504ee04b803500f7453400b92d7048a05dc78f814f082a03ec98b829e806b01ec00380350276449412381c3000e01ec01a813b005a44940f08247107a0f046a1817f03a2426c96e820683c3091c0a381c386da06e209dc02d107a385a01ac00700f60004123802d224a04ec01a8ceb1956350c0b2817f03c100d609d80350002070c0278ce8838704ec01a82471a860f04055802d085a100c0c8d1e109be13948f385f5150500d60a380010062449401a81b8828f091c02b81c31a8504ee0008247005a00c467e8ce700ae350c0e1831919f504669a0800680f7001c09d807b028e046497480310401063e6868d9b02b30b8410b885a828f0e7c0009201250a3ffc0968d6280f738640a384310062360403d818f244e06420a3c0012402380209dc007197604ec1cf8cad006205161ab86e08277000409d920119d904ee28d8006809f3ddc7784007809e3744003804f054e3b4404b813b011b4c34046413b80ae124c5468a1b0a120fbc2308eff0a0a09444204007809e001c6eb409182b24aea027c091009e30da098c0ab080609ec8f04079841a36ca027c09100f2013a08dc2051871043e10c816880f301e400380911e1a30f203cc83f00f104267748ec702190236046842109262a348a2829280f3025c0488007187a0424165811b08c201e4986835c80f3043c63f8ad5183630b42188125163a01e208dc461156e0d746034109892616ec77f8ed10211045e09d8c08821f051c16040918122001c0878f0d063d043e0488007021e3c346fa410f867a0fc450d8f0504c610940a2899a814b00ec7d64091812207fc052802d0cee403a052c091048e07fc000802d000e025c892810f0372029474880c3026204946f583311ac1030e01781ee814b091c0dc802f014a05fc24f809b003e010408d83df0246430a052c117081206e4000822508420ee412182610246049458c803f18d6118477f80c3014a1002130c165051206e2121c49308420ee4000802d01363ed400f801700aa3d0479e83d507b63f04200913f0b06394c3ae860d08923e0426e830a844b06e4000802f089e07be1b48f00822f06e4017811702fe07bc04d4117844a307c2d08493022d02960528e52844b00042278c70821f025c003809103fe44941238d43044a0594986802d02fe090c2038341021e0984144c0f30a01043e01781d1021e35c2121d30d005a090c01782b11ee5090e0e88c70844b090c0ff4117822e10e20ffc091107e0b1a0f5c461084212640a383310d6902460038097044a32d46fa81eb051200047358e67230e) (ReplayFast.packedGroup 6 0x160088305188200d4046802d0126003c003824f009e00d4002930d027e489c8828045041e4b8c16b89d8808b2fe479290ca800b003c0038045012600b450d82390009011612780eb17f10016027800f000e093c0478045000a31dc7778a8a812732f401a408f808a3dcc601404f8862310a022c00f000e093c21c934b0fde03a4417925117f100d60078c368023013c9008035008a015c0078007011e3e44008408fa402004401e842500ae4c34182824f01170fc43cb8b9723c247dc09e8e530aaa439c2b9849d06be00ac13880af01621aec032cf7f045e0d240768d4309be2a0a027c04500ae00d40078007009e3e44030c24f099e08c47108202809f003c0038a1b006a011411c8057049e2fc43e98ca307e2189c030895703ba013a030cd09252e3aca027cd03005e28aa022c045240200d46ec930d001e001c0278e2100a2474c6c0404f806a01140078007009e3764710802d240210f43f88f6d00c203cc6c3404f801e001c11f8035001e001c0228dd91c420c1421884a5261a04fc1ae8485220a112c8c3934b0fde083c74b8f7f25c6048c8144045860a00d4022800f000e286c11c802d087a1fd47c58cbd1c42095c1098cc0808b02340078007086201140498cba808b00b402b930d001e001c12784a5020a025201ac00f005237e40078007240235ec0168dfb086210dc3fa8f8b083500a60078007087a1fbc417905b196900461618d84801f013c022800f22ba000401a8045002200a403240358052067401a404f833a00a6000804f005230e2027c04f0052040a027c04f1e1a013c202808f009e00a4947809b18a2306421e808b0fdd026e0478029240210f43fa8f8b0fde013c947809b1822335c686409b88620ed4164408f809e1014007404f805a00a40278c090022084c0168029009e28dc604404f80522fe41a88010805300a4027407b80f20b1a027c04f00cf00040168e06809f16ec182804f00ce4c3406182be80cf01e40338029806a10c42688511009e00c48cd844b00f616ec014820f106d00a68c387f510623e2c3f780310862466c01484d080f700d4027808f26c201ea047c03500f2023c1088cb280530ed4014404f80f200b404d804f26820272027c09b080a0e7c01a804f049e219a04dc09b009e00d401682111bd9026e01a804f073e08446f3404f80f200b4047804f013602762028cfe8137026c027808f00f200c401684050139026e027808f00f200c40168b3f0b49013e016809b011e013c6e28e5f00f233fc01a83b501e602ac2038409013e049c0cc82e117621dea055c0f3005a10dc3fb8fa50332027e9478d72809f026c047802d006201e404e804f251e1b840a081291a99013e0278d9a813b0514656409b811e01e404e80310135027603c802d212633fa04dd093005a336c370812f250a3262047c03500f700c42dd83b50862461c268919b0fde1fd47c588310053198c2d6802908821eca014c78f047e26b499182570ad200a203cc0350426403a014c0290b521ecc2f885ef0d5613fc82040298d061a142f94011801e011401a8007012e004416c83c1261a01e40984011806a00440038045001e00a41e0842d00f6011400383c100ae091c04d814708060644055407b8192489c08b8033151e1b82014d22700522a3c5fb8c0302522fd2014c02d00f600a48f48c02805310c40688d0d24422fd2008c00f008a4574900800f008a00d40038011005200b411386ed260e10e400087ef01c62ffa014c00117fe48cc6334011800231945ff845306e2027a007c01125ce003a008c00f1e1a011401a8007002200b4000802900cb2ffc41e8c668053091c0168d43028e0594014806517ea301460382e10b4e146410c8f6117321702032c065232e20f43ae87550212306a014d09917f50046000800f0022011401a80070782025c0148c23189a3154040808f1bd500a6000800f0022011401a8007012e00a40dc930725862ffa014c3c1011e045c0329197105e1fbc41e8028811f015c9868493084e04c4138820d0c3e16c402f859905ca0d9c42085cf050247841f7857f0aaa19fc14a90ce8053461c63f400f806a30f40078045005202260bf8d44805300a40078045006a00040ec808f25d231a42548c668053011401a80070052300c044802d015902266018c5104f231da014c011006a001c0148c2317f600cc3a086e08053003c0088035000e308409a80011ffe4ba45ff400f808a00d400780290002319460c8c5105c22cc44208a1b18ea0bb410c897f04c62572014c00f006a00440228007000202240ec8b31005220fc0dc8c6701823052014c029013a30742548c1a813b02740608c7e813b122c00083b5086246a463380d905c216b442087790ffe0b4c0b284b9032900a66168c2f013a3432007c011008a00d4003800f005a00a4064cc03015b20f463a4029800e00d40228011001e00a40168089015a2fd441e8c1a815b03245fd80ad02f6301a064c033232e20f48be875d0eaa37ac7748ec702b100a60168bf7107a30b2007c089000203246288c191806319463b8033232e015c1708029150a1d540078239214d032606480e717ea488c60e40e781a2302462a8033232e0b8410b917d0eba0c9c3aa40d1876a43c2064cbf7185e308c0538d0c811302246288c2b024e3062044c141077e308a032c12b181d)) (q (ReplayFast.packedGroup 6 0x3e2188061001e00d40378045006645f46eb4045801e0064016800503920112037c035001e10c4786804500323dd421b820f0fde038c376806e80c3003c0304007800e09dc00cc005166e00640038df8803301ec03c8019006a08840038005087a1fbc41791b524ae10fc9738df480f72cdc0024035801e00d200cc00f0092003c00c801300f601e4045800502b613ac1078035087a001c00290eb1a4a04a4129408b800e069c0458de080f30014844807881171b341454087a2ba05a203dc0071be90066786801880f3001c6bd4035800e374200cc00f0092004e65a8007802600640078007006a01f4016843d0fde20bc2284019800e00b400280192112361201ac001000e0064002800f005a111c0ab8cea80270064003802d000a004c0008019006a001a030c005211235da00cc005088e0062022c00f196100660228005211206e403c826d063e011403c8221000200148448019000e10f43f78f6b16aa018203cc00f054d011602282c7000a42240dc8425022a0012032c17f050613b2030c42106b63d042d087cf145d0116002800f000e00b40ab800f0601004e79480131c2d00d60168e04805306bc0f6400780520b440008431000e00d4014800f1e1a01142dd830516aa475a022c005211206e46e98cb7010e378a01ac00f000e0a1401480071c0a3bfc28880dd043632da014c00521ca001a009c4210db5001e003831f00020014014806d0392001c002801300da38c484481b9046e33b2014c0010026001c002806d211206e47188e9904da33b47828f21041e048c19485eb1c9d004e00080290862001c002806d211206e401a8013008900d60028035009f01b40e44045800a42240dc8cc70346334a01ac007000a01b40148431211206e4022819b255600d2022c00500da00a43c14035800a42240dc8cc719a6365c67540298002001c002802900da10c484481b908761fbc417876b1ba500a60038005007200a437e8cb6805310c4002806d00523c840a48dd31c0a349c21e848b006900a6218800500da331c675843d0fde1fd47b5878f106200a40278ce880530f042b2808c8027066c955400f80da0012003c447000b00140078029186d00160098007000a286c11c843d0fde20bc3c780d2807b08e41474007800e004e00080291871001e01e802917f24c3402b8005001e001c4978013008a3d048f78511268d011602b914d00523084009843d0fde3dac74b8057125e10941dc930d251e00a4002800f000e4cec61e8045181d004e0028013057e147421e40138052004c63b800f000e0014027d1870fea20c43f78f6b0862085499d823f264615a49a54013887a1fbc7b58e9700ae45340148005001e001c99d851123de112c027848b266e004c617404f80520af2009c431002500f63568029000a16ec01e884d055e301201ecb970a7a00a4002803d1812286c11c925e807b00a40078007000a1e5c288803d00f631ea01ed1e100ae24bc3cb803d224647dc1328425093a09c435d835f172e00140078007049e16ec2aa857321ce019489d40298052003c003804f000a16ec030404f809e01e4007800703ba00a412781f70455013e02780050b76003c003824f1c4a013c0b08f20809f003c003824f000a16ec085808b00f2003c0038029011e013c0078007000a10f43f78e971ed607a46bc408f8052003c003804f05f2109401e815b1efe083c007800703ba001421e8fbf0fde1fd43f881f11f163db45968b2901dd022e014800f0586001a03cc0290011013e00485251b0100d600987ee8053013c01a802907e201e450d884d172e08e429e800524be330201ac04f0116023c2b280350126015c99084692402124c2148271000a003c0038d7b087a03cc3f787f50fe21fdc7b58f8b0fce3e94825847d01361b042258161066900d69008034813748040078007000a35ec0598de0806b003c0038001000a085411f8d7b087a474c92f803501b9023e0278057011e4c84234808b2402003c0028df51af610f407987ef0fe21fdc74b87e71f4a4a3c2408d250d22122c0948adf207212cc6fe83750d82185c933408f811615940478093801e37ea045c04f240200649868057001e001c002824f0b7600f4212833f0115019605880af00c9023e0078007047e001410a8431000210f406e934b24be00d63f781d7006a3dac32e904a809f013c2b2800f000e0004002843d0fde1fd47b5878f1062381c218808da676412c32e8189264606c401a407b842a0372027c079000232dc00780011be2013c91c803d0032003c0038001000a2d5421e8f410fde28d47b5934e80cf3a5c7b581e8809f013c033800100f6380421283b90032003c003800103e6001421e87ef1d2e3dac5aa928f26760114693406780f6003c000800502ee1e3404c9109172605d48018e651742353c5cf835321aa38fc1cb92ce806b05542a34005800200d40028c38808b04a428883c2806b00040028e05006a01140078007000a019c027803d02e23884000824f04d6313c0dc82291bc5019e022800520f2013a022c001000a00b47038035000a000470080050089013e00782c4808b10c400091870fda10149478de31e46349a01ac00500ce003c003800500020d4465b40118a1209c2002c00500223102002c005002200b46219201001e001c21e87f51f1610146108cd71869) (ReplayFast.packedGroup 6 0x2c01f92830c4a14b4200930d007b0a1c1ae400b8426495c3ad8eeb0266081c225845d1dda4cdc2428069244e41d40ec908080071014001819d006a03cc2298031223e1f54760875308d24ad490c80ad00820312001c1332532051401780f322c61d643ad8f6d20162ef40c98d0b02610006046803d0006072400580010092052c0e48141012620a477581fd067100a606081ec800304d40d881b90002471c414901d1dd609340fe82df161e0662005c049026e066c0e4800b10463bd40d7816b0b46013c02b80bf031200a4686404f82d6018c0f9928f044d00f60468003007a013c003403d80f2003c001803d000a072491e80f30ef61df474b8f6d10c2026c06780e50349033e07981c9247a1df47b688610ef61e3c74b80cf01cb081c1be8135001214b4941844b08ba200403780610d92420412c808a819f36c4098409b811e32f4004403d839200f40ce8211085600f42d6923f026a03ac100848b13c2440201ed23d05e6447a001c1c903ea000c0e4803d067605a201ec2130392020c3ae875b1f02402c005923d2452059401e813913b5024e0a091c7022900f60bd91c7021d002e0d791c702d5000e0e481f501ca000c049804b0216057c01e809f21ae058484780e3042e0bec04180e7001608e496a403d82b22d0c94c8161084600541c44003800607240fa8105043a020c3ae809b1062033c3ad900b051a05941be803d13b5033e0d7811903e6423c10580dc800707240fa821d01061d7477480e5021e000c16780eb05be2c3a04dc1c903ea0874041875b20160394082930d0136171c0a68119023a033c14b414d843a020c3ad900b051a05946a18139847208aa08ec1af0006343204dc09b108205941464105839208740fa830281cb00bc03f87590eb63db480580e502162ef407987e3013d0396017807f0eb6402c91e800e80d701ec082811d01ca01240354137807e00ec01a406b811e01ac00340e5823a0414844800500f20234913807d099e3f043ad8eeb0eba3e0480b8151211204dc07280f10186122c0a640e580fa08c4095803f02a24c3414383f1172e4784873855501ca0c3450d836b06961b0461f9319020504de31381bd03ee271c09680f082570124047411d820a047459f8006823b01e404681052112001408e8127a44e03c208ec11d005e42242458be9202e049c0a680c2824f084c65e81bd00123bec7c28138823b049c078816f023a084c16f8fc10eba3ba48c84127825a3ffc04741058256072409b81052006001a082c049024e045401a816102821e348e386cd020a20a4245812f1fd904de0e4887900f201ec8448005005e04dc7e28168826f04dc01780850eba3e041064003847e1ed40018a8484a7085c181412b80f204ac12942598a5a1874941832112e1094e849800682570724844808d000a08fc0178a850255054e0a98eff172a31aa128c21f04b909361be86cd0649091e9b5831704e1090e0a891a284830cbc40442378f36095a038c03702020b6c03840c1818203d2119c0c101e108be20b85b70b6a45041ed422b82660df41474229825204cc0cc422783920c24686422582da0304074422390320722106d1c702e104ae94280f0821b04ac086420b8866179a104c2a104b5081e29884652505035e21180d680a301840284001800209320b9c00102e5033600080cc834b00040d241bd800206f20e2c0010389080e00082a8840300043ba40238002008a034c00100d107fe0008fa883eb000498d41f18002279a0f7c00117b507b60008eaa83d3000475341e180022f4a0edc001159507660008b1e83a300045ee41cd80022f420e4c0011bc9070e0008af68373000467b41b1800233d20d7c0011b7906ae0008be2835300045eb41a780022d5a0d1c00116b506760008c00833700046524199800232420cbc00119f106560008be4832300045f0418f80023a920bdc00118d905c60008e0e82db0004744416b800236ea0b4c0011c6d05860008e2882bf000471c415d800238ca0acc001170905560008e9e829300045e7414780023a720a2c00118b105060008e72826300047314127800239ba08cc0011b3d045e0008ba4822b000473a410f800231ba085c0011b1904260008d66820f00046db410580023542081c0011ad103d60008d6a81e3000469440ef80022c6a076c0011ad903ae0008c1681d300046ad40e7800234e2071c0011c6903760008db881b3000475440d380022f52068c0011d1503260008c62818700046ff40b380023a1a056c00119c902ae0008e84813f0004717409d80022efa04dc0011851024e0008c48811f00046f9408d80023752045c0011c2501ee0008e0a80f30004708406f80022d62030c00116b900d60008cdc806700046644019800233ca009c00115f1003e0008d7e800f000465c400598760006000800f000e00140368019005a47c46ee400f800200140368019005a07246604007800e00060098001006628ac0074001801e00141278019005a0724000800f006a004c1da8431230e16b43f787f50f6632ec7c5848b19ae0ef464340019e1a0064213800f006a000400983b5086216ec1828cb7230e4c342d687ef0fea1ecc7c5848519ae09c4659804580be1bb40af8334806b003c12780052112006401681c91935004e0098351001d004e007824f000a006401681c90025))) (q (q (ReplayFast.packedGroup 6 0x6dc510806d002a052a01ccf2119aa03f404740318b4e0ec42458a66801b00c4036800d0119006e542905502190036844800f001a00e403c829b01150036000800d1926006a01cc0071e1a0004018c00d005a006e59b808e801b003449e80390096000401883d507b2105c02c8073003601d202cc03900620f5420b806d001a000401691f7099e08c41ec806b1fb624f40258093012a018c307860b037e411c99f80590636137c96890dd03160b540ef406380723f6c00680010062025402583d9012600b411e8d1900da47dc1ea8417099e08c40359109039e3fdc521808302fe124499a82f700c50256025806d04923b5a049c0390b1219b429d8076806301b40069109000200b420f84cf04620fcc49e803900962e4c5f8803100e2018415a81010107020c4d98a5708f6292a041c083136211e4527408388ee11d44db40718d1201c415a406b9fb600340368001005a01ac1fb84e109d21c0c0ab8001005a01b411884cf14a6293423b8475136a3a8452f406b80720034000868b127a01ca031c02d00da012c139850313ae14cc33d80a902e5013e0368a01038e09ca018c0df06463fda00dc5851529003601c842124fe28bc025800d0556124c963818509e6037c00d400d801a00e421083d507ee28bc24984f519262a3426585050dbe14ca009d089001d00367ed806d007210841ea83f7092e0c6c844800d038a0ebc53a8a7b08ea29dc26f8a78801b00340098421006228bc49e849304e2141402784df18ba06540659242809f124c210880480631b9472a401388420bac01c83d507ee01b43878497002600c4027869301c5013e01c842107aa0fdc5178511127a4224027869303d2034c06e806323ae063a031c221214a20b480b91b502fe0422027c511005a013c349818e809f422434980dd267620b480b91b506620422018c42100720f541fb870f092e01b4387831b134d004e036870f06364224101819b00622a9453d8a9b09be068455184771381003601c8421145e49fc025849313b609c4282801301be0032009c49304e245d427984f50c06004c386403180660e0c0cb402984de458a011cb9302ee13e40ba8376802b00b40004013893a1adc138400b843605a2000c07b0002002c0098b31251e45740e4801500d208941028028802b00ec0369003029e02941fd8177049e025c04a809901f6007c029824504c6097c05c859b0222034a009c20910824c3402b824f012e457401d81c90026047c051817d028604ea009c013166208cc0b84013943608e4420816516624574900816b25d2072410c8d0d00460aea005c001001601ac03c808102e1002e005801300c6005403481331ffe00bc8b187591eda2ef4098809d0eb63bac127809700da081c188844b08ba12c48408c4a8027004c005806d009e066c0ce80f300da0674986824f012e127c09f80350906114c018935e809f01b4002806b0266013a035c00b001d018e0dc82050159005603680828027002c127809700da018c0cd81b9002606740cc822901e6081424580ad221e00d42118cbd027e0d7409e806b002a035c1018bc713e602dc4df4015884600540cc406b89b62102031c00b00da0d1c031806900d6020e08d810e80d700bc8b187590eb63ffc7b68eeb177a03a4098836f266d01a613f81ae80c701b4002800b068e003c027ccd922c500560e48163048e2772005d28500160054027839b007e093c04b806302a20e6c127809700da4b5c0bb91092296082407d824509f20ad40ca819103a2076c0ec86c50b4600bc10d823a809f12fc0e4806d25ae480411c804f036206e40cc80ad08660d3a027c1c9009e00bc0bd810f01d6086c17d80c8809f013c5428fc50205013e54280f4802b002c01f801502a2093c04b92d702ee442410480fb048a018415a4015897e07240058207084600fc127809700da013c009819905c24b5c0bb9201229a442400a8209048e091400f838501ee0e840d684f9032e1bcc3648a6f0802187c539404f80da00140e4802f25ae08e454280f080174a14005839b049e025c027811704d1013e0368453009e06741b880ea809f0e6c88f87d11dd6114c1278097009e018e0098268809f4564078400b839212fc066800b0372094c08a400b80da023c229800b223e1f2c0278217000d013e07f80d50331002e0ce80a701d50006000807a800708748e84001811a01ac03c8003009e0004005800f244e17ac17c822900c60854003803701061d743aa875b1f023bac852851101e2122c99b8e150896030c1f983d880c708a40f781a90362040c10983870ed6122c11f875d0eaa1d6c7768ee914763bac22684551dba0b9c98c81b32175013e0018001001e002c027815b251e018c09480f080c73dfc1078079000a01a407981710b4603c4061848b00c608fc1db804708661d2c3d28fb080d303cc0b881a7034603c42458063047e1d2c3bd879b0ff2494c43092072072064c12b800906f2059c0eb83f10f5a47dc2a291e11086112c365846924ee11fa031ce971ed64cdc15290a4809f0004913800f000e08a40278005005e458c3ac875b1eda402c5de819302ca2104061404f81e60012005c12b000702340008405000e000c000800f009e01e484782130016495c18e875d1062002410580c2809f1014003808f0da2049a001c001080a001c000800f0006) (ReplayFast.packedGroup 6 0x12401780b3009602ac0b6813103ba087c3669003084a07cc0139286805f00dc017803900d100be0178006806f023c0248037005f00bc00b800f0086011c047800b00c201bc03b874b105e000c75c81c923ae05c203bc017001e0f9c00540478016011c88b905b001500be0008017001e002c017807d0e4a00b403540758092023a039c049028101c601c841e804b087c09a86cd247a20543bd401b80360092036c01b150101ae00d84ce80d3006c0a54065803606f202ec01b03c5012600d804880b3006c0b4405580360c6a029c01b02b9014600d810a809f006c073404d803608b2025c01b013d011600d81f68087006c04640418916013a00ec2310037014c016801700860004127809700360074036835d0621006e029802d002e010c000824f012e014403e804d00da0014047801b1a1a03cc21a80ed008a07240ff804b04f9006e029802d002e023c0218001049e025c00d80450391006e00b805100fa01340f88053005a01b4002802f042e02143ae87550eb23ba47638f6d0036010402b921900d10116213804506b5004620191e1172e286c42084e50021014e00b800f00a601440b8807d010201e2029c055018601440368005005e014c092844500fd015602680f1001e01b40028051005e04948634053809a03c2028c037000e05c4786804d01e201ec0188086809f1b342d382e10e9a20b440485c5054a12d201bc037000d00ae0a3801900560372021c063040a0642019c02d009a012404781eb251e013c016804d02fe005c04c80330086066c0d88239042a006400581dd03aa217a027c017093e0194016804d02fe01f404c824b099e010c0279109161e21045c78ff70802191c4b0833305dd013e02d800b02d6041c2d38f990445010e00b817f0132127c7da82ad0086013c27e8854809f1a5c88490d48087005c026817f0132127c032802d0092023c42680df16760484028824904963ed4156804f05e213f430b873301b60cac1d482cd00863a3c01f80c680a30cdc82e404f802e127c032817f09ba2152026d2e701120002025c3811d2500c60978219006100ae0998028804f0df4288932a804707744308fe504a1007e109823f003d008694a9162803f0d0c11b4017a402005c00080211c9a007c00b9109079600aa010c01703f6000200fc06f003e005c000849302f2005c0bb83630395007e27c8177002e00047f387011fe2124c00f8b0324020e9c14e8027229644241d28ff7135e07243cf80b50c96324c2dc823504e2132402e401f89f205dc8ba8001002f012c801802102ea012c2119125099e10546d79285009e422400b81c303f2008a00bc04b0042449402784151b5e453404584230462133c98b805300aa005c00f82b501ee090c0e486f500f61b244b64021800e42248a68017009e012c0168021262e449426782711b5e0014942802f004608bc288808b1f821d7403d933902e1008e07784bd029206ac09680508043449404680072112013c002802d093610741dc804b229a015c010801700b2008c0e6814902aa02ac3d0804d028d0166016849b083a4a1407780e9020607643d0804d0211008e8448005005e45340208be90eb23db4901802d093610741dc804b229a008400b90890046074425e804d031d008e8448005005e2fa43ad8eeb0eba3e0424d841d0772012c8a68021002e05dc1108059004601ac038804d1e4e06aa038cf270329013672983db07ae4504026850e80d713e489c40238096453402b908903c24a1c06985111ff2008c06c4059a29a014c02b8ff680a3169c0c6404fa24a0c1c024808f1c9a13dc1838493229a014c02b817708423fdc747863901221abc265404d8aae152c200404ba24a00b409540438302067a015c70d030a00aa018c2e1006100e60168051000100de0168f0d000100ae1b98098804b015c062400b8016001401c81c9004a00b459b808f0bd6001a012c0011e1a001a005c00500da0034012802b08c200040168213001500ae01b804b001a023c59b8061005a0004213845b08c60d84840835a804b0014006844b004a00042308aa1011d0096002800d089600e40e4802d166e023c2309227004a07340ec848b23f10096002800d005a2cdc047804b006e0d84012914107720f340704025800a00340168b37011e1194025803706c2117457a80390392489c99a846100fa1914012802b016202bc050804d0086433c86a85591f3a143c02781d2808700e40e48005009600dc03e802d001a2cdc047846108ca489c3228025005602c4057933500da08c417b8042809b01b44ed922521aa08c4021c345069a0e6437740258c8a00140068187005a2cdc0478465009600dc1b0845d15ea4cd4230807d00da00e40e480250a0e142c0da82311f3a01644ed806b06aa03e4026807107ee010c90884fd0d3a3fa453e859480e30034225804b00da079403b83cd04e2121426b91f90376051a035c00d005a2cdc047846108960a8c7a68e8f024642bc2428eed00f501667ce806d005a08c4006804b006e0d8499a8183219e3a3c080896300e224ac23c896a8073001402c803880c74c3404e40599e1a01b4046837d001a0164230808e80b3001c036808d166e00b41488078807301ec036808d001a112c01c80070ed61d6c7758001005a256c0b84039806e012c0068039015e02dc01585f90382)) (q (ReplayFast.packedGroup 4 0x26017801703e50016012802f00c6003400e9089000a2c8c210846102a601b402284fb00aa2f1c5118203044205c2002c025001a00748448009003200d4002804880130094006801d21120884039800500110076109819a801b0034872803f050e0072006c025004e4224006819b253a023a013c00900ea00160028025005a001c34c8078803b0114012894f005e018c00e91d7009900967868015008605c403d8009004e00940ad8075000a400c00780651efe083c212802f00c6169c061806f00ae000442f874b0ea23a5c7b58f8b0b82095c288823923de371c6a1844b08ba448427293372392128c0784027809201c404740258092023c01d81c9004e0a1c002802f00c6400c2128001004a47bc6e3844b08ba44842428041006e0374083816b017a077401c879b0002015c017806304ae08e46a184e5006100e603381c8806f00e41be80370d9a04d412084b4808300bc031845d00024484242844b00ae0724028805300b21b3409a84b501e6200c3f3847d08d200c68e483b9228100960e49003004a01440298059026a086402081130832013a012c5110392009c8018005004a0374083816b03ba297441387e90ade14f45cb83cf098600c46864025800a009401cc15503ce063a012c37d000a009401bc147004703cc0114027800a) (q (ReplayFast.packedGroup 3 0x23c00a8048800302ec00b8003000e00bc00080b3009602ac0f980210015000600280170006001c01280010066003450d884104720594035800f00223bec015401180a60174014400f80a23bec06e400d802e002c0074009805e030a003c025000d001600a800380860014005805b00063654002800b005e000c05981dd004a02b40988049005a007c0684003800a002c02d8003084e00440178063007e118401e400380120094002800b143608e401780630092023c006801303920df400180230361000e1be821304aa000a009c03f050e2c72006c00b0032063c91d8eb880130014710800a800b004c00480650009) (ReplayFast.packedGroup 1 0x1201bc4208001011e01240018427005a00bc031801b09ca0d6c26f846f00be099c84040038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31344 : (runProg 6 (evenMask 217) (s31344,get4 s31344 0) p31344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h82 h85 h104 h108 h111
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u71 Z1999 71) 101) 111)
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s31344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1049 21),(R Z5275 u36 36),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6723 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2845,(R (R Z7533 u18 18) u82 82),Z2845,Z2845⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z4024 u8 8) u48 48) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z5761 u36 36) u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6882,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7766,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4636 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1504,Z6087,Z1504,Z1504⟩,⟨(R u57 Z2499 57),Z7026,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u111 Z3240 111)⟩,⟨⟨(R u111 Z766 111),(R (R Z4846 u8 8) u72 72),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨Z1622,Z6460,Z1622,Z1622⟩,⟨Z2684,(R (R Z7405 u18 18) u82 82),Z2684,Z2684⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R Z5408 u56 56),Z1111,Z1111⟩,⟨(R u101 Z1936 101),(R (R Z6779 u18 18) u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2900,(R (R Z7563 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4184,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1380 91),(R Z5820 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2320 101),Z6936,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z7806 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4716 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1520,Z6270,Z1520,Z1520⟩,⟨(R Z2565 u18 18),(R (R Z7308 u18 18) u82 82),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3300⟩,⟨⟨Z815,(R (R (R Z4888 u8 8) u48 48) u72 72),Z815,Z815⟩,⟨Z1649,Z6536,Z1649,Z1649⟩,⟨Z2700,Z7447,Z2700,Z2700⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z1173 u7 7),(R Z5465 u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u57 Z2070 57),(R (R Z6803 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2937 121),(R Z7689 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4432 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1399 27),Z5986,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,(R (R Z6957 u18 18) u82 82),Z2368,Z2368⟩,Z3158⟩,⟨⟨Z701,(R (R Z4757 u8 8) u72 72),Z701,Z701⟩,⟨Z1543,Z6334,Z1543,Z1543⟩,⟨Z2606,Z7343,Z2606,Z2606⟩,Z3322⟩,⟨⟨(R u91 Z964 91),(R Z5051 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,Z6578,Z1712,Z1712⟩,⟨(R (R Z2776 u38 38) u56 56),Z7475,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3888,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1229,(R Z5505 u56 56),Z1229,Z1229⟩,⟨(R u74 Z2161 74),Z6847,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2953 57),Z7727,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4544,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z6042,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u111 Z2418 111),Z6998,(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3198⟩,⟨⟨Z717,(R (R (R Z4803 u8 8) u36 36) u72 72),Z717,Z717⟩,⟨(R u27 Z1572 27),(R (R Z6379 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2644,Z7367,Z2644,Z2644⟩,Z3401⟩,⟨⟨(R Z1011 u18 18),Z5136,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1786 u36 36),(R Z6624 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2802,(R (R Z7512 u18 18) u82 82),Z2802,Z2802⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5320 u48 48),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z6729,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2855 u103 103),(R (R Z7538 u18 18) u82 82),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4040 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5776 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z6920,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7773 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z622,(R Z4656 u48 48),Z622,Z622⟩,⟨Z1508,Z6234,Z1508,Z1508⟩,⟨(R u121 Z2525 121),Z7034,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u111 Z3251 111)⟩,⟨⟨Z778,(R (R Z4853 u8 8) u72 72),Z778,Z778⟩,⟨Z1634,Z6472,Z1634,Z1634⟩,⟨Z2688,(R (R Z7410 u18 18) u82 82),Z2688,Z2688⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3814,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z5427 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1940 101),(R Z6785 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2909 u104 104),(R Z7644 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z486 74),Z4272,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1385 91),(R Z5857 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z6942,Z2336,Z2336⟩,⟨(R u57 Z3112 57),(R Z7814 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z675,Z4732,Z675,Z675⟩,⟨Z1527,(R (R Z6293 u18 18) u82 82),Z1527,Z1527⟩,⟨Z2573,(R (R (R Z7312 u18 18) u82 82) u104 104),Z2573,Z2573⟩,Z3307⟩,⟨⟨Z826,(R (R (R Z4899 u8 8) u56 56) u72 72),Z826,Z826⟩,⟨Z1653,Z6546,Z1653,Z1653⟩,⟨(R u37 Z2712 37),Z7452,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u71 Z1193 71),(R Z5472 u36 36),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2112,(R Z6821 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2941 121),Z7699,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4464,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1403 27),(R Z5998 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2375,(R Z6974 u104 104),Z2375,Z2375⟩,Z3174⟩,⟨⟨Z705,(R (R Z4765 u8 8) u72 72),Z705,Z705⟩,⟨Z1549,(R (R Z6358 u18 18) u82 82),Z1549,Z1549⟩,⟨Z2619,Z7349,Z2619,Z2619⟩,Z3351⟩,⟨⟨(R u91 Z973 91),Z5089,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6594,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2781,Z7485,Z2781,Z2781⟩,Z3620⟩⟩,⟨⟨⟨Z181,(R (R Z3980 u8 8) u72 72),Z181,Z181⟩,⟨Z1238,Z5606,Z1238,Z1238⟩,⟨Z2170,Z6854,Z2170,Z2170⟩,⟨Z2972,Z7738,Z2972,Z2972⟩⟩,⟨⟨Z565,(R Z4560 u36 36),Z565,Z565⟩,⟨Z1470,(R (R Z6047 u18 18) u82 82),Z1470,Z1470⟩,⟨(R u111 Z2427 111),Z7005,(R u111 Z2427 111),(R u111 Z2427 111)⟩,Z3202⟩,⟨⟨Z727,(R (R (R Z4809 u8 8) u56 56) u72 72),Z727,Z727⟩,⟨(R u91 Z1586 91),(R (R Z6387 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,(R Z7374 u104 104),Z2651,Z2651⟩,Z3447⟩,⟨⟨Z1025,(R Z5151 u36 36),Z1025,Z1025⟩,⟨(R Z1812 u103 103),Z6662,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2806,(R (R Z7518 u18 18) u82 82),Z2806,Z2806⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1097 21),Z5371,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6768,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2886,(R (R (R Z7544 u18 18) u82 82) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u71 Z343 71),(R Z4084 u36 36),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R (R Z1331 u10 10) u18 18),(R (R Z5784 u36 36) u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2299 u47 47),(R Z6924 u104 104),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3052,Z7784,Z3052,Z3052⟩⟩,⟨⟨(R Z642 u5 5),(R Z4672 u48 48),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1512,Z6246,Z1512,Z1512⟩,⟨Z2541,Z7296,Z2541,Z2541⟩,Z3265⟩,⟨⟨(R Z798 u8 8),(R (R Z4858 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1641,Z6500,Z1641,Z1641⟩,⟨Z2692,Z7434,Z2692,Z2692⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5443,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1961 37),Z6792,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),Z7658,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4304,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1390 91),(R Z5871 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6947 u18 18) u82 82),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 Z3136 121),Z7840,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z685,(R (R Z4740 u8 8) u72 72),Z685,Z685⟩,⟨Z1533,Z6306,Z1533,Z1533⟩,⟨Z2584,(R (R Z7318 u18 18) u82 82),Z2584,Z2584⟩,Z3311⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4957,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1657,Z6562,Z1657,Z1657⟩,⟨(R u101 Z2732 101),Z7458,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1206,Z5480,Z1206,Z1206⟩,⟨Z2122,Z6833,Z2122,Z2122⟩,⟨(R u121 Z2945 121),Z7704,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4508,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),Z6016,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2379,Z6982,Z2379,Z2379⟩,Z3181⟩,⟨⟨(R u74 Z709 74),(R (R Z4787 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1554 27),(R (R Z6364 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2626,(R Z7354 u104 104),Z2626,Z2626⟩,Z3357⟩,⟨⟨(R u91 Z982 91),Z5100,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1754,(R Z6608 u104 104),Z1754,Z1754⟩,⟨Z2790,(R (R Z7502 u18 18) u82 82),Z2790,Z2790⟩,Z3637⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4000 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1250 u72 72),(R Z5676 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 Z2214 111),(R Z6862 u104 104),(R u111 Z2214 111),(R u111 Z2214 111)⟩,⟨(R u121 Z2976 121),(R Z7744 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z582,(R Z4572 u36 36),Z582,Z582⟩,⟨Z1496,Z6062,Z1496,Z1496⟩,⟨(R u111 (R Z2433 u103 103) 111),(R Z7010 u104 104),(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,Z3206⟩,⟨⟨(R u111 Z754 111),(R (R Z4827 u8 8) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 Z1596 91),(R (R Z6392 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7385,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3458⟩,⟨⟨Z1035,(R Z5168 u56 56),Z1035,Z1035⟩,⟨Z1847,Z6702,Z1847,Z1847⟩,⟨(R Z2830 u56 56),(R (R Z7522 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1104 21),(R (R Z5378 u36 36) u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1898 101),Z6773,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2892,(R (R Z7555 u18 18) u82 82),Z2892,Z2892⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4128,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1355 u82 82),(R Z5807 u56 56),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u101 Z2311 101),Z6930,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z7794,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z648,(R Z4696 u56 56),Z648,Z648⟩,⟨Z1516,Z6260,Z1516,Z1516⟩,⟨Z2553,Z7301,Z2553,Z2553⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R (R Z4869 u8 8) u48 48) u72 72),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨Z1645,Z6512,Z1645,Z1645⟩,⟨Z2696,Z7441,Z2696,Z2696⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3839,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5459,Z1148,Z1148⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6797 u18 18) u82 82),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2933 121),(R Z7665 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4384 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1395 27),Z5966,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2356,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2356,Z2356⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z694 u10 10),(R (R Z4753 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1537,(R Z6318 u104 104),Z1537,Z1537⟩,⟨(R Z2592 u82 82),(R Z7335 u104 104),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3315⟩,⟨⟨Z936,(R (R Z5014 u36 36) u48 48),Z936,Z936⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6569 u104 104),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),(R Z7464 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5488 u48 48),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2148,(R Z6840 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2949 57),(R Z7710 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4528 u48 48),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1428 91),Z6026,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u111 Z2411 111),Z6988,(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3193⟩,⟨⟨Z713,(R (R Z4797 u8 8) u72 72),Z713,Z713⟩,⟨(R u27 Z1564 27),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2633,Z7361,Z2633,Z2633⟩,Z3375⟩,⟨⟨Z999,Z5125,Z999,Z999⟩,⟨Z1762,(R Z6618 u104 104),Z1762,Z1762⟩,⟨Z2796,(R (R Z7508 u18 18) u82 82),Z2796,Z2796⟩,Z3644⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4011 u8 8) u36 36) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1254,(R (R Z5734 u48 48) u56 56),Z1254,Z1254⟩,⟨(R u44 Z2233 44),Z6873,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),Z7755,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4588 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1500,(R Z6072 u104 104),Z1500,Z1500⟩,⟨(R u111 Z2471 111),(R Z7015 u104 104),(R u111 Z2471 111),(R u111 Z2471 111)⟩,Z3210⟩,⟨⟨(R u111 Z760 111),(R (R Z4838 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1614,(R (R Z6400 u18 18) u82 82),Z1614,Z1614⟩,⟨Z2677,(R (R Z7400 u18 18) u82 82),Z2677,Z2677⟩,Z3469⟩,⟨⟨(R Z1039 u82 82),(R Z5188 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6717 u18 18) u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2836,(R (R Z7528 u18 18) u82 82),Z2836,Z2836⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1051 21),Z5315,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6725,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2847,(R (R Z7535 u18 18) u82 82),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6883,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7768,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4640,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1505,Z6090,Z1505,Z1505⟩,⟨(R u121 Z2516 121),Z7031,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u111 Z3245 111)⟩,⟨⟨(R u111 (R u71 Z768 71) 111),(R (R Z4847 u8 8) u72 72),(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1626,(R Z6462 u104 104),Z1626,Z1626⟩,⟨Z2685,(R (R Z7407 u18 18) u82 82),Z2685,Z2685⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1115,(R Z5412 u56 56),Z1115,Z1115⟩,⟨(R u101 Z1937 101),Z6782,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2903,(R (R Z7564 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4212,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1381 91),(R Z5832 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2322 101),Z6937,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R Z7807 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z671,(R Z4720 u56 56),Z671,Z671⟩,⟨Z1522,Z6282,Z1522,Z1522⟩,⟨(R Z2567 u18 18),(R (R Z7309 u18 18) u82 82),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3303⟩,⟨⟨Z819,(R (R Z4891 u8 8) u72 72),Z819,Z819⟩,⟨Z1650,(R Z6538 u104 104),Z1650,Z1650⟩,⟨(R u37 Z2703 37),Z7449,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u71 Z1180 71),(R (R Z5466 u36 36) u48 48),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u57 Z2076 57),(R (R Z6804 u18 18) u82 82),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2938 121),Z7691,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4444 u48 48),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1400 27),Z5990,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2370,(R (R Z6958 u18 18) u82 82),Z2370,Z2370⟩,Z3160⟩,⟨⟨(R u74 Z702 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1544,(R (R Z6354 u18 18) u82 82),Z1544,Z1544⟩,⟨Z2613,Z7344,Z2613,Z2613⟩,Z3326⟩,⟨⟨(R u91 Z967 91),Z5079,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1732,Z6580,Z1732,Z1732⟩,⟨(R (R Z2777 u38 38) u56 56),Z7476,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3891,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1231,(R Z5545 u36 36),Z1231,Z1231⟩,⟨(R u74 Z2162 74),(R Z6848 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2954 57),(R Z7733 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1461 21),Z6044,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u111 Z2420 111),Z7000,(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3199⟩,⟨⟨Z721,(R (R Z4805 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1580 91),(R (R Z6380 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z7368,Z2646,Z2646⟩,Z3441⟩,⟨⟨(R Z1013 u18 18),Z5140,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1787 u36 36),(R Z6626 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2803,(R (R Z7513 u18 18) u82 82),Z2803,Z2803⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5341,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1882 37),Z6730,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2856 u103 103),(R (R (R Z7540 u18 18) u82 82) u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4044 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1307,(R (R Z5779 u36 36) u56 56),Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z6921,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7774 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z628,(R (R Z4660 u48 48) u56 56),Z628,Z628⟩,⟨Z1509,Z6236,Z1509,Z1509⟩,⟨(R u121 Z2529 121),Z7035,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u111 Z3257 111)⟩,⟨⟨Z780,(R (R (R Z4855 u8 8) u56 56) u72 72),Z780,Z780⟩,⟨Z1635,Z6494,Z1635,Z1635⟩,⟨Z2689,Z7424,Z2689,Z2689⟩,Z3515⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1141,Z5431,Z1141,Z1141⟩,⟨(R u101 Z1941 101),Z6787,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2910 u104 104),Z7646,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4276 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1387 91),(R Z5863 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,Z6943,Z2339,Z2339⟩,⟨(R u57 Z3117 57),(R Z7815 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z679,(R (R Z4736 u8 8) u72 72),Z679,Z679⟩,⟨Z1529,(R (R Z6294 u18 18) u82 82),Z1529,Z1529⟩,⟨Z2578,(R (R Z7314 u18 18) u82 82),Z2578,Z2578⟩,Z3308⟩,⟨⟨(R Z827 u72 72),(R (R Z4901 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1654,Z6547,Z1654,Z1654⟩,⟨(R u37 Z2714 37),(R Z7453 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3864,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1194 71),Z5473,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2117,Z6829,Z2117,Z2117⟩,⟨(R u121 Z2942 121),Z7701,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4472,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1404 27),(R Z6000 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,Z6976,Z2376,Z2376⟩,Z3175⟩,⟨⟨Z706,(R (R Z4769 u8 8) u72 72),Z706,Z706⟩,⟨Z1550,(R (R Z6359 u18 18) u82 82),Z1550,Z1550⟩,⟨Z2621,Z7350,Z2621,Z2621⟩,Z3352⟩,⟨⟨(R u91 Z977 91),Z5090,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6598,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2784,Z7487,Z2784,Z2784⟩,Z3632⟩⟩,⟨⟨⟨Z182,(R (R Z3984 u8 8) u72 72),Z182,Z182⟩,⟨Z1242,(R Z5659 u56 56),Z1242,Z1242⟩,⟨(R u44 Z2172 44),(R Z6857 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2973 121),Z7739,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z570,(R (R Z4563 u36 36) u48 48),Z570,Z570⟩,⟨Z1483,(R (R Z6048 u18 18) u82 82),Z1483,Z1483⟩,⟨(R u111 (R Z2429 u103 103) 111),Z7006,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,Z3203⟩,⟨⟨(R Z747 u47 47),(R (R Z4810 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1590 91),(R (R Z6388 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,(R Z7375 u104 104),Z2656,Z2656⟩,Z3449⟩,⟨⟨Z1032,(R (R Z5153 u36 36) u56 56),Z1032,Z1032⟩,⟨(R Z1813 u103 103),Z6666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2824,(R (R Z7519 u18 18) u82 82),Z2824,Z2824⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1098 21),(R (R Z5375 u36 36) u48 48),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1890 101),Z6769,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2887,(R (R (R Z7545 u18 18) u82 82) u104 104),Z2887,Z2887⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R Z4108 u56 56),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u74 Z1345 74),(R Z5789 u48 48),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6926,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,⟨(R u44 Z3069 44),Z7785,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z643 u5 5),Z4676,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1513,Z6250,Z1513,Z1513⟩,⟨Z2542,Z7297,Z2542,Z2542⟩,Z3268⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R (R (R (R Z4861 u8 8) u36 36) u48 48) u72 72),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1642,(R Z6502 u104 104),Z1642,Z1642⟩,⟨Z2693,Z7435,Z2693,Z2693⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u85 85),Z5445,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z6794 u18 18) u82 82),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2930 121),(R Z7661 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z496 74),Z4308,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1391 91),Z5879,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6948 u18 18) u82 82),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 Z3137 121),Z7849,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z686,(R (R (R Z4741 u8 8) u36 36) u72 72),Z686,Z686⟩,⟨Z1534,Z6308,Z1534,Z1534⟩,⟨(R Z2589 u82 82),(R (R Z7319 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3312⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4958,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1658,Z6564,Z1658,Z1658⟩,⟨(R u101 Z2734 101),Z7459,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,(R Z5481 u48 48),Z1212,Z1212⟩,⟨(R u44 Z2128 44),Z6836,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2946,(R Z7706 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u27 Z524 27),(R Z4516 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1425 91),Z6018,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,Z6983,Z2380,Z2380⟩,Z3183⟩,⟨⟨(R u74 Z710 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u27 Z1558 27),(R (R Z6366 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2627,Z7356,Z2627,Z2627⟩,Z3359⟩,⟨⟨Z985,(R Z5111 u56 56),Z985,Z985⟩,⟨Z1759,(R Z6614 u104 104),Z1759,Z1759⟩,⟨Z2791,(R (R Z7503 u18 18) u82 82),Z2791,Z2791⟩,Z3639⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4003 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1251 u72 72),(R Z5703 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2220 u108 108),Z6870,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R Z7745 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4576 u36 36) u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1497 u85 85),Z6066,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u111 (R Z2434 u103 103) 111),(R Z7012 u104 104),(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,Z3207⟩,⟨⟨(R u71 Z755 71),(R (R Z4832 u8 8) u72 72),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1597 91),(R (R Z6394 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,Z7386,Z2674,Z2674⟩,Z3460⟩,⟨⟨(R Z1036 u82 82),(R Z5175 u48 48),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1848,Z6712,Z1848,Z1848⟩,⟨(R Z2831 u56 56),(R (R (R Z7523 u18 18) u82 82) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1105 21),(R Z5379 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1899 101),Z6776,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2894,(R (R Z7556 u18 18) u82 82),Z2894,Z2894⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4132,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u27 Z1377 27),(R Z5811 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u111 (R u101 Z2313 101) 111),(R (R Z6932 u18 18) u82 82),(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,⟨Z3100,Z7795,Z3100,Z3100⟩⟩,⟨⟨(R Z666 u69 69),Z4700,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1517,(R Z6262 u104 104),Z1517,Z1517⟩,⟨Z2558,Z7303,Z2558,Z2558⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨Z804,(R (R (R (R Z4885 u8 8) u48 48) u56 56) u72 72),Z804,Z804⟩,⟨Z1646,Z6522,Z1646,Z1646⟩,⟨Z2697,Z7442,Z2697,Z2697⟩,Z3546⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3840,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1149 21),(R Z5460 u56 56),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R Z6798 u18 18) u82 82) u104 104),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2934 121),Z7674,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z500 74),Z4412,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u27 Z1396 27),(R (R Z5974 u18 18) u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R (R Z6953 u18 18) u82 82),Z2365,Z2365⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4754 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1538,(R Z6320 u104 104),Z1538,Z1538⟩,⟨(R Z2593 u82 82),Z7337,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3316⟩,⟨⟨(R u27 Z941 27),(R Z5022 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6570 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,(R Z7465 u104 104),Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5489 u48 48),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u74 Z2150 74),Z6842,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2950 57),(R Z7711 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1429 91),Z6028,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2412 111),Z6990,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3194⟩,⟨⟨(R u74 Z714 74),(R (R Z4799 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1565 27),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z7362 u104 104),Z2639,Z2639⟩,Z3376⟩,⟨⟨Z1006,Z5127,Z1006,Z1006⟩,⟨Z1763,(R Z6619 u104 104),Z1763,Z1763⟩,⟨Z2797,(R (R Z7509 u18 18) u82 82),Z2797,Z2797⟩,Z3645⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5747 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),Z6879,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),Z7756,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z596,(R Z4608 u56 56),Z596,Z596⟩,⟨Z1501,Z6078,Z1501,Z1501⟩,⟨Z2477,Z7023,Z2477,Z2477⟩,Z3211⟩,⟨⟨(R u71 Z761 71),(R (R (R Z4842 u8 8) u48 48) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1617,Z6450,Z1617,Z1617⟩,⟨Z2678,(R (R Z7401 u18 18) u82 82),Z2678,Z2678⟩,Z3470⟩,⟨⟨Z1040,(R Z5189 u56 56),Z1040,Z1040⟩,⟨(R (R Z1866 u104 104) u108 108),Z6720,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2837,(R (R Z7529 u18 18) u82 82),Z2837,Z2837⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3746,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5316,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z6727,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2850,(R (R Z7536 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4032 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5771 u36 36) u48 48),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6917,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7770 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1506,Z6092,Z1506,Z1506⟩,⟨(R u121 Z2519 121),Z7032,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3246⟩,⟨⟨(R u111 (R u71 Z770 71) 111),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1628,(R Z6464 u104 104),Z1628,Z1628⟩,⟨Z2686,(R (R Z7408 u18 18) u82 82),Z2686,Z2686⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z5413 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1938 101),Z6783,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2906 u104 104),(R (R Z7565 u18 18) u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4216 u36 36),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1383 91),(R (R Z5847 u48 48) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2329,(R Z6938 u104 104),Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7812 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z673,Z4724,Z673,Z673⟩,⟨Z1524,Z6286,Z1524,Z1524⟩,⟨Z2568,(R (R Z7310 u18 18) u82 82),Z2568,Z2568⟩,Z3305⟩,⟨⟨Z822,(R (R Z4892 u8 8) u72 72),Z822,Z822⟩,⟨Z1651,(R Z6540 u104 104),Z1651,Z1651⟩,⟨(R u37 Z2708 37),Z7450,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u71 Z1182 71),(R Z5468 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u121 Z2093 121),(R (R Z6805 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z7695,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4456 u56 56),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1401 27),Z5992,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,Z6971,Z2371,Z2371⟩,Z3172⟩,⟨⟨(R u74 Z703 74),(R (R (R Z4761 u8 8) u48 48) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1547,(R (R Z6356 u18 18) u82 82),Z1547,Z1547⟩,⟨Z2616,(R Z7345 u104 104),Z2616,Z2616⟩,Z3339⟩,⟨⟨(R u91 Z970 91),Z5080,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6590,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2778 u38 38),Z7477,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨Z175,(R (R Z3976 u8 8) u72 72),Z175,Z175⟩,⟨Z1234,Z5587,Z1234,Z1234⟩,⟨(R u74 Z2163 74),Z6850,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2955 57),Z7735,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4552,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u21 Z1462 21),(R (R Z6045 u18 18) u82 82),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u111 Z2421 111),(R Z7001 u104 104),(R u111 Z2421 111),(R u111 Z2421 111)⟩,Z3200⟩,⟨⟨Z724,(R (R (R Z4806 u8 8) u48 48) u72 72),Z724,Z724⟩,⟨(R u91 Z1584 91),(R (R Z6385 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R Z7371 u104 104),Z2647,Z2647⟩,Z3443⟩,⟨⟨Z1021,Z5143,Z1021,Z1021⟩,⟨(R Z1788 u36 36),(R Z6628 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2804,(R (R (R Z7514 u18 18) u82 82) u104 104),Z2804,Z2804⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3763,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5352,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1883 37),Z6764,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2857 u103 103),(R (R (R Z7542 u18 18) u82 82) u104 104),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4048 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z5780 u36 36),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨(R u37 Z2294 37),Z6922,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7775 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4664 u48 48),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1510,(R (R Z6238 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u121 Z2532 121),(R (R Z7293 u18 18) u82 82),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3259⟩,⟨⟨Z783,(R (R Z4856 u8 8) u72 72),Z783,Z783⟩,⟨Z1636,Z6498,Z1636,Z1636⟩,⟨Z2690,(R Z7426 u104 104),Z2690,Z2690⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R (R Z1142 u82 82) u85 85),Z5432,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1957 u104 104),Z6790,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2911 u104 104),Z7650,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4288 u48 48),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1388 91),(R Z5864 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6944,Z2348,Z2348⟩,⟨(R u57 Z3118 57),(R Z7816 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z680,(R (R Z4738 u8 8) u72 72),Z680,Z680⟩,⟨Z1530,(R (R Z6295 u18 18) u82 82),Z1530,Z1530⟩,⟨Z2579,(R (R Z7316 u18 18) u82 82),Z2579,Z2579⟩,Z3309⟩,⟨⟨(R Z828 u72 72),(R (R Z4902 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1655,Z6556,Z1655,Z1655⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7455,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1196 u85 85),(R Z5474 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2118 44),Z6830,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u121 Z2943 121),Z7702,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z512,(R Z4476 u36 36),Z512,Z512⟩,⟨(R u91 Z1421 91),Z6006,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,Z6979,Z2377,Z2377⟩,Z3178⟩,⟨⟨Z707,(R (R (R Z4777 u8 8) u48 48) u72 72),Z707,Z707⟩,⟨Z1551,(R (R Z6360 u18 18) u82 82),Z1551,Z1551⟩,⟨Z2623,Z7351,Z2623,Z2623⟩,Z3353⟩,⟨⟨(R u91 Z979 91),Z5091,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1749,Z6600,Z1749,Z1749⟩,⟨Z2786,Z7488,Z2786,Z2786⟩,Z3633⟩⟩,⟨⟨⟨Z183,(R (R Z3988 u8 8) u72 72),Z183,Z183⟩,⟨Z1245,Z5661,Z1245,Z1245⟩,⟨(R u44 Z2179 44),(R Z6860 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2974 121),Z7740,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4564 u36 36) u48 48),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R Z1494 u85 85),Z6054,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u111 (R Z2430 u103 103) 111),Z7007,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,Z3204⟩,⟨⟨(R (R Z749 u7 7) u47 47),(R (R Z4811 u8 8) u72 72),(R (R Z749 u7 7) u47 47),(R (R Z749 u7 7) u47 47)⟩,⟨(R u91 Z1591 91),(R (R Z6389 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2662,(R Z7376 u104 104),Z2662,Z2662⟩,Z3451⟩,⟨⟨Z1033,(R Z5161 u56 56),Z1033,Z1033⟩,⟨(R Z1814 u103 103),Z6698,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2827 u56 56),(R (R Z7520 u18 18) u82 82),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1099 21),(R Z5376 u36 36),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1891 101),Z6770,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2889,(R (R Z7553 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4112,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u74 Z1349 74),(R Z5799 u48 48),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u101 Z2307 101),Z6928,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3074,Z7786,Z3074,Z3074⟩⟩,⟨⟨(R Z644 u5 5),(R Z4680 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1514,Z6254,Z1514,Z1514⟩,⟨Z2547,Z7298,Z2547,Z2547⟩,Z3271⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1643,(R Z6504 u104 104),Z1643,Z1643⟩,⟨Z2694,Z7438,Z2694,Z2694⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5452,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6795 u18 18) u82 82),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2931 121),(R Z7663 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4328,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1393 91),Z5954,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2354 u38 38),(R (R Z6949 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),Z7850,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z687,(R (R (R Z4744 u8 8) u48 48) u72 72),Z687,Z687⟩,⟨Z1535,Z6310,Z1535,Z1535⟩,⟨(R Z2590 u82 82),Z7333,(R Z2590 u82 82),(R Z2590 u82 82)⟩,Z3313⟩,⟨⟨(R u65 Z872 65),(R Z4959 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6566,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),Z7460,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1222 u8 8),(R Z5484 u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2129 44),Z6837,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 Z2947 57),(R Z7708 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4520,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),Z6020,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2381,(R Z6984 u104 104),Z2381,Z2381⟩,Z3186⟩,⟨⟨Z711,(R (R Z4793 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1559 27),(R (R Z6368 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2630,Z7359,Z2630,Z2630⟩,Z3372⟩,⟨⟨Z989,Z5115,Z989,Z989⟩,⟨Z1760,(R Z6616 u104 104),Z1760,Z1760⟩,⟨Z2792,(R (R (R Z7504 u18 18) u82 82) u104 104),Z2792,Z2792⟩,Z3641⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4004 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1252 u72 72),(R Z5721 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2226 44),Z6871,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2978 121),(R Z7746 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4580 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1498 u85 85),Z6068,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u111 Z2464 111),(R Z7013 u104 104),(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3208⟩,⟨⟨(R u71 Z758 71),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1606,(R (R Z6396 u18 18) u82 82),Z1606,Z1606⟩,⟨Z2675,Z7392,Z2675,Z2675⟩,Z3463⟩,⟨⟨(R Z1037 u82 82),(R Z5183 u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1854,Z6715,Z1854,Z1854⟩,⟨Z2833,(R (R Z7525 u18 18) u82 82),Z2833,Z2833⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,(R Z5386 u56 56),Z1109,Z1109⟩,⟨(R u101 Z1901 101),Z6777,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2896,(R (R Z7561 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨(R u91 Z1378 91),(R Z5812 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6934,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,⟨(R Z3101 u108 108),(R Z7804 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4704,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1518,(R Z6263 u104 104),Z1518,Z1518⟩,⟨(R Z2563 u18 18),Z7304,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3298⟩,⟨⟨Z809,(R (R (R Z4886 u8 8) u48 48) u72 72),Z809,Z809⟩,⟨Z1647,Z6526,Z1647,Z1647⟩,⟨Z2698,Z7444,Z2698,Z2698⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3841,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1150 21),Z5462,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R Z6800 u18 18) u82 82),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2935 121),Z7675,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4416,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1397 27),(R (R Z5976 u18 18) u82 82),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,(R (R Z6955 u18 18) u82 82),Z2366,Z2366⟩,(R u121 Z3150 121)⟩,⟨⟨Z699,(R (R Z4755 u8 8) u72 72),Z699,Z699⟩,⟨Z1539,Z6326,Z1539,Z1539⟩,⟨Z2594,Z7339,Z2594,Z2594⟩,Z3317⟩,⟨⟨(R u27 Z945 27),(R Z5029 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6571 u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2762,(R Z7466 u104 104),Z2762,Z2762⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3882,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5490 u48 48) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u74 Z2152 74),Z6844,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2951 57),Z7719,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4536,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1430 91),Z6038,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 Z2414 111),(R Z6993 u104 104),(R u111 Z2414 111),(R u111 Z2414 111)⟩,Z3195⟩,⟨⟨(R u74 Z715 74),(R (R Z4801 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1566 27),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,Z7364,Z2641,Z2641⟩,Z3378⟩,⟨⟨Z1008,(R Z5131 u48 48),Z1008,Z1008⟩,⟨Z1765,(R Z6620 u104 104),Z1765,Z1765⟩,⟨Z2800,(R (R Z7510 u18 18) u82 82),Z2800,Z2800⟩,Z3649⟩⟩,⟨⟨⟨Z247,(R (R Z4016 u8 8) u72 72),Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5748 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6880,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R u121 Z2982 121),Z7757,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4612,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1502,Z6085,Z1502,Z1502⟩,⟨(R (R Z2487 u104 104) u108 108),Z7024,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3234 u47 47)⟩,⟨⟨(R u71 Z764 71),(R (R Z4843 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1620,Z6454,Z1620,Z1620⟩,⟨Z2679,(R (R Z7402 u18 18) u82 82),Z2679,Z2679⟩,Z3471⟩,⟨⟨(R Z1041 u82 82),Z5190,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1867 u104 104),Z6721,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2839,(R (R Z7530 u18 18) u82 82),Z2839,Z2839⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3747,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5318,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z6728,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u103 103),(R (R Z7537 u18 18) u82 82),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5774 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R (R Z6918 u18 18) u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7772 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z621,(R Z4652 u48 48),Z621,Z621⟩,⟨Z1507,Z6098,Z1507,Z1507⟩,⟨(R u121 Z2523 121),Z7033,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u111 Z3247 111)⟩,⟨⟨Z777,(R (R (R Z4852 u8 8) u48 48) u72 72),Z777,Z777⟩,⟨Z1629,Z6470,Z1629,Z1629⟩,⟨Z2687,(R (R Z7409 u18 18) u82 82),Z2687,Z2687⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,Z5420,Z1136,Z1136⟩,⟨(R u101 Z1939 101),Z6784,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2908 u104 104),Z7637,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z443 65),Z4244,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R Z5853 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,Z6940,Z2335,Z2335⟩,⟨(R u57 Z3111 57),(R Z7813 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z674,Z4728,Z674,Z674⟩,⟨Z1526,Z6288,Z1526,Z1526⟩,⟨Z2570,(R (R Z7311 u18 18) u82 82),Z2570,Z2570⟩,Z3306⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1652,Z6545,Z1652,Z1652⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7451,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u71 Z1184 71),(R (R Z5469 u36 36) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2106 121),Z6819,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R Z7697 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4460,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1402 27),Z5994,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z6973,Z2374,Z2374⟩,Z3173⟩,⟨⟨(R u74 Z704 74),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1548,(R (R Z6357 u18 18) u82 82),Z1548,Z1548⟩,⟨Z2618,Z7347,Z2618,Z2618⟩,Z3341⟩,⟨⟨(R u91 Z971 91),(R Z5084 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6592,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7483,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨Z176,(R (R Z3979 u8 8) u72 72),Z176,Z176⟩,⟨Z1236,Z5596,Z1236,Z1236⟩,⟨(R Z2164 u108 108),Z6853,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),Z7737,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z560,(R Z4556 u36 36),Z560,Z560⟩,⟨(R u21 Z1467 21),(R (R Z6046 u18 18) u82 82),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u111 Z2424 111),Z7003,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3201⟩,⟨⟨Z725,(R (R Z4807 u8 8) u72 72),Z725,Z725⟩,⟨(R u91 Z1585 91),(R (R Z6386 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,(R Z7373 u104 104),Z2649,Z2649⟩,Z3446⟩,⟨⟨Z1022,(R Z5144 u56 56),Z1022,Z1022⟩,⟨(R Z1789 u36 36),Z6660,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2805,(R (R Z7516 u18 18) u82 82),Z2805,Z2805⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,(R Z5363 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1885 37),(R (R Z6765 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2858 u103 103),(R (R (R Z7543 u18 18) u82 82) u104 104),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1330 u10 10),(R (R Z5783 u36 36) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2296 37),Z6923,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7783,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4668 u48 48),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1511,(R (R Z6240 u18 18) u82 82),Z1511,Z1511⟩,⟨Z2537,Z7295,Z2537,Z2537⟩,Z3264⟩,⟨⟨Z789,(R (R Z4857 u8 8) u72 72),Z789,Z789⟩,⟨Z1640,Z6499,Z1640,Z1640⟩,⟨Z2691,Z7428,Z2691,Z2691⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5441,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),Z6791,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),(R Z7652 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4300 u56 56),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1389 91),(R Z5869 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6945,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u121 Z3132 121),(R Z7817 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,(R (R Z4739 u8 8) u72 72),Z681,Z681⟩,⟨Z1531,(R (R Z6296 u18 18) u82 82),Z1531,Z1531⟩,⟨Z2581,(R (R Z7317 u18 18) u82 82),Z2581,Z2581⟩,Z3310⟩,⟨⟨Z830,(R (R Z4903 u8 8) u72 72),Z830,Z830⟩,⟨Z1656,Z6558,Z1656,Z1656⟩,⟨(R u101 Z2729 101),Z7457,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5478,Z1201,Z1201⟩,⟨(R u44 Z2119 44),(R Z6831 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2944 121),Z7703,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4504,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z6014,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2378,Z6980,Z2378,Z2378⟩,Z3180⟩,⟨⟨(R u74 Z708 74),(R (R Z4784 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1553,(R (R Z6362 u18 18) u82 82),Z1553,Z1553⟩,⟨Z2624,Z7353,Z2624,Z2624⟩,Z3355⟩,⟨⟨(R u91 Z980 91),(R Z5098 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1752,(R Z6606 u104 104),Z1752,Z1752⟩,⟨Z2788,(R (R Z7501 u18 18) u82 82),Z2788,Z2788⟩,Z3635⟩⟩,⟨⟨⟨Z187,(R (R Z3992 u8 8) u72 72),Z187,Z187⟩,⟨Z1249,(R Z5670 u36 36),Z1249,Z1249⟩,⟨(R u111 Z2207 111),(R Z6861 u104 104),(R u111 Z2207 111),(R u111 Z2207 111)⟩,⟨(R u121 Z2975 121),(R Z7742 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4568 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1495 u85 85),Z6058,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z7008,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,Z3205⟩,⟨⟨(R u71 Z752 71),(R (R Z4812 u8 8) u72 72),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1592 91),(R (R Z6390 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2670 u36 36) u56 56),Z7384,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3456⟩,⟨⟨Z1034,Z5163,Z1034,Z1034⟩,⟨(R Z1817 u103 103),Z6700,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2829 u56 56),(R (R Z7521 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1103 21),(R Z5377 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1892 101),(R Z6771 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2890,(R (R Z7554 u18 18) u82 82),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4116,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u74 Z1352 74),(R Z5800 u48 48),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2310 101),Z6929,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z7791,Z3096,Z3096⟩⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨Z1515,Z6258,Z1515,Z1515⟩,⟨Z2552,(R Z7299 u104 104),Z2552,Z2552⟩,Z3277⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨Z1644,Z6510,Z1644,Z1644⟩,⟨Z2695,Z7440,Z2695,Z2695⟩,Z3539⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3835,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1147 u82 82),(R Z5457 u48 48),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6796 u18 18) u82 82),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u121 Z2932 121),(R Z7664 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4380,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1394,Z5956,Z1394,Z1394⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6950 u18 18) u82 82),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 Z3142 121),Z7851,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z691,(R (R Z4749 u8 8) u72 72),Z691,Z691⟩,⟨Z1536,Z6312,Z1536,Z1536⟩,⟨(R Z2591 u82 82),Z7334,(R Z2591 u82 82),(R Z2591 u82 82)⟩,Z3314⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4963,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6568,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),(R Z7462 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5485,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2131 44),Z6839,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2948 57),(R Z7709 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4524,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),Z6022,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u111 Z2409 111),Z6986,(R u111 Z2409 111),(R u111 Z2409 111)⟩,Z3192⟩,⟨⟨Z712,(R (R (R Z4795 u8 8) u56 56) u72 72),Z712,Z712⟩,⟨(R u27 Z1560 27),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2632,Z7360,Z2632,Z2632⟩,Z3373⟩,⟨⟨Z995,Z5116,Z995,Z995⟩,⟨Z1761,(R Z6617 u104 104),Z1761,Z1761⟩,⟨Z2794,(R (R Z7506 u18 18) u82 82),Z2794,Z2794⟩,Z3642⟩⟩,⟨⟨⟨Z191,(R (R Z4008 u8 8) u72 72),Z191,Z191⟩,⟨(R Z1253 u72 72),(R Z5728 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2227 44),Z6872,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2979 121),(R Z7747 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4584 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1499 u85 85),(R Z6070 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u111 Z2465 111),(R Z7014 u104 104),(R u111 Z2465 111),(R u111 Z2465 111)⟩,Z3209⟩,⟨⟨(R u111 (R u71 Z759 71) 111),(R (R Z4835 u8 8) u72 72),(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨Z1608,(R (R Z6398 u18 18) u82 82),Z1608,Z1608⟩,⟨Z2676,(R (R Z7399 u18 18) u82 82),Z2676,Z2676⟩,Z3465⟩,⟨⟨(R Z1038 u82 82),(R Z5187 u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1860,Z6716,Z1860,Z1860⟩,⟨Z2834,(R (R Z7527 u18 18) u82 82),Z2834,Z2834⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R Z5404 u56 56),Z1110,Z1110⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6778,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2898,(R (R Z7562 u18 18) u82 82),Z2898,Z2898⟩⟩,⟨⟨(R Z429 u10 10),Z4180,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1379 91),(R Z5813 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6935,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,⟨(R Z3102 u108 108),(R Z7805 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4712 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1519,(R Z6264 u104 104),Z1519,Z1519⟩,⟨(R Z2564 u18 18),Z7305,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3299⟩,⟨⟨Z813,(R (R (R Z4887 u8 8) u48 48) u72 72),Z813,Z813⟩,⟨Z1648,Z6534,Z1648,Z1648⟩,⟨Z2699,(R Z7445 u104 104),Z2699,Z2699⟩,Z3550⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3843,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1152 21),Z5463,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),(R (R Z6802 u18 18) u82 82),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),Z7688,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z504 74),Z4428,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1398 27),Z5982,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R (R Z6956 u18 18) u82 82),Z2367,Z2367⟩,Z3155⟩,⟨⟨Z700,(R (R Z4756 u8 8) u72 72),Z700,Z700⟩,⟨Z1542,Z6328,Z1542,Z1542⟩,⟨Z2600,Z7341,Z2600,Z2600⟩,Z3319⟩,⟨⟨(R u27 Z954 27),(R Z5039 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6572 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7467 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3883,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1228,(R Z5491 u48 48),Z1228,Z1228⟩,⟨Z2160,Z6846,Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z7721,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4540 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1447,Z6040,Z1447,Z1447⟩,⟨(R u111 Z2415 111),Z6995,(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3196⟩,⟨⟨(R u74 Z716 74),(R (R Z4802 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1570 27),(R (R Z6378 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,Z7366,Z2642,Z2642⟩,Z3380⟩,⟨⟨Z1009,(R Z5134 u56 56),Z1009,Z1009⟩,⟨Z1782,(R Z6622 u104 104),Z1782,Z1782⟩,⟨Z2801,(R (R Z7511 u18 18) u82 82),Z2801,Z2801⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4020 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5757 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R u44 Z2246 44) u48 48),Z6881,(R (R u44 Z2246 44) u48 48),(R (R u44 Z2246 44) u48 48)⟩,⟨Z2998,Z7758,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z603 74),Z4616,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1503,Z6086,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z7025,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u111 (R u71 Z765 71) 111),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨Z1621,Z6456,Z1621,Z1621⟩,⟨Z2681,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2681,Z2681⟩,Z3472⟩,⟨⟨(R u21 Z1044 21),Z5213,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1868 u108 108),Z6722,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2841,(R (R (R Z7531 u18 18) u82 82) u104 104),Z2841,Z2841⟩,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31344 ok31344)
