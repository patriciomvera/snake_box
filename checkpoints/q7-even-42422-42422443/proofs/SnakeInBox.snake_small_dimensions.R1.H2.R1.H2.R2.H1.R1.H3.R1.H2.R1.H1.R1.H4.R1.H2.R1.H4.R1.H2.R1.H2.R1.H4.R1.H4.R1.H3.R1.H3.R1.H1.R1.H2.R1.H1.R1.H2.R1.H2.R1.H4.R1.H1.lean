import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s34987 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 990895281644470286) (lf 90117)) (node (lf 2751782949) (lf 1035940071326973957) (lf 2751782949) (lf 2751782949)) (node (lf 12248998395249496195084) (lf 8412643126002923978782) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941707) (lf 8486466156383682871372) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 95666437472284) (lf 90170288537626) (lf 1812045835)) (node (lf 105015105872015) (lf 1080989263820882020) (lf 105015105872015) (lf 105015105872015)) (node (lf 132505178595473) (lf 927853678659469356) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367650955440) (lf 9150621011627589025888) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1812127763) (lf 112155286667269) (lf 101166881374256) (lf 1812127763)) (node (lf 34638710399003) (lf 126450682724380) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 963865983809404974) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136904835801273) (lf 1044959919126413348) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025429) (lf 123154362794036) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 86865042833438) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 918836583665713206) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473693) (lf 7010438364923710062604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3539303) (lf 7010501419716539875348) (lf 1597579)) (node (lf 15637749925) (lf 1035941170838618117) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 1116979577060278302) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194605) (lf 8265105228598277226574) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 9060433948) (lf 127553684439066) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 86864371630108) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761491) (lf 1035945568885194796) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 1022418279878557708) (lf 2007219) (lf 2007219))) (node (node (lf 10182836931263069331460) (lf 126450682658821) (lf 127555160834096) (lf 10182836931263069331460)) (node (lf 9224227824150620029082) (lf 963872580610506780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6107586635) (lf 102258474139700) (lf 6107586635) (lf 6107586635)) (node (lf 139104127525053) (lf 1022435874480783408) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228112407) (lf 102263507337270) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 7600842271570151194654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1008923970718318646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440943) (lf 7231916387398939181068) (lf 3440943) (lf 3440943)))) (node (node (node (lf 319495) (lf 3391859) (lf 990895282047123476) (lf 319495)) (node (lf 12550758539) (lf 1117010364258517078) (lf 12550758539) (lf 12550758539)) (node (lf 5302181903) (lf 95661135872044) (lf 5302181903) (lf 5302181903)) (node (lf 925807) (lf 9298239990318203011150) (lf 925807) (lf 925807))) (node (node (lf 96217938927759) (lf 86870344515614) (lf 7969840206738331500580) (lf 96217938927759)) (node (lf 102266595197074) (lf 3490021404) (lf 102266595197074) (lf 102266595197074)) (node (lf 16443285653) (lf 1135043453861691436) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 1044959917650018318) (lf 8389566517) (lf 8389566517))) (node (node (lf 963857191810515078) (lf 918829986595848197) (lf 114361826410556) (lf 963857191810515078)) (node (lf 16912982202) (lf 1008919572671741980) (lf 16912982202) (lf 16912982202)) (node (lf 745559) (lf 112156226453556) (lf 745559) (lf 745559)) (node (lf 3260681) (lf 15235268670) (lf 3260681) (lf 3260681))) (node (node (lf 123155906756752) (lf 138546787041285) (lf 123155906756752) (lf 123155906756752)) (node (lf 5973286983) (lf 1134993975837884446) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 8265060181606887161914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 8560172032700990390284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187975) (lf 3473789) (lf 90170020102166) (lf 1187975)) (node (lf 1433647) (lf 138547391594586) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 138546787024940) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 1135030259721961562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 1035914782559158277) (lf 8560118003799113007142) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 918829986595848220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 1080959575597170734) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 15234924564) (lf 7986798679) (lf 7986798679))) (node (node (lf 1777817) (lf 3624304645) (lf 14765555780) (lf 1777817)) (node (lf 12819341489) (lf 131948912263196) (lf 12819341489) (lf 12819341489)) (node (lf 811075) (lf 131948912263220) (lf 811075) (lf 811075)) (node (lf 3227925) (lf 15235481688) (lf 3227925) (lf 3227925))) (node (node (lf 125355399856260) (lf 1026922978682372154) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638077641) (lf 8486340030305348829214) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579047833768) (lf 1135009369000984634) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227975) (lf 7010456380421731205134) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 107761669537806) (lf 286739)) (node (lf 3288670245) (lf 1117004865827602437) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 9298086841542593069086) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 1035940071327088716) (lf 1958091) (lf 1958091))) (node (node (lf 11476770955) (lf 3489890311) (lf 96767358402586) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1135032459349426276) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1035940071326973996) (lf 132506252353737) (lf 132506252353737)) (node (lf 958515) (lf 9298276029010826690656) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 113258623778860) (lf 990896383437815856) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 102258474139676) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564384921) (lf 1008901980485795886) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 1022418281623388198) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1279055281468424204) (lf 125353386082356) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11953832472922519257092) (lf 963857187447603230) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 57731273252903) (lf 1116994970222805046) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326245) (lf 6789095450437302304780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 6789149498030877360148) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 1135020364721520718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132676) (lf 8855446048566051340318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 9298122896727891165262) (lf 8389501005) (lf 8389501005))) (node (node (lf 79174300680324) (lf 125351036682245) (lf 6789194542823244169252) (lf 79174300680324)) (node (lf 11879702673) (lf 837756396002066460) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 126450683035692) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 1022435872064864268) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 131950321729580) (lf 990896383974686776) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 1080966172666970140) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 126450682740788) (lf 16980386013) (lf 16980386013)) (node (lf 1139548160517701820) (lf 1022420481854636088) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12819095707) (lf 117656670355510) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 8486285987109820284958) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 125351037190198) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 7231952416195958210572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3252619) (lf 104463537258516) (lf 1368199)) (node (lf 24741897609229) (lf 123154228576346) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 1008901980485435436) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 1117010363385856086) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 927828393717252126) (lf 107763145932836) (lf 113810124955787)) (node (lf 33538661720085) (lf 113254932512796) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070428668052) (lf 1008901980485484590) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2040053) (lf 1130488178797658132) (lf 2040053) (lf 2040053))) (node (node (lf 5972893719) (lf 963865986829303854) (lf 14765490236) (lf 5972893719)) (node (lf 4228341807) (lf 1117005965339246620) (lf 4228341807) (lf 4228341807)) (node (lf 712735) (lf 113255738097716) (lf 712735) (lf 712735)) (node (lf 3195149) (lf 1022431477910601798) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 927843786745823290) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 963857187447685150) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915945) (lf 7896134307331279798330) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440955) (lf 118756651761676) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1187973) (lf 3383707) (lf 7010609507207108591638) (lf 1187973)) (node (lf 26941189316623) (lf 1035951066443415557) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 6040240172) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225344864161882050265136) (lf 1135032458745249882) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187983) (lf 1116979577059786757) (lf 103365233573926) (lf 1187983)) (node (lf 31339772813337) (lf 1008901980485435420) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 837765194242801710) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 124809334931478) (lf 16712130775) (lf 16712130775))) (node (node (lf 50029859676187) (lf 112155286732805) (lf 14765572166) (lf 50029859676187)) (node (lf 1564849) (lf 1035951066443415580) (lf 1564849) (lf 1564849)) (node (lf 1859747) (lf 1035951066443415604) (lf 1859747) (lf 1859747)) (node (lf 3211543) (lf 15571116136) (lf 3211543) (lf 3211543))) (node (node (lf 88858040197222780681601030) (lf 1080966174076698682) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107537483) (lf 7600977379558972555294) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 9150593969139103825978) (lf 893003) (lf 893003)) (node (lf 3457357) (lf 90169483231246) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 14765113358) (lf 1204357)) (node (lf 7046832169) (lf 963883578881130574) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8486466131094915432478) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 8486511192379956658252) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 102263507337244) (lf 103364428267546) (lf 13624270987)) (node (lf 1450033) (lf 1117019160351539302) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906966672) (lf 963883575726948396) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811091) (lf 9298240003512342544486) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 6040158213) (lf 8560172052492199690288) (lf 12013756563)) (node (lf 105016045559963) (lf 6040240156) (lf 105016045559963) (lf 105016045559963)) (node (lf 136903762043033) (lf 1135002771931217966) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056379) (lf 1022435873809694758) (lf 2056379) (lf 2056379))) (node (node (lf 17044242358287) (lf 131948911951877) (lf 17044242358287) (lf 17044242358287)) (node (lf 125907840311491) (lf 1035914782559272990) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777095) (lf 1008918473160097846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 6789140486433576091660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 303109) (lf 3285391) (lf 91269397528596) (lf 303109)) (node (lf 3959791659) (lf 117656804606038) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 9150611968144450551838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980517101) (lf 1117005965339344974) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 131948911755269) (lf 6936804524210208047140) (lf 1171471)) (node (lf 16174686353) (lf 86867458637852) (lf 16174686353) (lf 16174686353)) (node (lf 14832836805) (lf 1026943867054456876) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 16845471756) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 138546786959365) (lf 7231979464182001549372) (lf 87421443301523)) (node (lf 33539064438813) (lf 112156226453532) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510305367) (lf 927843783054671924) (lf 6510305367) (lf 6510305367)) (node (lf 3195139) (lf 15235219512) (lf 3195139) (lf 3195139))) (node (node (lf 87421577519247) (lf 123154362794038) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023044291) (lf 86865042898974) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1026943867054456886) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 7969840193544191967244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3449251) (lf 107762072190996) (lf 598023)) (node (lf 59926672416781) (lf 125353386082394) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071971074416656582) (lf 112155286732844) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194343) (lf 8855446079352376918102) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600770206283894702214) (lf 963857190736281630) (lf 6789194543922755797030) (lf 7600770206283894702214)) (node (lf 93091568007182266614972436) (lf 125351036813340) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 837765192095285294) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 1022418280415428628) (lf 2023543) (lf 2023543))) (node (node (lf 10268893333) (lf 1008901983103090734) (lf 108864402407486) (lf 10268893333)) (node (lf 4228309023) (lf 1026938369496236060) (lf 4228309023) (lf 4228309023)) (node (lf 193520556769360) (lf 1135020364117164084) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162383) (lf 15235334214) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 102260621656069) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1080950779504148510) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 9298086856935755857978) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309887) (lf 7010429358823966933006) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1253521) (lf 3506559) (lf 104463671476246) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1117015861816655968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298454544) (lf 927843783054671916) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507191877809) (lf 1117024657037197402) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 3490021381) (lf 108862791794726) (lf 11879456909)) (node (lf 66524279119913) (lf 1135002771930857500) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108004270019068054) (lf 9297996778346138517550) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 1022431474957811738) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85232590831888008332066826) (lf 117656670355508) (lf 127557308317776) (lf 85232590831888008332066826)) (node (lf 1515697) (lf 1035953265466703900) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280612) (lf 1035953265466703924) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326231) (lf 990869992742436876) (lf 3326231) (lf 3326231))) (node (node (lf 127005338443943) (lf 927853682350473292) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 8412634118803669221406) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 927853679464792140) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 6936768483318561112078) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 6789095454835348815892) (lf 1204359)) (node (lf 12416524455) (lf 113258758094926) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1008893184392773662) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 8855464088253328293964) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 113258757996572) (lf 107762474844186) (lf 1155085)) (node (lf 62125695688721) (lf 1135039055815114757) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107619411) (lf 1080977167783411756) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1130488178260787212) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 123154228576300) (lf 8560226095687728234544) (lf 29139004497941)) (node (lf 105015911276715) (lf 136347495350300) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 8855464071760653877294) (lf 16711884953) (lf 16711884953)) (node (lf 208915598835772) (lf 1022418282294476848) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 2080595983) (lf 136347495333895) (lf 2080595983) (lf 2080595983)) (node (lf 8412634141899923931268) (lf 783713200071098398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 113255738097718) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 90169349013516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1351813) (lf 3457393) (lf 990893083023835156) (lf 1351813)) (node (lf 11745452195) (lf 1035945570965700694) (lf 11745452195) (lf 11745452195)) (node (lf 44535523106831) (lf 9150666011339979096094) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 9150593980134220103758) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370723237347941498886) (lf 138547391594524) (lf 990893084097576996) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 1080950779503951900) (lf 3959857203) (lf 3959857203)) (node (lf 14564237461) (lf 1135030259721961516) (lf 14564237461) (lf 14564237461)) (node (lf 8389599349) (lf 1022408384407977998) (lf 8389599349) (lf 8389599349))) (node (node (lf 711652314142883974) (lf 95666571739182) (lf 104466221613116) (lf 711652314142883974)) (node (lf 68723570810925) (lf 1080976068271767580) (lf 68723570810925) (lf 68723570810925)) (node (lf 794711) (lf 1080966172666970164) (lf 794711) (lf 794711)) (node (lf 3383707) (lf 1022431477373730878) (lf 3383707) (lf 3383707))) (node (node (lf 15100797073) (lf 126452897726518) (lf 15100797073) (lf 15100797073)) (node (lf 8486466154191170060422) (lf 86867458818078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 1117019159478976566) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 8560145011103226118156) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598041) (lf 3375485) (lf 84672461881366) (lf 598041)) (node (lf 90673421184014633310388236) (lf 131950321729626) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071971074416623758) (lf 123151745187884) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 9298239994716249522262) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1008893186875850782) (lf 8560081975002093977638) (lf 1187857)) (node (lf 31339772698647) (lf 138546786959388) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839151175) (lf 95663551856686) (lf 5839151175) (lf 5839151175)) (node (lf 8121147447) (lf 1022431474555158548) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253525) (lf 1080959577006932014) (lf 127556100358206) (lf 1253525)) (node (lf 12819325087) (lf 1135024762163740700) (lf 12819325087) (lf 12819325087)) (node (lf 15101272273) (lf 1135024762163740724) (lf 15101272273) (lf 15101272273)) (node (lf 3293455) (lf 13959454800) (lf 3293455) (lf 3293455))) (node (node (lf 88253503491431971867082756) (lf 1008908580038639674) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 7600896314765679738910) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063176) (lf 1008908577555562554) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227973) (lf 7305586271203111387150) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646745) (lf 138547525812229) (lf 14765178902) (lf 1646745)) (node (lf 97318524477583) (lf 1135030260460388448) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 1026922976333217836) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085498367919587536) (lf 8855464099248444571744) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027202705) (lf 3624239109) (lf 6936804530807277813808) (lf 14027202705)) (node (lf 16711622825) (lf 117653515960348) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 8412634127599762243630) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 1022413883442593828) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 102265185853586) (lf 6040223751) (lf 102265185853586) (lf 102265185853586)) (node (lf 5570601027) (lf 1117019159478976540) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 1080990361923141684) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277083) (lf 6789068428839538032652) (lf 3277083) (lf 3277083))) (node (node (lf 1035920284480454790) (lf 112156226453511) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 9298077834343338311710) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164704931299370) (lf 9150512914241415659596) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3227993) (lf 96766553096206) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 103363622961166) (lf 155659)) (node (lf 3288670247) (lf 1035940073407561804) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 8486430102297896402974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941675) (lf 8855401037858544992332) (lf 1941675) (lf 1941675))) (node (node (lf 1812062219) (lf 95666571690012) (lf 7010510430214329516058) (lf 1812062219)) (node (lf 131403384938639) (lf 1117018059967332357) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 963882476215304236) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085497268139327664) (lf 9298194964217533874272) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10134659219) (lf 112159112134700) (lf 990895283926171696) (lf 10134659219)) (node (lf 34638576050203) (lf 131948911951900) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272279) (lf 8265105211006091182126) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933528) (lf 15235055652) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537051025421) (lf 125351036878853) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 837756396002181150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 102260621656118) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490077) (lf 990874390789013516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3260777) (lf 990882087907393556) (lf 1335443)) (node (lf 12416589993) (lf 1080977169192976462) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 1134993975838195742) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 8412679181188222074958) (lf 8389501029) (lf 8389501029))) (node (node (lf 80999653353768227677749252) (lf 123151744991237) (lf 6936723459416915230756) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 783713199668314140) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 1135024762163740716) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 1022421578413490188) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 126452763508780) (lf 7010609525898806263864) (lf 83572884127876)) (node (lf 9224227824150619963546) (lf 102260621656092) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6107586587) (lf 112155286749236) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703836) (lf 11811971120) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228112399) (lf 112159112134710) (lf 4228112399) (lf 4228112399)) (node (lf 98531217821735768226848774) (lf 7895990176750040891422) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1035945568885194806) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 990888684440387596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 581639) (lf 3424627) (lf 103364025614356) (lf 581639)) (node (lf 837765199679471754) (lf 1135024762163740677) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300615) (lf 837765192095219756) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1008923970718351446) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124972175) (lf 86870478733342) (lf 990895283120865316) (lf 113810124972175)) (node (lf 33538930286629) (lf 3624239132) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691524) (lf 95661135921198) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852564533) (lf 15234875406) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 918829990421299246) (lf 990910677894496316) (lf 1253401)) (node (lf 1564735) (lf 1026933971449659420) (lf 1564735) (lf 1564735)) (node (lf 745551) (lf 1008918473160097844) (lf 745551) (lf 745551)) (node (lf 3293449) (lf 16845881406) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 138547391594550) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 837756396002263070) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 8412634134196832010298) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309881) (lf 990900779068473356) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253511) (lf 3506557) (lf 91269531746326) (lf 1253511)) (node (lf 26941189349415) (lf 1026943867054456837) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192783) (lf 102258474139692) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 1035953265466703962) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957261) (lf 1035914784640122910) (lf 101166210285606) (lf 5435957261)) (node (lf 93696104730988573316399126) (lf 927837185984806940) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1116988373153005614) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 16845537300) (lf 7986798647) (lf 7986798647))) (node (node (lf 14564139161) (lf 8925921332) (lf 127556503011396) (lf 14564139161)) (node (lf 1564861) (lf 136347495645212) (lf 1564861) (lf 1564861)) (node (lf 1876195) (lf 136347495645236) (lf 1876195) (lf 1876195)) (node (lf 3277077) (lf 16846094424) (lf 3277077) (lf 3277077))) (node (node (lf 125355601207428) (lf 1035930177802911802) (lf 125355601207428) (lf 125355601207428)) (node (lf 15638143177) (lf 8855274911780210950174) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052578913616040) (lf 8412724206189379584058) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260743) (lf 990876589946519566) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 108861181181966) (lf 548899)) (node (lf 3825541157) (lf 1117004866700378188) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301387) (lf 963857187716382750) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 1080976068271882316) (lf 1958059) (lf 1958059))) (node (node (lf 13624254603) (lf 9060122652) (lf 990893083426488346) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1135032459483644004) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 1080976068271767596) (lf 132506252353681) (lf 132506252353681)) (node (lf 974947) (lf 9150621013826612281444) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 117656670355500) (lf 104465416306736) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 112155286749212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709622509769) (lf 1026916379263713326) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531562716496056) (lf 1022421580158320678) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10478020865789331144716) (lf 126450682724357) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940561512800755716) (lf 86867458752542) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1135009369000722486) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 990876589812301836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3457387) (lf 7010510426915794632724) (lf 1089541)) (node (lf 1400875) (lf 117653784674309) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 9150593953745941037086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 1008919572671840334) (lf 8389500973) (lf 8389500973))) (node (node (lf 918813498284261508) (lf 125353251864604) (lf 990888686051000356) (lf 918813498284261508)) (node (lf 16174686383) (lf 918821190502694940) (lf 16174686383) (lf 16174686383)) (node (lf 14832836819) (lf 131948912263212) (lf 14832836819) (lf 14832836819)) (node (lf 2056419) (lf 124809334849548) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 136347495268357) (lf 104465953177656) (lf 84023517438318590189256710)) (node (lf 33539064504365) (lf 1116994970222805020) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218701) (lf 131948911968308) (lf 139103322218701) (lf 139103322218701)) (node (lf 9335178535360133824700) (lf 1022421581366280248) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546511) (lf 8926216246) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 8855220868584682405918) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 131948912263222) (lf 62129454243913) (lf 62129454243913)) (node (lf 3260721) (lf 990893082486964236) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3375481) (lf 7305793440084505690132) (lf 1630343)) (node (lf 33538393350181) (lf 123154362794074) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 1080959575597105196) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 1135024762163773526) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198697611) (lf 963857187447488517) (lf 114360215797796) (lf 113811198697611)) (node (lf 93089501971846011145191444) (lf 117653515894812) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269451923604) (lf 1026916379263402030) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549861) (lf 1022407285298987028) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825410069) (lf 95666437832750) (lf 127555966140476) (lf 3825410069)) (node (lf 4228341791) (lf 1135020364117164060) (lf 4228341791) (lf 4228341791)) (node (lf 647199) (lf 1008919572671742004) (lf 647199) (lf 647199)) (node (lf 3244301) (lf 1022435875957178438) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 963872580610506757) (lf 12013838499) (lf 12013838499)) (node (lf 5973352521) (lf 86867458834462) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803301) (lf 927843783860142138) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473723) (lf 14765096972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1253509) (lf 3408255) (lf 990895282181341206) (lf 1253509)) (node (lf 34637904994319) (lf 1035951068523839584) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843418129) (lf 123151745204268) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 1080990361923141722) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11879456911) (lf 1116979577932939294) (lf 7231979452087373643814) (lf 11879456911)) (node (lf 66524279136309) (lf 1026916379263352860) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 8264979110216524578862) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 15234940950) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738724379) (lf 112159112134708) (lf 127556637229126) (lf 50031738724379)) (node (lf 12685090993) (lf 1080987063388209180) (lf 12685090993) (lf 12685090993)) (node (lf 1876069) (lf 1080987063388209204) (lf 1876069) (lf 1876069)) (node (lf 3227927) (lf 16846225512) (lf 3227927) (lf 3227927))) (node (node (lf 88859811084653856798556166) (lf 1116994970222804997) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 7896125284738862252062) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 9298167921729048674362) (lf 892971) (lf 892971)) (node (lf 3490125) (lf 6936723447322287325198) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 127552879132686) (lf 1335429)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 8855401012569777553438) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 8855446073854818779212) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 112155286536197) (lf 990896381961420826) (lf 11476885643)) (node (lf 26941189365777) (lf 1135033558256893957) (lf 26941189365777) (lf 26941189365777)) (node (lf 8855446076609906933904) (lf 113255738097708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811059) (lf 9298276032309361573990) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 8926216236) (lf 107763951239216) (lf 14161240211)) (node (lf 103916399648939) (lf 123151745204252) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 8855446057362144362542) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 1044959919260631078) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870935) (lf 131950321729588) (lf 34636696870935) (lf 34636696870935)) (node (lf 15369543875) (lf 1080950779504066590) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777063) (lf 1026932871938015286) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326247) (lf 6936714439023520940044) (lf 3326247) (lf 3326247)))) (node (node (node (lf 565253) (lf 3375473) (lf 990888684977258516) (lf 565253)) (node (lf 3020251147) (lf 1008923973201428566) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898083468) (lf 9298185920734395400222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177933) (lf 1135020364117262414) (lf 16175177933) (lf 16175177933))) (node (node (lf 43433863667727) (lf 131950321729564) (lf 7010591500505180471332) (lf 43433863667727)) (node (lf 1080961229026295952) (lf 1008893184392282140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16443482329) (lf 1035951066443415596) (lf 16443482329) (lf 16443482329)) (node (lf 1728691) (lf 1022398488803180558) (lf 1728691) (lf 1728691))) (node (node (lf 118207768879251) (lf 138547391594540) (lf 7305766440476973973564) (lf 118207768879251)) (node (lf 68723570860077) (lf 1008918473160097820) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305359) (lf 102260621656116) (lf 6510305359) (lf 6510305359)) (node (lf 3416479) (lf 16845832248) (lf 3416479) (lf 3416479))) (node (node (lf 855771350710796430) (lf 125353251864630) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023109831) (lf 837756396002246686) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642313) (lf 1080987063388209206) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473717) (lf 990895281510252556) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204817) (lf 3473785) (lf 114359142055956) (lf 204817)) (node (lf 33538124849165) (lf 126450683035653) (lf 33538124849165) (lf 33538124849165)) (node (lf 936862535504150670) (lf 113254932578348) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194319) (lf 9150593984532266614870) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 86867458637829) (lf 6936768496512700645414) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 126450682658844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401671) (lf 918829986595913774) (lf 5973401671) (lf 5973401671)) (node (lf 991351) (lf 1022420479438716948) (lf 991351) (lf 991351))) (node (node (lf 1253527) (lf 1026916381478387758) (lf 114361960628286) (lf 1253527)) (node (lf 4228243487) (lf 1035945568885194780) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 117653784674356) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211535) (lf 16845946950) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 102263507599418) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399367) (lf 1116979577059983390) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 963872580879171642) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 990873291411587086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1384593) (lf 3539327) (lf 108861718052886) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1117015861950873696) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085573325) (lf 963872580610506796) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057856721) (lf 1135039055815114842) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14026940557) (lf 8925904940) (lf 114360350015526) (lf 14026940557)) (node (lf 11511025036863824265240) (lf 3624304668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9076770979996205891734) (lf 7600977388355065577518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 1130517866014703642) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 102815008776339) (lf 117656804573236) (lf 14765719640) (lf 102815008776339)) (node (lf 104466222612656) (lf 1080989262411497500) (lf 104466222612656) (lf 104466222612656)) (node (lf 107598382910851810972958756) (lf 1080989262411497524) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162395) (lf 78074720927756) (lf 3162395) (lf 3162395))) (node (node (lf 127005338427555) (lf 963882479369502796) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 8486421095098641645598) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 8265069198701746569292) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 7010555459613533536270) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 8559982885914686996500) (lf 1335431)) (node (lf 15637749927) (lf 1008919575154917454) (lf 15637749927) (lf 15637749927)) (node (lf 130306960662733) (lf 1026907583170691102) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 9150611993433217990732) (lf 7584194661) (lf 7584194661))) (node (node (lf 24740957888523) (lf 117656804573212) (lf 114359544709146) (lf 24740957888523)) (node (lf 62125695672361) (lf 1135039056419192944) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151171) (lf 1135020364117164076) (lf 5839151171) (lf 5839151171)) (node (lf 2056437) (lf 1022407284762116108) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 123154362794028) (lf 114361021104176) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 138546787041308) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 8855473078959908634670) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915598770236) (lf 1022421580829409328) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 4228112411) (lf 138546787024901) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 783713200205316126) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1008919572671742006) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 7010510422517748121612) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1613957) (lf 3482023) (lf 8560117993903508357140) (lf 1613957)) (node (lf 12550791339) (lf 1035945571099918422) (lf 12550791339) (lf 12550791339)) (node (lf 5436465167) (lf 9298239963929923944478) (lf 5436465167) (lf 5436465167)) (node (lf 1135039063399366860) (lf 9298167932724164952142) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 81605370723245044590043142) (lf 783713199668314117) (lf 8560118002699601379364) (lf 81605370723245044590043142)) (node (lf 3959873587) (lf 1116979577059786780) (lf 3959873587) (lf 3959873587)) (node (lf 16443449493) (lf 1135032458745249836) (lf 16443449493) (lf 16443449493)) (node (lf 8121131109) (lf 1022413881966198798) (lf 8121131109) (lf 8121131109))) (node (node (lf 7895918115861830975622) (lf 95666437537838) (lf 107764756545596) (lf 7895918115861830975622)) (node (lf 68723570810909) (lf 1117004865827602460) (lf 68723570810909) (lf 68723570810909)) (node (lf 794703) (lf 1135009369000722484) (lf 794703) (lf 794703)) (node (lf 3178761) (lf 1022435875420307518) (lf 3178761) (lf 3178761))) (node (node (lf 1843359) (lf 131950321729590) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 1008893184392462366) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 7600977394952135344186) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473719) (lf 104463000387596) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598057) (lf 3391869) (lf 6125057705276382412822) (lf 598057)) (node (lf 90673421238059478307651596) (lf 136347495645189) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1071970524325265550) (lf 125351036878892) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 1026943867054456922) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 1008893184392282119) (lf 96768163708966) (lf 1140973581)) (node (lf 34638307581975) (lf 95661001654300) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1008901980485500974) (lf 47834326425623) (lf 47834326425623)) (node (lf 974951) (lf 1022435872601735188) (lf 974951) (lf 974951))) (node (node (lf 12416393365) (lf 1116988374025961518) (lf 108864805060676) (lf 12416393365)) (node (lf 12819226783) (lf 123151745499164) (lf 12819226783) (lf 12819226783)) (node (lf 123709823844560) (lf 123151745499188) (lf 123709823844560) (lf 123709823844560)) (node (lf 3326223) (lf 15235416144) (lf 3326223) (lf 3326223))) (node (node (lf 92370051022980) (lf 1008908580172857402) (lf 92370051022980) (lf 92370051022980)) (node (lf 14564270277) (lf 7896044219945569435678) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063144) (lf 1035930175722438714) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 82472901722126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646761) (lf 86870478536732) (lf 127553416003606) (lf 1646761)) (node (lf 131403519221927) (lf 1035953265466703877) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178595529) (lf 1080966172666970156) (lf 132505178595529) (lf 132505178595529)) (node (lf 1085498367919587504) (lf 9150612004428334268512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1204243) (lf 8925921324) (lf 7231952435987167510576) (lf 1204243)) (node (lf 16711622809) (lf 6040223772) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 8855355985369596788782) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 1022418281489170468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102265185853578) (lf 9060433972) (lf 102265185853578) (lf 102265185853578)) (node (lf 13356277955) (lf 1117024657037197340) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 1117019159478976564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375389) (lf 8559955859918876213260) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583082487942) (lf 1008918475643289676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 42336231399437) (lf 7896134291938117009438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 963882476483821644) (lf 1958125) (lf 1958125)) (node (lf 3277145) (lf 990893082621181966) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286731) (lf 3490139) (lf 990896381156114446) (lf 286731)) (node (lf 3825541159) (lf 1080976068271767557) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 8855364983772758523934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958115) (lf 1008918473160212556) (lf 1958115) (lf 1958115))) (node (node (lf 9597722763) (lf 3489890309) (lf 91269800181786) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1117018060839911524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353741) (lf 112156226453548) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 9150666047623862812768) (lf 974965) (lf 974965))) (node (node (lf 10403094675) (lf 112155286667271) (lf 8560136023695180660784) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 136347495333916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14564384969) (lf 8855401021365870575662) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521933496) (lf 16845668388) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 125353251864628) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 918821190502809630) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1008908577555300406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 82472767504396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3309929) (lf 8560027921910960783380) (lf 1597587)) (node (lf 15637815465) (lf 1080977169327194190) (lf 15637815465) (lf 15637815465)) (node (lf 130305886822541) (lf 8412724190796216795166) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 8486466157483194499150) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000833945388945089052676) (lf 123151744991239) (lf 7010510435711887654948) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 86864908501020) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728659) (lf 123151745499180) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 1022425976460066828) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 126452897726508) (lf 990895284463042616) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1008908577555300380) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558295504352788506) (lf 6040240180) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1139548161054703804) (lf 15235153968) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671579287) (lf 113258623778870) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 783713202621235230) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129454243941) (lf 1117010363385823286) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178801) (lf 8560081960708442816524) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1171591) (lf 3473779) (lf 990896381558767636) (lf 1171591)) (node (lf 26941055131685) (lf 1135024762768031830) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858300559) (lf 918829986595848236) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1026938369496268886) (lf 7584210991) (lf 7584210991))) (node (node (lf 113811198713999) (lf 837756401035460638) (lf 103365099356196) (lf 113811198713999)) (node (lf 33538930286613) (lf 102258474057756) (lf 33538930286613) (lf 33538930286613)) (node (lf 990910679371776148) (lf 837765192095268910) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980582645) (lf 16845488142) (lf 16980582645) (lf 16980582645))) (node (node (lf 1677910037) (lf 927837189676056622) (lf 118759872987196) (lf 1677910037)) (node (lf 34638576148527) (lf 1035941170838618140) (lf 34638576148527) (lf 34638576148527)) (node (lf 745503) (lf 1026932871938015284) (lf 745503) (lf 745503)) (node (lf 3326217) (lf 15235317828) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 918836583665713157) (lf 2886000675) (lf 2886000675)) (node (lf 5436416069) (lf 918821190502891550) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 8855355991966666555450) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359035) (lf 114358605185036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3539325) (lf 96767089967126) (lf 1384583)) (node (lf 34637904994347) (lf 1026943869269082208) (lf 34637904994347) (lf 34637904994347)) (node (lf 53331750395977) (lf 112155286749228) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1080989262411497562) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 1035914782559158279) (lf 7010609516003201613862) (lf 5436219409)) (node (lf 1515577) (lf 963865983540641820) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1135002771930923054) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 1022425977131155478) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 102258474123269) (lf 114362497499206) (lf 1269787)) (node (lf 12819308721) (lf 138546787336220) (lf 12819308721) (lf 12819308721)) (node (lf 1892579) (lf 138546787336244) (lf 1892579) (lf 1892579)) (node (lf 3293461) (lf 1859804) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 1035930177937129530) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9150422816960100646942) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 8486511182484352008250) (lf 909421) (lf 909421)) (node (lf 3342663) (lf 84671925010446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 114358739402766) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1135019264605519877) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8265105202209998159902) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1117004865827717196) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 3624108037) (lf 101165404979226) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1080990361923141637) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966728) (lf 1117004865827602476) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 9298194966416557129828) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 117653515894791) (lf 7674728336952530599984) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 113254932594716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136904298930391) (lf 1080959575597465646) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 1022425978204897318) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1279055281468375052) (lf 126452763508788) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 13490495683) (lf 1008893184392396830) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798886) (lf 927853678659469366) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 8559982881516640485388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106501) (lf 3506539) (lf 7231871355800711905300) (lf 106501)) (node (lf 3154485291) (lf 117656670388310) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 9298167906335885885470) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1026933971449757774) (lf 7315497005) (lf 7315497005))) (node (node (lf 112159649513604) (lf 126450682527749) (lf 8560081973902582349860) (lf 112159649513604)) (node (lf 132503030849681) (lf 927828389891653660) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564352197) (lf 136347495645228) (lf 14564352197) (lf 14564352197)) (node (lf 2056403) (lf 1044959917515800588) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546404981246148614) (lf 136348368306220) (lf 114361557975096) (lf 84023517546404981246148614)) (node (lf 33539064504349) (lf 1135009369000722460) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 138546787041332) (lf 16980353229) (lf 16980353229)) (node (lf 909375) (lf 1044959920468590648) (lf 909375) (lf 909375))) (node (node (lf 12819095703) (lf 9060433974) (lf 12819095703) (lf 12819095703)) (node (lf 118211393151171) (lf 9150368773764572102686) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 136347495645238) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309873) (lf 101164465455116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204807) (lf 3408249) (lf 990899680093700116) (lf 204807)) (node (lf 26941055082509) (lf 125351037190149) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 3624304684) (lf 113813078204559) (lf 113813078204559)) (node (lf 909391) (lf 8412724221582542372950) (lf 909391) (lf 909391))) (node (node (lf 113811198828687) (lf 963857190602063902) (lf 14765293604) (lf 113811198828687)) (node (lf 93091568025198314593337380) (lf 6040158236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269854576788) (lf 1080959575597154350) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072821) (lf 1022408384810631188) (lf 2072821) (lf 2072821))) (node (node (lf 5972893717) (lf 1008901980485435397) (lf 990899682912272446) (lf 5972893717)) (node (lf 34638307647519) (lf 117653784674332) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843297) (lf 1035941170838618164) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 124809335324742) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 963872583764852794) (lf 11476983971) (lf 11476983971)) (node (lf 7047094345) (lf 1008893184392478750) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 8265069188806141919290) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506491) (lf 127552744914956) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384581) (lf 3441023) (lf 103364159832086) (lf 1384581)) (node (lf 34637770711055) (lf 1035951068658057312) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 138546787041324) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 1117019159478976602) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940559) (lf 1116979577059786759) (lf 990896382766727206) (lf 14026940559)) (node (lf 66524279136297) (lf 1080959575597105180) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068102) (lf 8412553062806469427246) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2039929) (lf 16845553686) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 112159246352436) (lf 118761215164496) (lf 50031738740763)) (node (lf 1548473) (lf 1117015860944044060) (lf 1548473) (lf 1548473)) (node (lf 57731139018789) (lf 1117015860944044084) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277079) (lf 6124958620587021942796) (lf 3277079) (lf 3277079))) (node (node (lf 88859811120682653817520134) (lf 1135009369000722437) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 918821191442595870) (lf 13893214411) (lf 13893214411)) (node (lf 909411) (lf 9298239979323086733370) (lf 909411) (lf 909411)) (node (lf 3178833) (lf 990883187016384526) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 7010438369321756573716) (lf 1597573)) (node (lf 11342766245) (lf 113255738097669) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 9150548917749667250206) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 9150593979034708475980) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 112159246352412) (lf 104463939911706) (lf 13624369291)) (node (lf 62125695688749) (lf 1135033558861054054) (lf 62125695688749) (lf 62125695688749)) (node (lf 8855446076609772716176) (lf 1008919572671741996) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 679987) (lf 1022395190134030348) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 9060433964) (lf 108863462883376) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 125351036895260) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711950553) (lf 9150593962542034059310) (lf 16711950553) (lf 16711950553)) (node (lf 208915598835820) (lf 15235072038) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2080595991) (lf 136347495333893) (lf 2080595991) (lf 2080595991)) (node (lf 13758963909) (lf 1116979577059901470) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288167) (lf 1035940071326974006) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375405) (lf 7231862344203410636812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3408241) (lf 96766955749396) (lf 1155205)) (node (lf 3959808043) (lf 1008923973335646294) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 9150620975343705309214) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8412724217184495861838) (lf 16980484325) (lf 16980484325))) (node (node (lf 81604190059559036492267526) (lf 136347495137285) (lf 7231952429390097743908) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 1026907583170199580) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 1080987063388209196) (lf 14832836757) (lf 14832836757)) (node (lf 9224480056518695862450) (lf 1022399588314824718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118208171548823) (lf 95661001654277) (lf 7674701321951836094524) (lf 118208171548823)) (node (lf 68723570860061) (lf 1026932871938015260) (lf 68723570860061) (lf 68723570860061)) (node (lf 794715) (lf 1008908577555300404) (lf 794715) (lf 794715)) (node (lf 3482023) (lf 15235252284) (lf 3482023) (lf 3482023))) (node (node (lf 1302681) (lf 125353386082358) (lf 1302681) (lf 1302681)) (node (lf 7896134315035445444742) (lf 927828389891833886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 1117015860944044086) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522869) (lf 103363488743436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335889) (lf 3187075) (lf 14765162516) (lf 335889)) (node (lf 90671650296583557193433100) (lf 126452763508826) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8781587041621250719886) (lf 117653515960364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194287) (lf 9298167937122211463254) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842271574581174406) (lf 86870344810526) (lf 7010555472807673069606) (lf 7600842271574581174406)) (node (lf 34638441930791) (lf 131948911886364) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401623) (lf 927837185984872494) (lf 5973401623) (lf 5973401623)) (node (lf 8121147495) (lf 1022421578950361108) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393367) (lf 1035923578652311557) (lf 118760007204926) (lf 12416393367)) (node (lf 11732412989545260630046) (lf 1080981565829988380) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305049) (lf 1008923970718318644) (lf 15101305049) (lf 15101305049)) (node (lf 3244303) (lf 124809335406672) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 102263641817146) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564270279) (lf 1134993975837900830) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 8265105217603160948794) (lf 136905372803273) (lf 136905372803273)) (node (lf 3547567) (lf 81373390077966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 8926216199) (lf 114359276273686) (lf 1646737)) (node (lf 97318524510375) (lf 1135030259721961477) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178595533) (lf 102260621656108) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 1135043453861691482) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1450129) (lf 3490021383) (lf 14765309990) (lf 1450129)) (node (lf 11511308765289750265880) (lf 102258474123292) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1108004270018969750) (lf 918829987535618094) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 1022435873004388378) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 102815008776331) (lf 6040223749) (lf 15571058792) (lf 102815008776331)) (node (lf 1597507) (lf 1117018059967332380) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1117018059967332404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195163) (lf 6051198665889813790732) (lf 3195163) (lf 3195163))) (node (node (lf 783718705347707014) (lf 112156226453509) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 8855355976573503766558) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 8412643151291691417676) (lf 811051) (lf 811051)) (node (lf 3178841) (lf 7674638246268285353998) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 84672327663636) (lf 1204363)) (node (lf 11879653541) (lf 1008919575289135182) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 1035914782559649822) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 8855473095452583051340) (lf 8389533805) (lf 8389533805))) (node (node (lf 24740957921293) (lf 6040027141) (lf 118757591285786) (lf 24740957921293)) (node (lf 62125695672337) (lf 1135043453861691397) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586627) (lf 117653784674348) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 1022408384273760268) (lf 2007267) (lf 2007267))) (node (node (lf 10182728842672787832836) (lf 125351036813317) (lf 118759067680816) (lf 10182728842672787832836)) (node (lf 105015911211163) (lf 918836583665713180) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 9298194936729743179822) (lf 136904298930329) (lf 136904298930329)) (node (lf 1711436585663037500) (lf 1022425978875985968) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696838159) (lf 138547391594548) (lf 34636696838159) (lf 34636696838159)) (node (lf 56630687948871) (lf 6862972508620426952734) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1080977167783411766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 7231871351402665394188) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3539313) (lf 101165002326036) (lf 122887)) (node (lf 11745452171) (lf 1080981567239487574) (lf 11745452171) (lf 11745452171)) (node (lf 5302214727) (lf 9298275992726942973982) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 8855464089352839921742) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 783713205506916382) (lf 101166076067876) (lf 96216999387275)) (node (lf 12550824099) (lf 1134993975837704220) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 1117019159478976556) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 1022418280012775438) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 95666571755566) (lf 990900782289698876) (lf 963853893275631750)) (node (lf 68723570745373) (lf 963883575726948380) (lf 68723570745373) (lf 68723570745373)) (node (lf 794655) (lf 927853678659469364) (lf 794655) (lf 794655)) (node (lf 3211529) (lf 124809335259198) (lf 3211529) (lf 3211529))) (node (node (lf 1843353) (lf 136348368306230) (lf 1843353) (lf 1843353)) (node (lf 4899528773) (lf 1080950779504132126) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 7896125300132025040954) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522871) (lf 7674728317161321299980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 6493992586751244533782) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 136348368306266) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 131948911951916) (lf 1712209) (lf 1712209)) (node (lf 1080995317645164718) (lf 1080987063388209242) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473615) (lf 1026907583170199557) (lf 7010591501604692099110) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 95661135872028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839052823) (lf 1026916379263418414) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 124809334915092) (lf 974935) (lf 974935))) (node (node (lf 14563877013) (lf 1135002771930857477) (lf 114362363281476) (lf 14563877013)) (node (lf 105015911243935) (lf 125351037190172) (lf 105015911243935) (lf 105015911243935)) (node (lf 827491) (lf 125351037190196) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 16846028880) (lf 3178773) (lf 3178773))) (node (node (lf 1026913085091496068) (lf 1026922976333217797) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638012101) (lf 837756398149779486) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 1080966172667232314) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162439) (lf 6125012664882062114830) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793767374980) (lf 2953019397) (lf 6936714446720102334490) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1035953267547095140) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353743) (lf 1116994970222805036) (lf 132506252353743) (lf 132506252353743)) (node (lf 8892402629997261095088) (lf 9298185957018279116896) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1543675923) (lf 102258474057733) (lf 990893084902883376) (lf 1543675923)) (node (lf 136351858360472) (lf 123151745187868) (lf 136351858360472) (lf 136351858360472)) (node (lf 12691792317210438467608) (lf 927837186790375470) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238745) (lf 1022420480512458788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102264984453258) (lf 123151745187845) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 1135043453861691420) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1117024657037197364) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391773) (lf 81373255860236) (lf 3391773) (lf 3391773))) (node (node (lf 1035923583015338118) (lf 1026932871938015237) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 927828390697353246) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 8265105227498765598796) (lf 1941731) (lf 1941731)) (node (lf 3293529) (lf 101164599672846) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 548875) (lf 3318163) (lf 104463134605326) (lf 548875)) (node (lf 7046766631) (lf 1080976069681348684) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 9150512888952648220702) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056431) (lf 1026932871938129996) (lf 2056431) (lf 2056431))) (node (node (lf 10403029131) (lf 8925904924) (lf 990888685379911706) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 1117018059967332359) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 1008918473160097836) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 9298240000213807661152) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 112159246352428) (lf 103365904662576) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 138546787024924) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885015) (lf 9298122879135705120814) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 1022413883576811558) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1279055281468424212) (lf 125351036878855) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 55530505183301) (lf 927828389891768350) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1026922976333217846) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 6493947545257412608012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597603) (lf 3359083) (lf 90169885884436) (lf 1597603)) (node (lf 15637881001) (lf 1117005966212005966) (lf 15637881001) (lf 15637881001)) (node (lf 130306960629901) (lf 8486511167091189219358) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315693613) (lf 8855401038958056620110) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 123154362794012) (lf 91270471270436) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 86865042718748) (lf 11879702697) (lf 11879702697)) (node (lf 14430134467) (lf 125351037190188) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 1022431474018287628) (lf 2023635) (lf 2023635))) (node (node (lf 47832447049751) (lf 131948911886341) (lf 103366441533496) (lf 47832447049751)) (node (lf 9224227823600260169882) (lf 1026922976333217820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 123151745204276) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054572732) (lf 16845766704) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10671579279) (lf 113258757996598) (lf 10671579279) (lf 10671579279)) (node (lf 118211393167559) (lf 8264925058224903012382) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 123151745499190) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211569) (lf 96766418878476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3539315) (lf 8560145015501272629268) (lf 1237127)) (node (lf 26941055131661) (lf 123151745499141) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967751) (lf 95663551791148) (lf 131405666967751) (lf 131405666967751)) (node (lf 909415) (lf 1080981565830021206) (lf 909415) (lf 909415))) (node (node (lf 96217938911371) (lf 918821190502694917) (lf 104464611000356) (lf 96217938911371)) (node (lf 31339638464533) (lf 112155286667292) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269854691476) (lf 95663551840302) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114405) (lf 1022399588717477908) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410071) (lf 963865986695086126) (lf 1044956072446328892) (lf 3825410071)) (node (lf 4228341815) (lf 1080977167783411740) (lf 4228341815) (lf 4228341815)) (node (lf 712783) (lf 1080976068271767604) (lf 712783) (lf 712783)) (node (lf 3178765) (lf 16845930564) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 918836587491065914) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 927828389891850270) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 9150503897146556252218) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391803) (lf 990910674673270796) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3359103) (lf 101165136543766) (lf 1646727)) (node (lf 34637904994343) (lf 1026943869403299936) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843418185) (lf 117653515976748) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 1117018059967332442) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 1080950780913909790) (lf 990895283255083046) (lf 9731956877)) (node (lf 31339772813353) (lf 95663551791132) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 7896044228741662457902) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 1022435872735952918) (lf 16712130791) (lf 16712130791))) (node (node (lf 32437673631771) (lf 102263507337268) (lf 118760544075846) (lf 32437673631771)) (node (lf 1564857) (lf 1026943867054456860) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 1026943867054456884) (lf 1859779) (lf 1859779)) (node (lf 3162391) (lf 2056412) (lf 3162391) (lf 3162391))) (node (node (lf 56628540203047) (lf 1080966172666970117) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 9297996769550045495326) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 8855446063959214129210) (lf 893027) (lf 893027)) (node (lf 3440973) (lf 6125057700878335901710) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 118756785979406) (lf 1138821)) (node (lf 3825606697) (lf 1135019265209892940) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 8412679154799943008286) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 8412724216084984234060) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 102258473926661) (lf 990895282449776666) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1117019159478976517) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8265082710607389065360) (lf 1135019264605519916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 9298276031209849946212) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 117656804573228) (lf 990899681972748336) (lf 14161207443)) (node (lf 105016045559979) (lf 117653515976732) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762043081) (lf 1116988373153300526) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 1022431475763118118) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 126452897726516) (lf 1302559) (lf 1302559)) (node (lf 13758931139) (lf 1026907583170314270) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 112156226453558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 84671790792716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 172037) (lf 3539307) (lf 990883187419037716) (lf 172037)) (node (lf 3020251171) (lf 117653784674311) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898132620) (lf 8486529181489698734110) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177957) (lf 1080977167783510094) (lf 16175177957) (lf 16175177957))) (node (node (lf 112159850864772) (lf 126452897726492) (lf 96768029491236) (lf 112159850864772)) (node (lf 16174686377) (lf 963857187447488540) (lf 16174686377) (lf 16174686377)) (node (lf 14832787653) (lf 138546787336236) (lf 14832787653) (lf 14832787653)) (node (lf 1859795) (lf 15234859020) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279848181766) (lf 136347495268359) (lf 14765457464) (lf 84023517546408279848181766)) (node (lf 68723570860085) (lf 927853678659469340) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295948) (lf 918836583665713204) (lf 138553499295948) (lf 138553499295948)) (node (lf 210014640652350) (lf 12348842040) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12819095695) (lf 123154228576310) (lf 12819095695) (lf 12819095695)) (node (lf 127007486173379) (lf 9297942726354516951070) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454227529) (lf 138546787336246) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375413) (lf 7010609501709550452748) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335879) (lf 3424633) (lf 8560172037099036901396) (lf 335879)) (node (lf 33538393350157) (lf 125353251864666) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 102258474123308) (lf 131405532684431) (lf 131405532684431)) (node (lf 909359) (lf 8486511197877514797142) (lf 909359) (lf 909359))) (node (node (lf 6420178585566483398790) (lf 963857187447488519) (lf 127554355527716) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 123151745122332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1116988373152989230) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 1022413882368851988) (lf 2007269) (lf 2007269))) (node (node (lf 5973155865) (lf 1008901982968873006) (lf 107764890763326) (lf 5973155865)) (node (lf 4228309039) (lf 1008923970718318620) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 1080977167783411764) (lf 6510288977) (lf 6510288977)) (node (lf 3293453) (lf 1044959921408114758) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 963872583899070522) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 1026907583170396190) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 8855364999165921312826) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522875) (lf 6124985643284297842702) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646725) (lf 3473791) (lf 990896381692985366) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 1080987064797626464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 918836583665713196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507192074417) (lf 1135033558256894042) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1187981) (lf 95666437472300) (lf 104464745218086) (lf 1187981)) (node (lf 66524279136281) (lf 1116988373152940060) (lf 66524279136281) (lf 66524279136281)) (node (lf 972895731106496662) (lf 9150422825756193669166) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 1022425977399590938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85231410240267290920763402) (lf 113258623778868) (lf 14765654096) (lf 85231410240267290920763402)) (node (lf 1548465) (lf 1135030259721961500) (lf 1548465) (lf 1548465)) (node (lf 107598678076773038304280644) (lf 1135030259721961524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293463) (lf 7010402336126691033100) (lf 3293463) (lf 3293463))) (node (node (lf 96218610196643) (lf 1135009369605242938) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 8265060166213724373022) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 9298276008120105762874) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 91268994875406) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 82473304375316) (lf 1138823)) (node (lf 11879653543) (lf 113258623877198) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 9298122870339612098590) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 8486529206778466173004) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7453250302387237781643) (lf 113254932381701) (lf 990899680496353306) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 1135033558995271782) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 1035941170838618156) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 1022398488668962828) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1220629) (lf 123151745122309) (lf 990906279042613296) (lf 1220629)) (node (lf 103916399583387) (lf 131948911968284) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 9298167915131978907694) (lf 16711885001) (lf 16711885001)) (node (lf 1711436585663037500) (lf 16845684774) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696870927) (lf 136348368306228) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609413) (lf 1134993975837818910) (lf 15369609413) (lf 15369609413)) (node (lf 128108608413863) (lf 1080976068271767606) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440941) (lf 990882087370522636) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1220741) (lf 3441009) (lf 7010591491709087449108) (lf 1220741)) (node (lf 3959775267) (lf 1026938371710943318) (lf 3959775267) (lf 3959775267)) (node (lf 5436465223) (lf 9298194927933650157598) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 8855446074954330406990) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370651179753903570950) (lf 136348368306204) (lf 7674674287159932289060) (lf 81605370651179753903570950)) (node (lf 3691421747) (lf 1035914782559158300) (lf 3691421747) (lf 3691421747)) (node (lf 16443449541) (lf 1117015860944044076) (lf 16443449541) (lf 16443449541)) (node (lf 2007157) (lf 1022407284896333838) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 95666437521454) (lf 8560145037491505184828) (lf 118208171532435)) (node (lf 33538661785629) (lf 1035940071326973980) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510272591) (lf 1026922976333217844) (lf 6510272591) (lf 6510272591)) (node (lf 3514795) (lf 16845865020) (lf 3514795) (lf 3514795))) (node (node (lf 1302673) (lf 126452763508790) (lf 1302673) (lf 1302673)) (node (lf 8486430125394151096454) (lf 963857187447668766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487591464) (lf 1135030259721961526) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408183) (lf 990896381021896716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 598033) (lf 3219847) (lf 127553281785876) (lf 598033)) (node (lf 90673421238059478307651620) (lf 131948912263173) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656526) (lf 6040223788) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 8855464093750886432854) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574514024582) (lf 86870479028254) (lf 990888686185218086) (lf 7600842271574514024582)) (node (lf 34638441930775) (lf 136347495268380) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 963865983540707374) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 1022425976996937748) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877015) (lf 1035923580733145134) (lf 14765506622) (lf 14563877015)) (node (lf 12819325103) (lf 1117010363385823260) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 1035945568885194804) (lf 15101305041) (lf 15101305041)) (node (lf 3260687) (lf 1044959922079203408) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 1008908577555300357) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 7527109338470707314718) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 9150548933142830039098) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 6051207674188580175886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384601) (lf 123154228576263) (lf 118757322850326) (lf 1384601)) (node (lf 97318524510351) (lf 1135030260326170720) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858316945) (lf 1008908577555300396) (lf 114912858316945) (lf 114912858316945)) (node (lf 132506789224625) (lf 8486529217773582450784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1712273) (lf 9060122668) (lf 127554489745446) (lf 1712273)) (node (lf 11511308765289616048152) (lf 113254932578332) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108003719927611542) (lf 8265060175009817395246) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775456473) (lf 1130522264061280282) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86871821664394) (lf 8926216244) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 1080990361923141660) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1135032458745249844) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244315) (lf 6493920523659648335884) (lf 3244315) (lf 3244315))) (node (node (lf 8486285992611741450374) (lf 112159112249420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 9150503881753393463326) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 8855365009061525962828) (lf 614443) (lf 614443)) (node (lf 3211609) (lf 990888684574605326) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 6936714443421567451156) (lf 1335435)) (node (lf 12416524453) (lf 1026933973664432206) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323533) (lf 1080950779504443422) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 963883575995449422) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143965709) (lf 8926216220) (lf 14765211674) (lf 42333143965709)) (node (lf 11215841098488869093392) (lf 1135043454465704056) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 1008923970718318636) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 1022413881831981068) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 125353251864620) (lf 14765391920) (lf 10182836929063844724740)) (node (lf 9224227824150620029098) (lf 927843783054671900) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150593986187843141784) (lf 9298239972726016966702) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 139104664395965) (lf 1022431476434206768) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2080563215) (lf 138547525812276) (lf 2080563215) (lf 2080563215)) (node (lf 98530627489893313900199942) (lf 7527055295275178770462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 117653784674358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408175) (lf 6789194529629104635916) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3359091) (lf 7010609506107596963860) (lf 188423)) (node (lf 12550758563) (lf 1117010363385823237) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 95661001654316) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 8855473096552094679118) (lf 7584211047) (lf 7584211047))) (node (node (lf 113809185431691) (lf 86870344499230) (lf 7010609514903689986084) (lf 113809185431691)) (node (lf 12550824083) (lf 95660598984732) (lf 12550824083) (lf 12550824083)) (node (lf 16443482261) (lf 1135033558256893996) (lf 16443482261) (lf 16443482261)) (node (lf 8389566565) (lf 124809334865934) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191877664902) (lf 837765197128482862) (lf 108864268189756) (lf 963857191877664902)) (node (lf 16980091067) (lf 113255738097692) (lf 16980091067) (lf 16980091067)) (node (lf 6107619407) (lf 963882476215304244) (lf 6107619407) (lf 6107619407)) (node (lf 3227913) (lf 12751495230) (lf 3227913) (lf 3227913))) (node (node (lf 1843345) (lf 136348502523958) (lf 1843345) (lf 1843345)) (node (lf 5436416071) (lf 1116979577059967006) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 918836584605384762) (lf 128108608659657) (lf 128108608659657)) (node (lf 3227961) (lf 990899679556829196) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1106053) (lf 3441021) (lf 6936714444521079078934) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 138546787336197) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53331750412365) (lf 136347495333932) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 1117015860944044122) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 1026907585385365534) (lf 990893084231794726) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 837765192095219740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1035923578652377134) (lf 119311441748167) (lf 119311441748167)) (node (lf 974903) (lf 1044959918052671508) (lf 974903) (lf 974903))) (node (node (lf 1515673) (lf 1135002772535476270) (lf 118760409858116) (lf 1515673)) (node (lf 12819341497) (lf 126450683035676) (lf 12819341497) (lf 12819341497)) (node (lf 843875) (lf 126450683035700) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1044959922616074328) (lf 3195157) (lf 3195157))) (node (node (lf 1026913085091496068) (lf 1026922978548154426) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 8264979101420431556638) (lf 14564335817) (lf 14564335817)) (node (lf 9150634525732254580904) (lf 1116994970223067194) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211591) (lf 6493947546356924235790) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 8925839388) (lf 990882088310046746) (lf 1006739467)) (node (lf 105015105904783) (lf 1080989262411497477) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085573265) (lf 1135009369000722476) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919390896) (lf 8855473106447699329120) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812111379) (lf 102263507337260) (lf 8560118009296671146032) (lf 1812111379)) (node (lf 1531963) (lf 125351036878876) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 8265069182209072152622) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641107641) (lf 1022421580024102948) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15944730714125) (lf 123154228576308) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 86864908615710) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1135039055815114804) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440925) (lf 6124994649384040972300) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 1026932874152804428) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 8265069173412979130398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056429) (lf 8412679180088710447180) (lf 2056429) (lf 2056429)) (node (lf 3342681) (lf 7010609502809062080526) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p34987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c7a94eed808e3bb278bc611008a181c0258455008e49f47768f1705b23cca78bc0491e2d49f64d68543134d49e64f08c5b24fa1a8c34d92790e0e19dc8d68f631e4e1ab435186130c0e011c022804900963bb47628f1705123d4c279826909ae2522940c7f70ebf215c3af527d8916121c93e527f865e31da93ec52f1ecd49e693c848b0902141c93852798e0219dc2eb9278a4f7284c2a18a30a4f3146403e8607008a184c0248289008e3ccc7938eed1d8a3c5c16c8269127949de07e812aa4e349c493ac5350a82150c7105271a4e249ce71585471c8549c629c853b1c3d49be0ab8138997732ec730526d8772116a930c48b00f93b8e15c82bb1a5939a642887b89aef1b0c421c85110861a5a3fcc8490ff11d4642a87508e93215c3a44cbb8a82395254bc16113cb03d403e49e193c2316c35586a30c0e1a6c33d86790e0a49b411180f913ca35dc03e91c70096167465d8a9693cb27946bbc03900763dac782856d1e8d31e6199832f11e5279607c869b0d461c14111926d0d56181c388807d238e006c025859d06d60d9463c8cbb13ca263c4dc892503ae0cbc1a390be99773dac78b85891ea5278662d86ab0d46181c34d8ee313c2172c33d86790afa1c142bf822301f200ec03e801b18f3088c0ed49e198b6181c65d89e10446175c33d4c5b8d46181c34d85d50cf22a2e1ef870293c332ec7719261151635dc3888f3705622782545cee324c2181c388867f15163cdc62d8c791a6d316e1978c5a93c327848d689df065e26124f0c9e1065e2622545ce6915122a2c03e848b0a6a39f2931c0f700f932ee77192610d461a6c38285d70baa32ea6bbca891516494a65dcf371aee316c195832f197535de303871113c2277c931807d01ee19fa62dcc5b1aed3b8e93086a30e221a6c93685cb1e6e0bec3838f3302ba3b8c1628d771a6e316e1998c5aa4db1a8c34d870302c61c1263cc33918f149ae72d85411c9949a629a8e44a4cf1464383526594a2293c03e4a6794ca299c03e526393c2277c92947b7a3121eda930c71106811d0602e87410ff5497692e873ea4bf1fe492ec8490fe1496e1b5867aa4b30114147478590921e1292bc0ed00f905ee0b1807c82f305ec00e8178a4ab1434278525385620abc03e44cd8caa0a2a262c4c50d3e1332928c38106f6130a91ec2bf057a0fba372c6e5247908de118823703b1477e38791dea49f15b4865524d81f201f2925c16b23611f3e3ea87cea4931eec923c83b103d478e1a391e2a48b0ecc2cd486790ce1f14921c72f0d1e0c12920d1a110b1466e388919aa47f2174404523d824e0b8a1cec39d0b1548ee0468176a337466c18f47258c621c9291cc47508a948de1ee807c8ee721543b952358e8201723dfc8490f7d48ce11085e08f87201c3e152318a06488239cc7390f2948be3198678a45b195433f482b905617e2915c655050d1cce399885aa4531c4411d83570645489e11d8616a44b033422b5223872e10a2910c4a109e1487e35086b3098d20064348800a43b01d403c81c0a437194c33c52198d9a131a8fdc4a3094a00a227ac71123f513be27a86a709dd485e32786df069e1cba90ac3f507e600a2909c71524231cd4907c6db0c8e1cba906c55f0b1d482e2b2865707661bac2d05209843608542bf52078aca15a40fb52058e72209c2fc52038bf221644348826900b1fac405879a8e6f1cdc4024bbf8a8a2efa1f7c3f107de00a2900c02502ed47fe40e886ca3fb159c2b48028a3f70d6419351f990c21fa641d87e8a3ef14ac31c8728a3eb188423083e70142100a8f9c73910ce1cba8f8c6bf0e2d47be333885b10ba20d28f6c5db106547ae320872ea3d318dc30b51e78ac61b2c31a857e8f8f033411d835d05151e7e11d828a8e6b4774433443f8abe1f1c3e587330e6a1e7c40d882b04e6163c21f85f88f431e8440ec85110394796116829504dd20a641485f8a3c70aec18251e1846a0aec18651df8a521b3439151dd90d221628edc83b0f4547660fa865903f1475e02481f50cb246e23a0c8310e8147561bd83b684f701242c9827b03ed077601c821503b9042608481070d69474e35486b309d947462cb83d7238107760e381dca39f012c1bf83ed076947362b185670731472e1e883d30851472632b83ed0c2d470602491c0a38f012410c807ca38b04140914001800a000410581d8a38704140ad8122a38307e401383b8a37f012c1eb807c815300d405451bd86ce0dc488551b7809246da8dcc215237146ee1b390eea37301240e381f8a36f07e4009807ca36b012410b81fa8fbb21543ee51b38e72216438e51b186161a5429251af8e1e18d43658724a35b0be417d807ca3570f8403e51a98f2e1f9c8d3d1870bee10128d2c5351cd5468e32d845aa34321a43e2519f85761b7c1868491a3161cba246c48d00ea12428cec6e90e0d466e3508724a3330eb40145135a2623ebc1fe9134a30f18b48c351818aba1b0c3139180a32f1c4419f83590e4a180c18f51958ac615f28c9c76b10921d528c8c16d06191c9e3878726a31f158c1cb8584a31b1b0431583390e2d462e435918990ba1f1a8c3c0a104b9461615c8304a3071c3c392518183ae15d28bfc75110aa1fb28bec64f045a1cbc8bdc5f910d620a642e8828a2f30aec1855177857a07e22edc86910cd17662ec807b0bb5) (ReplayFast.packedGroup 6 0x1c744b3481f80de01b4034806b00be316c2e087b9102623cc49188ff0d8223ec1a39211007615f495a891e8f730aac32a823b06ae46dc143458f91f623bc1a288fe86c3157c32586e31471017e4098361007615f4471805f126e26144b38623087f1afc11a843e80bf204c1b088e3007615f4360858f0c56017c4a989df045a10fe1a488bc80bf204c1b088e300be163c0eb843f103e24fc1a387b8903f0d3c40f443f90260d84471805f0b1e24ec21f881f80721c760eb90c68b1f1c74477834f0b1d1c7638e893a8f47154491f885a8e3b0d842c7843f8692268202fc81306c2238c01d857d00be004c03683430e3a07d4952881f126e26144b3898d0aba188c11a82bb060a079c371864b0f9610fc41d87a312dd207e02f806d0026204c1b088e30e3a07d49528343007615f463c862b1efe254c4ef8a7d045a46142af81e70dc6192c3e5843f1076287c3d1c7a3103e194c13792af0b193dfe409836111c61c7463c862b056e1b041a18f7f127e3e76118928e9eff204c1b088e30e3a31e4009862b0d82017c03681f506864a640eb92a500724a4c4f14c798686163e1b0858e9473079c2c648e398f2259c19c88fe917b193c43347c5806e00ec95547398e721f1238ec3610e39163e360803b0afa23bc47f858f123d1e8634f84e10e0d1c764b18343007615f436089a1136624ec2c7d1850c4646ca1b0c05f00da004c0fa92a5007200d401d857d06c222f42c7871d067224dc4c6834f03ce42941298f9a8e3b00dc01c88ef11e6248c1a781e7214a0b24815458f80be01b400981f5006a00e401d858f0dbe1c7449b8985131a193c116834f0aba079c87590a51f3615b4126858d0f4209ba38ec05f00da004c0fa8037006a00e438e895314fa0d3c0f390a521ca3e6c815824d058e43541b590dc8e3b18ac0eb82b70d82017c036801303ea00e43dc871d059a0b54853471d8f6a1f54432871c8b1f00e447788f3123e248c327834f0dbe1b0431181e70b1e429245ec9b312c624ec47d862303ae08b419c88bd04ae24ec02f806d002607d401c87b904ce429a45ec79d0faa21948c647b98072431a1b0c05f00da004c03581f5254a00e401a80690022003c1ac80cf02724acc1b087b9067224dc45f898d03ce22f482d819f1fcd22f61298f7f033e3db23dcc037007223bc479892303ce429c16182c906ce40a21b0c03b0afa01b4009805f03ea4a941ac834306c2254c4c2891f11be29f411682b703ce463432786df10c2217c41d88510f461ee4139819f05c50d86036801300be01ac01c81f5254a0d6436f801102720d0c31186bf205a0d8449b898d0c9e079c85188bd1076218438b48bd845a157401a803b0f46207c137858d049a15b47ce43618dbe003c034805f06b2033c01c82b703ae22f485188e312ae49543748a39024e417c7eb836104d2417292ac6bf0c46157436492b910d220fc34b84970a9214f451c925514d5238e15b86df0072079c47186e9128e049c1b1905e91c71afc311855d0d924ae4434883f0d2e125c2a488e2a573157440687af0ae20b342d182e50e09238e29e894724aa253a45ec359007222f447181e7214540b635f86230dbe0d0c952803911de23cc491864f03ce428c2c7c717056e1574430885f1076214440f87b90b1e163416e839b0b4615b4163902ca56f1afc95ac6230e2d4ace1ac88c10a8a26aa952c5652549428e1b190a2a563157440687950ae2095c957c5a3052219ea3d9c7b30f3320ec3cc52ada18a410c1639126a557145426252a9806a00ec2428432a54f194c23e8458a30b08d48c252a58b821b9c94452a3a5360794148826ea53f194c23e867ea53717048eec6510cf544de0eb90ae90cf1c5c8ee8866a26344dc2b69130a53308d415c928f860a46ce8d987c49e8f137c35a48139e8e170454a85a3007615f4544928f0caa24cc155929b133a191c36d86270aba1b0c2b8880d1022204c434885110761f1440c87970f664a642c681e5050e08ac11d89ef05720cac94f52a185821ad294fc30b04ba0b4c0bf88b8a53b08d41a28304a537075c4ce529986ae270c4f782310656478a94bc2cd252b204c41d87b2a51f4a3c036805f1e8e170400981f712be2a5401c89c32527079c8535291902221443cb528f933a00ec2be8a8903ae24ca946c60b0cfd413e8ed87caa097194c23e8678a05b00dc01d902d20961624827528b90d21f141824f478d923d1a944c6510b393d1e7a38a290ca619e423e928794ee14d45304f478a76151c53b8a451d631ba4286870298b71954155867a8afb158c36385cb0af9278662d89e11d623d1a942c9090a86244a758c6771d614a0e28384ec9d6300dc01d86ad0d363d7475889130a6a2462758c03500723ac2782c83b10253ac67938f05049a3ac27a3cc5b006e00d401d86ad0c221a6c2168f5d1e8e49e64fb853513f53d1e01a803b1e8d3d7628a84c89e8f3d747a383fd1d61497601e80b706a602e2776c6470b151cfe424873f00b911c6238925d00b9316e34d86a318b627842eb860724f219fc7768f32a4fb15c438b8f639022214442f4f5382aa01f2799ca9713ca1c1a78bc7f50ecf21543b3451d8a3a01f24f2c15f13c93bb63038611008a012c22a8f170e023bb47a98f329083217442086969ea73d747a984391d893cce356804700961a8c2798a131ec6)) (q (ReplayFast.packedGroup 6 0x86c0fa4bd197a215146d552f786761c5a97ac3890fa60172979c6350d961c8a978c3d507ae1c0a425c6f11016212a974c6e90a1e01ec03c80750d9212843dc91bf07ba4ba2977c23b051d215e31a8856a5db023406752eb8d92145c38352e9899213cc0818138a5cf1ccc42652e5a5b61c0a971c10b25c3055409c52df804a0eda96ec1bf23594b6e11385dca5b31aec2d386f2a5af14a426352d585160a3411c81f8a5a7056c09152d184760c7a967c1d710914ac631b92b0a59b158c1cb84c92597042409152c98e7a1eb415152c78c561c5a962c213040a20ea42bc6cb2329144637480770a221c2c42b8706a587149c1cb84a10a061b3c261522388e60fb431b852724454b0631c8722a57f023406852bd88e60fb422852bb8a2a1c2a95cc2a9054e01f295ac6290e294ace31b86cf25630e5c8ca5293867e46ba93bc63523bd492e9208308a3cb18e48c151e18c7214b4391519f81ee0702875c6c50e093bb611285dc93cb043409c49d9821604e2434c73d0f5a0a9242ec4ef09da12a409c48578d8e177242ac4fb0de1214611285e088a71824229484f86f60ee2424c6c32571211e0229292908b005c4ec46e187d2492a1cec6e1073920fe1a3919e9077157c87547a18d4e1e8241cc03f24ed20c62af8eec905f088c4f24237806208da411c64523c920661a291e08adf15742b7411b805e046a2c5c55f0b15076601881d8871300cc1c440a7805a029a051c02d0145029601680a4825b00fc096412b807e04aa097c03f025d04a601f8128823f00bc08f40b5807a02d205cc03d017102de01e80b6817700f405d41eb808207aa0f6c04103d907a602081e8824300bc090438b80660e2a08ec02f02390e8602183a0873f010c1cf43a380860e8a2c6c55f0b191df642e877c901f2174407474590d21d12405c86910311e3e418878e8e9b20c43a647e39062208a3d5c8310f551d5e41887568fc320c43f147d990921f623c6c8490f191dae424876a8ec321243b047d590921f823dec7d50f791ed63ea87b48f3b1f543ce47eb90161faa3c1c80b0f0520ae41d882a904b20ec41c481190a2213a3d8c8510f611f6e42888108fa71f4c3ed47ff8fa61ffa3f9c7d30fe51f963e987e4900f201c41247d1900e1f423d6c8070f591e4640387908f0f201c3c3400d90ae00323ebc8570fad1dd642b87748f1721543c54697908e1a5a416c8450d2d1d1641f86968bf320bc2fc4743905a17e202ec74500b91cf63a1805c8e771cf402e47318e760172006c731001915c62ae85708ae715742b945758aba15d21bfc04b06fd110e0258442a4df011c93752898aca4a2245ec4751179204e3198812a55318cc95449e18e1e2782392c70f0e4909ee10b827aa3af08548eb51d980924762957c0f1015148262b19208a3ab012c8ea47c78cb61f1a8fbc70f23ed470e01b91c2a3a3086c8e851c5806e4712955c087015107d602481f483ef01240fb41f9809207e20fec04903f90ee602583b8876f012c1db43b580960ed20fdc04903f545de0249176864f1c4419340ad806a02b21c1c5670705048e01b812281a7011406940d7808a035a2d0c5650b4104ee023813a827b011c09e4141808e050209fc047027d035602280d4819f011406740d1808a0342055c035015502be01a80ae8273011c09c457f8ac615fa2c1c5630b05167e2b2859e8b3b15942ce459b8aca166a0edc03903b5078e01c81e283bf00e40ef41e1807207821ccc03b07310c7e388831e86431c4419043238e220c8a192c711064916062b185808b0b158c2c2472b8e1e1caa394c70f0e511c8e3878722a1ab011486a48278072209a2bec62f0af9481e0249206a39b00ec8e65299849e092c7cc5293819e023c048c0910c2d4a2e258911ea4fb198c89686ef22d943de87b866321e549b6890911d0dde4402933c3b90ace0e0435a52558d6a045490852458c1e090411f86b5247f129c2548028a423183c306809723f943ae323858ca1ab03b422290d48887110c1bfc37f076d437634e86a50e05435604880d0a0bf01140248288a0bb41742a3854b182d417660485491c51416e2e58702a05b189c0eb8256a05340a429e8535184540a6730854518593f9e37486530aca17049224fd7809613ba7bfc6c924cd3d76803826921dd347637484f10d3e1c1a63cc6e90d9228e6283870693c7193c3238d1c93b300841fa926c9393128426449a18a7624ee29a8e328e1b1b247ae470b8e161a6438648e387ea032404b451d8a361472462c15702aa1c1a257c6c9095e1ad245ec65310b70fb422b482780ca006c0ef481f802e00640bb48138ca611d433f47b98d92145c381471d8ca6120433f443d8ca6175423d867880bf01bc036806900d6204c02f8c5b0b821ee4471806f00da01a4035805f18b617043dc8813007615f440f862b087a277c4c289b314fa08c43608347117910f6034806d00d6316c2e0806f236e0aac32a867f0f72168c42d828d050e08ac21e882712c60d1c38e48278d7e157431581d724f910f635f855d0c5619544b389e3118a075c36d8647019a4ac44e488691032209c776843d0bf1216e35f862b18b6170415586550cfe0d0c1ad885b118b231449d847d0a96272249dc8c50a7a276238ec62b0d7e1c7442dc23110b6263445ec64710cd216e11881d705724a2c958471d8072) (q (ReplayFast.packedGroup 6 0x51ae0ac8122a8d3168497c859aa0fb1614110919499e711a42318cf2a03f41f47c9817f203d519e0ae91c4a7ff1aec9ff533981ee4ce2a32c633090e518e077842ea8c303a4976545f8cea19c430b545da8ba152c29d8ba6a8bb2e8429e8cfea8b7011c02281b2a8b306f40df94530baa515e340945586e21c2aa29d1ad00fa175c38554518dbe1cbaa27c4c90846131aa26c7570ef11a0e92986818d0617ec340544b8c66121433c439d8abe0e72a24c6c50e49511e38a92e70de151161d99367287613dc2d0926f0436510e01181f4a8830e6c22e8450a87f055409f543d901621629f9c861104a1992573c4f909e12a8e57393f315462ba2a1dc3b30dd613b2551c54503762a8aa1cc5ad0de150de3669182a86b14b43945433810e0c8a8e4c565239150c61c2856ea85f1b248f0542d90da2044378518f8d9e463aa0fd3fd0ae14d7e9fe86f095bf1b3456f4aef8e5e17c41824aed8de6204441b4adf95be2bb4570c63123bd2b7e56f85290e4d2b7e2958ae10c3e507c5778af10652477c31a8abf15d616b419f8adf04622b6c15c81d70ae220348d08ae703764d7c551542b83ae20b47828570a85320ac41654278fd62052a12c22103c5507e29585290a2a477c39386190c6a0ca455f8aeb15b6075ca0f94238986131435384a528434b4c383541f95d62bc41c2941d0aea131c40b81170f6a0b4c15b8adc95e32bc457586c315b5507635384a30e0650661ee839895e35064578863527e6477c574541b8b7a1c22a0cc6c115b5505e320861f08d21992a0ac2310609504e1188abea8230e5c2be540f8b464acaa05c6410da616b4a05540d8d9a1c9aa05d1a50e5d502630e871aa7ef4fdc437540786521c6aa02c61d0e364d0c19e8c3ea8071aa41925401901e20d29cdd39b10d94ffe2d6856ea7fb203c426483d8f3a20f29fdc3350e354fe62d2856ea7ef209433353f58a6a311a9f9c53515cd4fc630e8714a7df18743608714a7db14d467453eb872e132a8d2d1ed0cc920868d28e7e8f7b0d840f388210f7a0b8a9f4c5d700be01f29f3c48d092a03b422d537b8dfa1bdc35a4133804600740999390a39f0ee41da91cf26f51bfe0aa86ff0df64f9609e810f821e043435a53e3810a039c05453e1873e1d6e3f2875aa7bf08e49eec1f327b7196414353d9804606ac99253d781fa047a9eac5fb26ab182421644338bba4d542f1442b886618042154413884e104c30b53d3857a08fc19253d182360bcc9e7c7c30ec94f360aa821905f91e4e2c481eb07461f943c953cb8aee105c1cc53c98c06185421753c78046007c0be53c582be03a491b53c38fae0e2c2b581e28e9f0f74319874e88b318bc2ef445388a61162150c73d0f5a0a829e0c0770a3d4efe07c8494a77b01c428f53bb883a1252004c129001207a29dcc6990d4e131a9dbc5fb0c1210ba83bc4dd20ed4ed60b0851ea3df01ec0398492883f18748f7440d881a107c30b53b3844e0f8c38085e2a763147c36486e70d6912de25684b70d691e1e22480d28e9f15dc1cc411182221ad20ecc0fd0239016e10a81f480b3016402b805b03b21e1c3b2874f275f046c00180a2a75b139409e53ab8e020bf29d4c0ff02fe04729d3c08701554e9603f80b7014a1d243a953a382364df409553a180fe02e2921c08501ce0342349c5db2342490a345c68b0d264e7e397918ba3160c128ccd23f272213b409b9198a3df47bc38a539da42a4dea91bc03b246d4e6e40886f2a73314e42a08e5aa72f179439753959ec615ba9c9c083016d16e639e88070b714e4691f84f0a71f1b6c90791ff10614e3635486b309e14e2e08a8028909f0f444275389902221b2934d2691c994e1e19e93858c561c6a39ac7350e354e0e07780aea703054c09f537f82364df63af8768a6f7195c30b537981ce02ba9a4c2b726914dde3548326a6eb1ae438c53738e9a1d8a9b8c3e908094dbe3278d12a6db0adc16f4dcf9b9e117c6e2536b83a20e142c25369814210129b3c6570dd60ecc2cd536587c6178a9b1c1d70d8615c29b0c0f503814d7e0b6830aa6bb075c166535b9a8e117c6a75359862a1ad2372c1e70dc9279628386c909421ba463c84f10d6a0bec4f25245a48a0c9298ac65726294b0636392c0a6af18ac38a53558dce16829a9c64f1a354bde36092f6a6a30adc3609348a69f054409c534da3fe0d829a5c6eb0b39492637181e706c2492416e53498abe1b8c42152e980de4ba29a3c24106454d162d1859ca6870cec36087188e8b1d1442c534186f6132299fc6b925694cf615d8306a677055c09f533981de10b26f6d3391afe0cb46f6533986760cd469c5337843207ea99ac07300ee0702999c5a30afd4cc603a8398a65f131c262932d8d9e0e62995c4a1098d4ca60388494a64f059c183532582a604e2991c65b0c2d4c86118830aa63f21ac3998714a63b188c35f871481af023c06b531b847e09048fd5319811202a298bc15f00f94b0637392c0a62b0ecc22852b18b7a4ac2989c35725a11f563ea87f0a623168c381530f803e0b02960c5bd0b36167c2fd865924124b040fa530d89f21bc2985c7350e2d4c2632c859aa60f1b1437385bd0c6a43ac2bf82f9260b072c0ed53038c76185a960c1c70afd14ae29592c0a603086c2f152ff8942130a05ec23d017a0a2a97ec39909854bee09c84f2a5f3) (ReplayFast.packedGroup 6 0x17ac9cf417b844605eaaadc21d03b5556611285e2aaaf0f2c0728730aaab03cc05755538d9e160aaa8d2530bc153fe1ee94fe99330214921865b019d325e64b86511931553e363857eaa9b08f41418090aa97165c1db55498876067c05d55478ca619f4aa2c60108ad550e28684eeaa83053c39f553f81e24aaa8bfd17f08dd09ee00f827b299554f6305861508b504861638120a35708948d54095812a024c30b55138d9e544aa9dc0f7092954e62c88447076d5416079950480b7071c02d553781da123aa9ac65307da54ce319861687ff18a41f483fea4c7054c93147b785760b8c3db830484ef09dca98c0eb108d54be1f383feaa5b1b142954745a5ee0adc3a2552b8d3e1a9c38347a189de1ba43d084ecaa53159c2b286af0d4a13b4a93c3d3076d540ea6081012a054ef63a88767016e000c094428d80ea4ef2142c28d0c160a12a92d1fd0d920dec35a82bd0051548e4308f050ae94fe630d93f8aa4303a495f551f85561332a8ec32d060d546e07792aaaa3318cc1128677246e10a2a8bc235107d54560b887730eb9528e07e94a2a9c30f141bb843729c107660a281d8aa2718bc2bf411182260442a88c07f2a21463e31b918eaa23036c052550f838607a2a86c033078a48d2a85c3d500f9542604194c2aa0f03a4a6d5505883202aaa81d193025154060b094b68b27164c0fb86550bc153fe2bc85dea757058c9d554fd8b2e07e2a7dc3d7077153e621180aaa9ef03bc05454f5844e01f2a79c147042604a4a78c2f529571f0c3b754a3828a52aca5154ef8c02116aa76c0db07fa10ec9d254eb80fe036c05b54e98b96539e317867aa9cb0f541da54e3821604f2a70c4dd073d537e11091be8fdb11bc3f887ed0fb21d441c48007016d53761ef85590a3d536e008801900f90b060e582c0a9b3003c00b807ca75f1d249d753cfa79e0482a6bc3df01ee123a1bec37d0731535609186c90211534e37486e707715346021837725e9533e32b859ca99b044c0be54cb8112022c30b54c98af20e62a63c26d0169531610a9472a98710e405b54c183224e4aa4fc02f293d52fe03f83fd014d52f6294940ca9772ab42a18ab0a973128427b54b7806a03bc03e54b5888a112c30b54b3877a0ddc1cf83890fae1f7aa58c6b90e2d113e317904a84fb1134227861684ef09dc13e861684bf03fc163811a84ab09542f5825ea503047494084fca95f008406954ad8942141c36484c8a9574df408e51ab81f246aaa54c033078e48d28e0c571101e206a794c35d02ed3bee8e08b669d973b2c77d8f2905923b42a53c2c50296046aa52c145294703f409454a18ac615946bacd711aea16a46b9549fa46a1d8c08e4efd81ce02140674ed3a46a1bbc3e082f69afb14b41cc4d7b9afa35ea765cefd1da60b0c7654efd858a0b1c77e405186ee0142a4ec0ed010a1074055549b8e7e1cec3a593af8ebe4ebaa4cc69d2305525e04280d2a92b1db4095549396f23da2760c2691d81502e30d940a96f3158c2b28b78a923155c391548382563c5c27e405189a601425bccb79290616a42d68b709afb16946be548f81b648d2a3ec15128f952363a880b48ff7158c2b487faa917522c73b85ad1cfd522e2d385a91cf11ebe8d087aea913007409154878d4a1abc27854859ed23d843778f30a907158c2b28b770b4e2dcaa40c0c308ad51fe2b2856903f1473618585f70a49201e8f091cc8e7b201c39e5475910e222c03e53cd9102220c03e53bb882a2dee1ec839896f3158c2b28b7516f616945bc47d380ba1f4c1c552f187b203cc20c8494a4e721ac8c48306a3832da42d28b6aa01f03cc9dd4ec581e6123a545c6a50d3a0f845454a878d4a1a7497849998a8e2ffa4c3c54b1c411fee10f81de8fc71b0c2b682cc8fab49d4939474180f201dc2ee46ff8c821b4c39745b58a8214d46ea45999ba614e46ec404d807e01347ed44c18e8213f2028c3cb0a9e10dc1cf87d508dd013e2fd8603051501367628ec3008601048058fef150e165c2cc84c1009a1c0c38284e50dfd01367618ec500823fbc021900b150e1664260810f009a4eb4807404d930e15ac0208fef279a3ff47618ec50086402c54385990982043c2cb90130b0e014402786ef0b6a1f8c3fd804d02a604f24c3c0411fde4f347fe8ec31d8a010c8058a870b3213040878597202607747f48987201e1bbc4cc9475058e048c7ea51b9839e0b024c3c0411fde3b0c762804320162a1c2cc84c1021e4eb2260c043201601047f78a870b2e404c2cc8ec51d861a8436486cf279a07747fe8fe90982403c25b84bb2012261c7ea4a8780823fbc021900b1d8a3b0ca3f81f90046073c54384e9238204f2543c043201601047f7947f03f2008c9d6900f23723fa436486cf279a3ff4260901307ae177a260c6cf0d922a1c3779009133213041638fd4a75b055c9d6547f80823fbc8dc8fe90086402c03d807728fe403c27283b9004a04f2a3fc0411fde08647fe821b202601dc27c86ef0e1626641638fd528fb040c091404d8086402c0268051099e139427f900e950f1bbc2b68a86930f0b1c2b6898689d313a427586b4a38301e403b91c0a8f71c2ca3cc21903f151de0818151027951d60a881551faa0b1c7fe5473838e076a8f0c6cd23c1434e13690d2a8e3085c112859ea8df077c0ee82210b3951b615e823f063d)))) (q (q (ReplayFast.packedGroup 6 0x2eeab3ccbdf0a8a3762b16d55d261617c494756178dd6585a9cbc6512c59179e9cb85e70bda47cc38a55bf8b5a56faa68c64129a159de3d882ccaceb01c41595673875a0e0ab38c15f038159be1a78998ac5f58bc37f566d86625582b35c231092159a60f387c91cd20b72b33c541193d59966aa85411ab520762d486d9103a2044ae682d50de559860669660818301cc06092d4acbf218442f92471022597a917c475245d598e0878140acc3196c9b383b3234654f422983ed05160f8415593beacbf572416a95ccacbb316cb2dc28504364b52b2cc339261558b6317962cacaf0f8424756558c824c7a9afc5ad26be1922ad9c23107cf0f9cad95653843607eab28c1e72b99593e175912aa72f2104421886b10be4e5ab26c5a90b151d0e3138742ac970aac40956498aca17647b452918c360a549b192912059591e1e98494ac8b075c9b19295a52a0b4a3d7c2b90462075c18587af05a5590e196833118b159061a59414ac7f0aac916563d85721b4c9cfc3490c9e08d49cf563b82ce0d2c939872eac730a543335637852a4fdab1ac6210c3e321ab19c0cd0cb6200c30a828aa8571b4c2ae85ad285558c68d0880cac5f21ac8c49414ac5b16ec33d5397a72e1c52b15c5a7107558a62d39362ac4f2d049b38b68ac4b191c906524b8a82303238cd24b0e31588e2d68e76ac43186c415558fab1e57bc03e561f81d20342b0ec2170565352e6a58d42ac3745148a586ef224d15fe365857e9a9735ac2308d4a95cf18c43914151824a2b9a09dc151027558661d986eb0cae51a2b0bc3b328d158562dd9366ac27033414256118a92390a4ccc64f0e5d261e4c385491331261e4c38c0cac1f190430e930aa3e747cc42c46978f92583a345c68b0d2e210c3e7960f90da2bba345c5f50d155836320930a9c57582c2a585451c55582e60c854317fd489e32a9226ac1301fc06d80a6ac0f0f5c277560589e213bc25383b6ac07150c50d5601a006067c83655ff862e185aafec5bb0cf957ee31984752b6d57e623a95f787da10b29bfc0fd028a4dfaafad59928d157ce22e8452abe318d42c255ef807600e42c255ed8f6a2192af5c04b247e13a408a55e988ba100aaf3c6c7244957961e6873eabc708ec1ae8322abc31b9c2cd55df8d421aa438455dd87ce20aa3d5c7ab0ed9576e024804b0b411e3e0f4878f0ed956c631f95b0abb31dd40b755d7a5c213c2aeac3e90805574e6568e6d2ba3079c41155cf838e07daae6c63f0b521b542c655cb81fe046a9bfd37f025157262d486d50de5571e0c582d30f621dfa950c025004e4a821c8c027072248928e6c80123424732ae2c65b08a1570e088817cab831f443b755bf8c925006a008664ab7b086414255bba3b62094137866703ca4d12ad7c3ed2b5d56e623995b787da10ba944c6eb251156d6050862d04b556ce316882aab6316a433355af88e6115aad6c23b06453a4e2d68e92a10f30dc5ea81e7175d1096819908702fe3e8a208c411084a185aad5c45d104a19aaad4c3e90a49569e30d85ad0c92500433355a581e202baad1c5fb0c1210a2ad0c3dd0bc5567e3228666ab3b1b9c2ce5201804248023f9c05d0fe611baacdd039211605fc7d5559980960ec4014559781e64aaa419c80b10654afe14382850cb64afaacad1d324de13daac9c2bd2ada0c9aac8d07d0bc24652ac7d22500f60f740ed857eab1b188412d52258b0a41f40ed48038cb64892370c23b06ba0c9a2fcc3e90bf220ac3e788030dc1562e7da90912b13021c0565587a40a20ca3ddc1e705ba09bc8ed87baab0b431c1298fbaab07168c33355818186114aabfc08f064904ee081813aaafb17c4397557b8c461afc2b85579aada4f4aabbc5ad27374e6c37f53f78c82186c37f85ad27ed55d6116902caae718942ae81d7045a0cdc9028795230d55c62d38360a5474a8c952556f8d8616b4aa8556d803e008c0bb4aed95da199aab5c6270d8616b4aa893fd26c550ce05083371f2502260568089286555a62d69568a383186c2d291c12abd55a61a7955127134e2437f5567867208b414a918d205a55963ce8864a6174c2c397526189124982aafc5a506c14c9e15c832d264d505615c832b2829554617586d90de5540e1129550a7d317549f453b18aca4ec29cec565273949163889244a59b1b3c966531f8c3a4c7aa68c61d2abd50761de94d0895b12b4a0e53d182964f423c9c3c30f25499e025926689231b7c24845b58322540a2ccc5b50b3104ce0358132a69f040c9a747bd8dc61ef2345c5ed0d15144603c8510aac30aecab054518c825142090c14b0241498e023926284bf052c12f550981be5422a61c0df2985164e10d8592a97f037ca5f53a581b64e929e2c2272789552e0a493d6a5b31b5496c54ff844253faa9cc3d72a954f2e1f093caa9fb0f5ca9c54dd82c253729d5c227275553261ee94c8a9af086ca7e53ff8ab2535a324c61b27fd0e76324839ca743036c9d0548d843a077a962c6db25894ac636392b090771b6c41d4839828a20e2418c6db10611e9606e82a3291a1e9264cc0e71931013601e804ca92f039ca4b54358c7250d2221c3d3088527862ff89e0a3af071c8eb51d587a24752ab1c65b019a0a3a248c3470922478aab0c231068e0c128bdc55f22f6483a98fd31f28a1557e9859450a5030534940555d8bca) (ReplayFast.packedGroup 6 0x15fc19a85ef159907ae11b81eb0bce2dbc11b8cb902d6545c68b8231107e15042a286470c9a39546168e832c7638ea2f3c1eb046e17d42f381ea8beb06ec2a28b968bcf08dc1a382bb046206ec2f3886b231259b48c88abc8bcf0d1c90785430a82151460b8c09059e30da0f5c2371cc208dc0f581bb18460bfcb45430da56a179c29188590bb6468418645ef866615fa176c609086108de5988535046e2cc41a385ef0dfe21b440881eb297a50d436c88a511462ccc176969b16cd0bb659881eb286a52f411b8b3307d217bc30f83470dfe21ac8c4886f104a1fa432086cd057618d42a08b4f2c4e1994333846116820bb456742ef8d7a5542176c64104620a548c8917b15d22accb1d8b68846f2cc41a385ef0dfe21ac8c4886d102221bc782864103d61b6415d816b0a6a59b441f83070bd617d4196936b0d7655dc2d6940b2872210417782ed0ae20f2c24c823709fa1ffc3c4536ba97a46bc6584e7f8a8a3092598c3470bde1bfc43788250fd219040f594bd0d9a50d473f8b5b1662187c23486652816168c2d48b5d16be18d48ca83852a5e2cfc9b38539169939fe1a385ef0dfe21bc78281eb286a39fcb30936b28161924234803313f25a9ab30c1eb235d4dae73f83470bde1bfc43788250c8207aca1a8e070c3e11a433285a30b52398c29d96a49cff0d1c2f786ff10d64624b3681eb297a32922f7c1eb297a1b34392936b0bde14d45b545efa6d607aca5e86cd0e4a50d429a8e130bde39e465a86250d760aec36c83470a6a08c419885432cc212442a0868b1c6e13e43238e51092e50ec73f45ef83d650d4a5e86cd0e4a384c31a85ef19694dae0f586cd0e4a5aa48d78e648bdf08c4b3683310c5a028424887cb0bde1fa43cc840526d6461ab54c1eb0d9a1c94a1a8e0b16c252f472e8cab0c4a08c4b3683310142598424887cb0bde1fa42a78402ad4f0d1c37f886f1e0a21b436c82bb0aba1aec9fb95772816192442180e505de0bb4236837925e95a9671693670a723912b4dc6bb2aee502ca1c854105de0bb4b4cc46708d61302a1cc6bb2871598635d86d9046259b419880a109221f2c3e485ef0fd21e644088405230e15b43784df588c611a46fa557d88d234f298ac33115fd3a461c284ca995f140c2ad493b927631741968ad492770cac1988b0290e71b3439241eb865221cc2bf81eb127614d46574d07a3aa13ca49dc32910e615fc36c82bb273e15340f582310922191c32685390a6a24ec8148e4b1a2258ec737487383d60ca436c857f10e60ca415d939f1a2e32e411884910c8e19347418e3b1cc240a42a0835b2cc2395264dc5491c9521ce194857f03d63a44657887302da06ec5cb487383d60ca42bf8c9b1d2232bc36c82bb273e0d1c18387cf0a8221cc37f872f241e18f4abe8d070942140ca1d8cbe9d23326c194857f03d608c424886471d224c54abec5450a8230dc1678c16a62b0ca411884910c8e15fc36c82bb273e07ac688969b1cde308c155847d0a924a7c725860126293a4619482310922191c320863d193615fc36c82bb273e07acb4c85411a0e1284281943b13c63a44066835b0556013cb2e4d079a0e55f472c5699865208c4248863d0afe1b6415d939f03d63444b4d957d819a0d6c155847d009e19fa64dc3290db215fc0f59699068e326c326872f10d64624abe5699865215fc0f5823109221934719854503763022abec3292ac25a6456c5369890a55f299ec4f124e71bac8ea4aeb86b60a1a568d1d5099115fe36c86b92cfd0b3e25082ce89a318c494f42cf8a0650ea0f5c32903d61af426841eb86520d1c15d86d90d2e20443d8868b092e1b3426882eb2aa20b3c16681eb0dea168c08b81d109f2131c26487210a5a0e142bf8aeb2d3a49cc9b4886b23124cf4b52956f15a205ac65356a5995605ac56a5369868e1bfc29a8caaa4e71b6415d83472aba08c4b17956103ae12443e58b7324e63862575c2bb068e55749cf93f5046255840eb84910f9633e457592738bde1fa49b444d18db20aec9cf834709a249cc11896a5092214a43208d6b0a6a3582939cc57158231740b592730dfd5a961a38231092219046668d610a8a2ef41ad915689a3478415d83472aba4e7c3188ae109a25a8e62b853518b11346118956109221f2c2f786470c9a1fa426885350a7214f46638d5f1a92354c5dc963b86b65982268cafd199213446a147fd88d2502a268d63f014257a20f5c3290db20d1c15d868b0d2e204473487b1273e0bacaa882cf059a1bd416f82dd040e03f40a283cf09a2070c27e92810ffa1fd43c8876703d604ac323963aab5305acad456a1a6ce32a2b4fc3b309ed48be329922e98a714ec629569d8c62316ab4dccaf1ce65a5e1189696ad330d1c99e956102d632bab40d6810a82151c59f5681969a150c59e567f85760d1caae87172cfe5a02b4bc64109215a5630086090cf55a4e37586590b395a46039807105f955f6319963e861b55f4186568f890a1a02b46c5c30dd619441d5859aad172d940c7816702f242441988caead1332bcb368b64aa2f193ca8b55f3873657cc33556878dd613c2b42c3372d0708b414a95b4a6db0bac9b6558d846a0cc40508295060a1ce4ac65681aaba4c2ab3fc8590be246848f14259845a0a5412c56278c3e168c2d49627232a11841c2952eacfb05ac60c567b8a8a)) (q (ReplayFast.packedGroup 6 0x21642ed85f10e5d1a1643386850d12462a342c72f0d0a219a539cdb50c8218740d88de9068e1b7c397886b0e6629c65b681b127f637a2438c3332ac120661a3945087d706c46f496d707d63a1443885f123d51f3630e87168a471b7c57743eb996e1f3472f83eb1cf6148c74481b11bd22db43a1c3330c5608c43e6886302d61c5c344830a8a4706c46f491af1ada0ca415c8b6d196e05ac99043eb8a46218c40a81b11bd20fac70a8cb710323a24199874290335a742d193631ad91d0e31291f087d7397c29182ab036237a44098e3907d6193465b855d04621d0a291cd151cbe06c46f48db50f9a148c40c45f3868a4a740f3904f04dd148e0b58b6c836329c4b828d6d0362148c9148d151b6a3a040f393d303fa17cc65b8a7321c933be11081de94e35c145388e7b0362148c9e985f3196e0c8419186a90c1651bc6b681d7217e29ce19b8b6c94e306c4291922914e629c4b8293d306420c8c35086a9057e180c3058241244a51a41bd802898570af411f83268a4735b419f8e89196e463442c85db0a460d5c67745239ada0cfc7448cb7231a21642ed8cef1ada0cfc7448cb7231a217c36081b10be608ec1938db5056a425479f86df1086148c72f41b19cbe17cc65b854518562db40d891e11c2a5624050833f06b23ebc19b8d6c836315146158b6d0a82394c2a18e390be632dc744833d0362455c188914883633a242f9852f07da12840d88e810c8e1b6c8f98b6d270e32daaf9c3592ada07822f9cd6d0be630ac1a88db48be717cc6da8343069e345411d96e11c72558c3e3821722ee58ec346ce530a82397a2f9ce5f1b6a5c2c7448cb7231a218441292470c560d0c2f9868d0932394c1a78d150476150c71c963b019a558c3e38e8103ca0a441558647241a57cc74245f3ae163a245b686df196e463442c88010c561d142f9852502ca0d3c3708d14ae175c2c68a834f1b695c2e1a1833f28da32dc5398a7125a248a46da8d6d0d420afc1a88c2b02ea2db40148337286a385404480a12e1618d41c99224ae1735b465b8e7b03c23e4e0eb8f92ae1318a497b57078bb647aab82c3591856151472f4695810e00a22f8c6df1b69179634a86870be21794947555187da5542b81c1eb1b3d21562a786f08daf1b5c42a57018c464e5498e56ffa22615b48575521a99602a2a58c1a72a414b9e97394b08363195c1d985ef0362116a9c4c6d327115bf61cd96fb8b4e20c2b15c349175d4b66430885f248e2044b1582d525b1372e6cc81eb1b954e269c49438adf3176c90b56f78ca61142b7ac34927ed096e07280e304b537866f081eb1b5d5bce0508fcaade30d4c5ea56ef86a60d3c55356d185565b42b76c1eb16355bae0f58bd4add314d45b156e78dba2d5ab72c3332cfd5b8e19a8b6cadc3150c72f50e7a206400413490e699df345490b8db499c7338c1a38cee8e7b17dc39e56df8c2a113414756dd8bbe1a02898d131217d5b6e34f869909ed5b663f48780adaf0d1c6da56d58b4a30d2b69c6df2cfd511632b9444ada311f434056cf80860104b1256cd8a7a306ab65c3ad09ed5b261a78d86ad8f18cc91356c58caa0aac33e56c38daa18742d49446a87b1874ae6943d0e295b065d78295172d5afe8f6872ead7b2c8c0f58b109d1f16a42d28e8ead771454b5cc6c90e0d5ade2e586808e7b092420245b78e7a16dab5ac45129eb0f541dc4be187c253d23b5c76b17c1416e2d193629bb71b3c374850720b51dae6ed81bb0ed55ace0b0807d07aa0f7c2294be197c215146ed56b18e661c6a6f2c4b127a91e36250850709e11dae29a8de484eb085c0e6827503e900263b5878d00115abe03f80b4ad5b04fc09c86e9021d5aae3628722ad5305648e256a7857e0c9ab52c4e308a546a6050862d23515a7e0508facad3718cc37086b1247a489ab3bd18d0672075cb3b885ea64708ec991568baaf63d8c98e55778c6655dab44c4c509460e62b37c3e91055479e8f394c50b3958a63139628ac93158cb2452278e22489a1c8c6370721564e11f9592aa93037caa4413380c604ca741c62f1d05589636d9624abf318ccafc53638c4e4d8a9e2c045278959b68df807d008a114a3a2c6c10e8954960259524a52f189c9b181d7252d59a6319867aacc316ec9595627857659a494e55fd87be123aaeec5fb2305504e11a9412aaef121433f555188ea1142a8ec32f158135ce2d485a71ae5520e31a95eea86316ec2c047398e72461a9d1c0cd2345190e32184630cc94dae98e943d2ae14a7615d929c9cdf03f49d148a5846a0c122f7c6eb2d3d15fe4528e86846f0dec1cc41eb868e1b6411b81eb0a9a15fc9b5920f0bde14d44d08539205239bcb1d8e4aa6d708dc0f5857f10d6462429a9688a61b190433243e78c9a0f9a8c8d367181d45ee29a8b64914b14d473945efacde14d4688457f8afe17bc19a88a515993a0e32895fc9c77168ca1848a58a6a07aa2f3c6cf25660e5c2d1930d098507ae2f3834703d61bfc4359189046e229465c966d16dd22960f585e7068e1ae445294d096630524a4145f5808200fc17145e7868e07ac2f386b92ca90c360b5951c83d70c340f5857f066a17bc56a430d83d617d4186857f114b0cd42f78ace861b0aec36c83470d720c342bf83350bde2b1c24286332c7e2afca8b816d03762a822fac5f503d51e2631495dc8beb) (q (ReplayFast.packedGroup 6 0x4eec2588ed902fe3aa49988ea69db33d149dd84b11db23b6c998c4390e59497677a84b10d4a1abc2764ed79d4a05fc76b4ef5a7763bc6302860d0aca3cf2777cf451eca4eec77880b11dde10e477a472d89a6153c3964ef59dde18347a293bb0c0a115477884b11dea1a94357854f09da134c39652558c0a17f433c4f4d8ac6159c03c807700e2058477383988267183c306809700761a9435786b10d56158c2fe85650ad2159c34e804b07a2213c9088399085e11cc23b8133038204dc8cc84b924a904ce0b081329e7b115c8ea4ee9a32620e2773c6af0d3a0e542638edd82b2536c0914eab9eca3d140778423015d372630285630bfa15942ec970f0cfd284e2b1856707b25b8234ac0b11e8a181430685652e823aac043950508ae47547a486a51d561a5435785651e8a181430680b1010e541422b91d509ee4cc401d8a131e9a13747744a138c0a1834058845714263b747aa8ee9033e20e45fd876d03525c6c3ab8f3d1b920d24aa44eab81623d14302860d0d5e158c2fe85650ace1a7477395e90732131c217855902c203dc0e0973f031e06a47a5843508b6213c2678edd1e7a3aac774883900fe036c3b6875724b93d2e35286af0aca475427b92709dcf02c47a286050c1a15949dd845723aa3d247a284b10aca475435786a509da388c71293bb1c521cb2772c6bf2e0138a67ad854f1ec11cb67a293bb09623884b928e290e5a0cf46484e259c4a134c26a8ee49c4b3d2c26e8ee69c47054ca71472d8c0a158c2fe85651c46389471486230d7e1c5c4308f050ade168c2d285a70cf2437439653318ac6159c0438423266253e234ac04702161a52ba4c0f72e8f05840e0574581de0702ba1c0f50d4a1a74112970f1e66018c0e083712d755d067a284bd1ec95cfe0d281c09e9310ec2208f48ae7b51340b8573b8d4a1abc023804b09e524f616d893cae730db4b71573784d61e92a45c5630aca522ab9ac10323f95cce2fe869d0e455cc6079841d015d101e2b28567080d5cbe64f80a11bf951fe07481c0a75f181430785650ad251fc99a81a9034e0a2c0fe46958ad2159c01a869491eb00bc12680a3275e23d400280590e755cb611387012a155c6621d81470b695be630285fd2df25c64903867aae335c642fe8c5b2c7e086ca8557198d4a1a74b919718ae57169c2d28742ae335c6438257298c0a183cb8fc04500920a3a425c6050c1e158c2b29719050e0aac2ec86a50ac6159434e884b0e094966b8f80490c0a183c1ae92592e3f1ac4b8f57198aca15a4a4cc21b03f12bae302860f15d53d062fe94989e2b3c54b8c8f40ae4f145486e57258bfa477a9ddc5630ace4eeab90d7211ed1548e31186bf2a464c72b91c5650ad251e2b90cf150b123d42b8fd71b0dc15c767b48f450ada3c0ab8dc17302ea47f2b8cc2671e495c5e11386a50ac6159434e92db1e665c2a3cec79d04b958c69b1963128295c5607894d901515c4e1f1970eae23089ca85570f844a29c2b86c60d0ac617f42b38d7d085e0e62b85c6050bfa19fa973d2e70de55c1610d81f6adf315942b482af055607dab71c6a50d3a1c1ab70c41907315b5e7818f25049a3abab61cf031e620b1c77052078436481ab13c6a50d5e1ac4355869d035a06a492a56218ac6159403a80730bb958563318f24abdb158c2b4948cabd31abc34e95d587b6131a425c70707c63bb22c6c6d50d76169c425858cab531a942b185650d3a176410d87071e270f8c2ee4ec19d823c4aacac2c5058e430aaa2c3df09254a461169290aa170f8453852d78942140c36692d6a9df180c305867a9fab412481a826b1fa9495e1ef9256a9bf446c865824d1f8951be2fd9544a7f722e419b899ca6430ce419e9474a5db128490c523981da596a901c5070e0547fe31486b90b524fcc95a51f38baa175c03e518b8bf653ba4e7d18b13b627542a08503139d47c6806844122c946ce35c96c2a31714d44ea51798ca6012c02283ed247143967e2909b02fe414a827c3d507be114279fc803080e4e8a744c33b0f993a1619d93432bda0b4a740c03929bd0ed61ea93ad09ca00941da4e719ce214e473dc5411cb939c672885351c8d2896023804b09ed288e5128a230051397e35495949ca711cc2154e158096542a6f4c3ed071e59ca61cc5350a7a30823a1c7431ce10c3615c830c8e8714d43964737a3aa13ba396c72d1872151473845f38c9617ca396c1bb03611a46199823106921a1632786848bcb1d0c39b83310d2256a439685e48d2308c419895a90c5a1a442fc4cb7867e52f25b6c62b2cb11b8e06792ed268d187e90791ff1075101e1e983b8836306c472f43eb8dc6589a0d8c1b11bd2101c744861f196e0ca45b6816b07d61e0c8f08e150142062230fc4071d121b34a1a87251c2a3a14320861f16da06c46f483eb0e6e56a43488cb704620cc42fc4e398aca1bac1d986570bde1ad42d0810f237136d61fa80c908b535b62ae96209a2b15743119203256d2bbe42c871a880f32dc2038b6c94e746cc18544079b6a06c46f4816b0c560ccc11891790f9e219438d4401880e17a42004a718aca158c2ef4867abd258fa346c6292ba917c62f8862b196d17c60d88de92dc617c2345d6f910b117c60d88de92dae29cc74281b11bd217c432385e50c9a3a0471c8db505761b7c34586bf1cf6585434645f194e2) (ReplayFast.packedGroup 6 0x158c2b383dd0732089c77348f58ac6159c1ee839900761a942b2869d1b921c1c96d971722f222620fbc1df03ed1d662b28d7b29411cae2fe86050cf243747b48e29291606c20efcf4527763d92099c03b0c0a1abc2b185fd0ace1a7421a813307b24eec07b839903be131c0ac872b1d8601143ac849324a619ea3acd0dd090a524a395c1331d860f6421a85630ace0e64785874d03563d2a0efc13301ee4eec2ac81df1e2104867598e951d7a3aec75b814b02420b1c070937311e9077e099803b086a0f649dd84b901ee156424981df2e5a05840c7875923e6011c02280491d6a3acc75e872b1d711d660998565086a475435286af29ba1d6476141df8c0a17f433d81611272494c1b7836903bd1d660d584f6826710d401d860d0d5e1ac42fe85690ace04cc25c84b11dde10bc7618045248602140d581a727151a562fe84b109723bbc306842f07b6181430785630aca372438086951dda56a47619243292e06bc143469587b6372428a85fd096212e4777860d085e03bc0b0803b23e6011c7a541338d4a158c2b2869d026607dc6e4870725b60dc4b8541f78c0a17f40fb41338aca10d48ea83dd0eb23d5c21b8f4e81731a5409980b88eb31a9434e92550e062de2099c5651e8a10d48ea8f491e8a04cc35793bb0d3a131c3ac84350ab23d2a395c2d9294510fe0a28e6e83bf5ca4032860f0d62158c2fe85690d3a1cac18f89cf03be3b2c21f49398c0a17f4b9683710cf510fe49c88f7133e26243138333087d1f56765888a8f4b01fc3d2475981ee15640b08a1327765cfc3ac474d886a1d323acc047016200ec908873b026e3c423a6c53b1c551cee21a853b0fa904ce7a28a130aca10d48ea80b1007604cc02381030eb24842099cf450972159421a91d50d5e1a9427985630ace0f641cc845d0bfa1a7471281332922121478597270c9a1cea3a3d72114751cee5a88b5916aa2d5c31195be8267389435786a509e62d342998b4e81731a5405c813285471814306845682673d142b185fd0aca159c15183d9277603dc509839907ee04cc75293a5031e3c44adc84851e162d145a197272e563d3a099c5630ace0f641cc856523aa11d4239884f07ee284c07b93bb01623c44099818f034a4e94a4385070bb22de475642a381623d14302860d0aca3cf405886050c1a158c22a8b430c1a181405884550ac63d1415183dd00761a942b288990e76177cb8b8f7f1e8a0f7444c85a3296e5c345a5473b81621814307822504363c74786828904d22b8a151c0b10c0a183477884551e9e18142b185fd0aca2d1476b8b4281471d3405141f78cf24374a4940b98d2a3d1459e80b91eb6158c2b383d907320fdc1519511274a1d2c3a387610ea24e840fb873b06a63a6c74b83691e493a5e78d8ed51e5657b40908efe8e770a8c2b1856707b20e641fb95110e8e1d449d093a506a607dc39d8e971d370dc41b38f1a9d2f3c641b48f2a8e7712e40fb82a30ac6159c1ec839907ee54449d2818f0e96036c016839b00761cec9318e9c8e7700f40ff8ef91e420da479d41f78546158c2b383d907320fdca8887470ea24e84130874b0ec24e940c7874901b600b401e80b10aca15a4134873b1d8207dc10c821503fe3cb47808ef902423d7c25c8ede8e7703dc9dd839b0d5e1a741e182110e763a5c08b84c70ab23c4274bca13007615942b48e9b1d2e011c908810303fa3b3274bce9709723a761ec94870ac6159c1cc8a1301ee4eec2fe8f112b723bd274dc1430ac6159c1ec8399142603dc9dd85fd13b23a5c25c8f112b72497274bc5650ad23b3476381f70432051c76847599c461a9435784b909d902e61cd83dd0172036c06e875914263c1c74f40b98ac6159c1ee839907ee0e6c05c874b0eaa54443ac93bb01ee284c7838f0b1d3e3a5c05d818f1e213a5e1308269240e3a723acc5630ace0f741cc80b10c0a18343ac40b98ac6159c1ee839907ee0e6c05886050c1a02e40c793a505461d6622a8ea708463d3444c94b7044a086c7558f1f04d23c3a151ca131d5d02e62b3856307ba0e641cd80b11d9e3c2405c807f1d564eec07b8f0b1e2102e6058839b1e123b3c2b1856707ba0e641fb803d01721d643a987ad0e9202947558a131d3e3a5c32f82a32df2080c74e4e978ec2158c1ee85650bba4b6c0ff82211d423a6c01881211df23a5c25c8ea89e233d340e04f0b8d4a158c2b2869d090a15642ec92db0e0d3aae2b1856707ba0e64302860d0c1e1154753842311323d345718eab296d3c261ee803b2e853b3e1ee803b04c2481c7678f0f04d25d0c78f4ecf84c2481c1ee8a131e0e3b3c0168e9d04d23a7a783c5630aca4cc2767cecf01ee0984903803d1e0e09ac78583671e12083c77c8f1129c71564ba34ecf81ee1d842b1856707ba0e6401e826904da3b3c24286771e36538c1b38f18a9c7081477c97471e413be61e095409d9f158c1ee86a50aca1a742ee85d925b63bb41108f191df2048476784b90e0d4cc633b8eec96973b945a54b3d8c1a0e6c30280b108ba115434a8f451eca1a9435784b109da2cfc2a08b3ca4bb1a9435784ed1c463bd67128b3c9ddf1abc2b185670d3a57541cc4ed78b4a19e45a34eab84360a2234ac6951e8a3aac7b284bd1dad3b6ea4287431db33da4b0a8f5a9daf3d140588f651dea3bbc92e860d2776181422a8ed71e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x29c00a856b053e21542d186d72d3a1ea236bc015014e21542d385a3053e1b5c43b80010a5d21de0358037007601bc262851f26ce29523f1c2eb056e0b3236bc015014e215436b800100d201bc247806b007201b443b87e3126628a40eb845f05fa3af485b47e3a67e218442f8f050f6214ec48483392302269475f82b70fc521de29d896e90ab0a7c0538015122626ac4bb936327fa0bba429c1d72d151b5e524829f942e01ac0378015014e14d414f851f09f2189435d86d30dae1bc44298f050ae224640eb897e8daf168c2d3936714d50a7e35d854314360a7c95a854110b228cc2ed84a1287629ac90792d9135d0a7e01b803b0a8229dc51986cd13910a6e366899c84931f8c8c04015853e00040348035007200ec037801503622a1450586cf0b0a3bd430c8743092a09244964015853e00040348035005600e401d806f0da6005443b8a6513f61b2c36785851dea29dc3008a6f092a1ae448c8641083e4d5c148829b053a217ca6f881108c2119c37886f31436053c26085491006236200ac6d3053e00040348035007200ec03780150d961b3c2c28ef50c32125436b8a0f1206281c35c93570c82107c42f829110222154a6f46d7806a00e401d88df0dae2a6c124c64108d23f14865915d1eb219941fd82492b0d1b5e369803700761ae499f885f10221bc436b84f90992128450fc5351459237e4998929267e190423493f2802b0a7c000806d00de27fc46f80150bbe247c01a8011001e287c54486cd0e4a293c455833f0142277c0be8ecc943f1b4c03580110d724cfc42f88110de21b5c29d84f9146e287c25086eb076658ec97d48df93fe01a4036806f0bc63be4540429f800201ac0348039007601b403785a32aa627fc5328a85002a2a0424a84691366261417e82eb2259005601d80392aa6299454282ab0a76287c29e89b311be07ac3e389de8003000405385a30072463c78080151e0e00e48c787a8802b168c008800f0026005414f85ad0a86288c783c63318b53c0605385a30072463c01a803b2bf21ea42a08f01146e2a049b385a914f93c062d185ad0b4e28f49b388208f5329642d68a4e80031e1400047a7944e150c52e4785806a00ecafc8a16853f150c50f40018002029e0d8853514b9000601c806d00de463c2f1800114de14d452c40018072433c01b9057006a3f348f092870c821b4c1fb82610d72187477f93f1083e217c12680e104120a7c40887a90f4e1bcc3c287490002029a77fc6b905920b1c9734ef9892a11a48b84ef5807200ec367862f0b093bc601a80391f2d3b3e76784309aef15746bb4eef83ae50ca775c69909913b9e35984ca9dbf1a6435384ca9daf1acc2644ed5847600440078177064d3b4619b816b0f5d3b3e1f684929d9b05ac7c74ec784a623ca4f7c9df0d9627ba761c9b30d96270a760c9ab12ee0bac52e4ebf934a289c175896e9d7b270c4ce82eb153d3aee3158f9c9d7328dc2a08a4e9d6f27cc2a089f69d53157490287952059285e7548a490a76285a75ac3b709ed3ace4b7854312ed3ab6514854314c13aae4bf853512ed3aa629a96029d4f151c50f4ea5945a151c50b4ea18a823a822c0c0cd002a00e401d83b91e7e4a9c30095ef0b021b1c2f04ea18a86284274fc0370076140c2624a198a8a2332365c6cb2905235e28686c52bae1c1a46ac8c90a8a152c50c48c99192150c46b48cd91aa15044664e9d81d6587211bc3d1046d3a6e0b982bf0dc13a5e07683d3089252bc1db4e95805a00f4a474e6f8cc60f349644e2980e601dca4480a89b93037ca864d7badda2df25a5cb4b1af306ec554854516452de622e855a96972c945a1c53516452cf626e812a95c71374a594ac9883a14ba51dc0b9070a1abc34e84c8942718142fe91f30cf5273e26a8101032a2cc249cc1590381015e1808b0880a7014c02b8938934f15942b39526933f0f847834939927204aa4c4c377073d1e3e3c7812892731db43f0839e91eb0f0c91a48e3a3265292403c0472e691d6636196448e5b0f2c237925f09f91cae58781eb16411a562b294a10eb25cac2d68d7883bf0b5ca51413382022cc2090c3311a4102e605c8f450d4a18142b185fd0aca1a7409981df02421a541ee8dc90e0e4b6c1b8867e8d2b04cc39541219e8a04840ef8f65026618147a286a50c1a1abc2b185670a4e0e641e884ed08a23d447ad8f61086e1cb20fbd6151ed104ce01d860f097212c477781f70d2a284c2ac8ebf1e2201140d581a702663d2c47191fc83ef18342fe80f728c504867a2803b03ee0f6c090869501ee201c352869d0e0a46b40228ec2900f1a542ac80f702c253740e08ec30d4a1abc2b281ab09ee11248ea4695896212e4777803b0c0a18342fe85650ad2159c21786950a06213c2288ec3008a0214921813300511a5607781610ad2159c7618045010a00a40e081338d5e1ac40d581a7022904861ed86050c1a15940908dc90d2a141c427845082430f6c40384b109723bbc0b081330ac6159407b8a131e0e3c2cb968f111312141c47a884f0bba07fc1108121035624e24c4c5630aca1764a7f84752d862bda49cceeb1ea25b5cb6184dd18a923d62fe847527d2011c02280491d6a3af475c82d9134d07de7a2813303ee159c2b1869d11ea4eec1ee83991e0e284c07b86a50aca24e438385d929fe11d4b6b8ac89273) (ReplayFast.packedGroup 6 0x1a644848861248e26a428189a5059e13b41cd89bd13665bec4db47a790b2176c00088eb0f4d230642c85db00022302484c8590bb6000401b803b295a1e9e3d388c1929628b4426d21711811e9e42c85db00021504053c947242e26a202fc0a713261b0402f92b510b2176c0008959242e26ea053cef5000200dc01d80a7126e23bc4a9918d10c23c149b185a31296150c2a08945128e52b49b3895b2c52255a053c0a7123e23cc42692b710b2176c3c2d21711f5029e05389f1231a21642ed92171365029e035806900da01bc990822d0c9e017c035806900da01bc95b8d1510c23c1405380a107f64604a3a40a7a56e21642ed921710c21e6402f822d0c5209740eb896280bf017c0538903006a00ec4844685846a1a12053c92900bf18ac00080a70dbe017c4ac8993069e193c360965880bf01b4000801303ea1c4c01c803b0f0a4a942be805f0c66250c4b589ff14060d3c19c81d703ce428c8524785800200e401d89f30f0a27ec8c682b705d60ce442f88590f6220442ed82cd05de485c0eb85a32aa6254a3c2c0350076282cafc87a6814f268c4dd8ef50f0a27dc50580a713fd1e163c2927893f725ac75589f78a4e4aa24f9c6b90d82265a4f8cef51309268e4dd871300be18cc4d149df8c5e00e401d9430939b180c21649778c820d4498f4919acd6258a484d5f92509239e49986cb123d236636f96e4919b00e401d86370b0921de32086668b0318c4b554525a31a3d8c8c04001800201ac0348037007601b40378525295a23642c086cb146e150493247c58a521f1242ac1e5254917b601d8a890afa2a6a2c0c03b000200dca5689090b02000401d8037295a242c2a089128b03149443b885510d616042f686df0076000401b94ad119a463415b86c110be210c24b870d13a5160601d8001006e52b475c86df0e5e0d4401d8001006e52b401c806d00de554c2be85bd11ce274c2c0829e919b000401d89850afa264a42ac00100761ccc8c688550afa261243bc03b000200dca56852510ee2334194833d0666274c38686b312322242466c6410c560004364806b00d200e401d806d00de59ac4c295530b7a16142d191b70bf6180c466866705220a1c1ab8966919b5ac441a48778c561b7c01d8001006e52b401c918d06721b04430967f29a220941a188cd10ee554c75c48778c82168c332866708ba0a4443b48cd8002004c01d86030476579c4ef48778002004c01d88772bce3ae243bc001002601b42fd8601050e07e4a6b85bd08a221da292c525119a27ca46fc6e70b821c0a466c001006e00eca5687c50a524c74484487191be28ca42aca9b231a264a3a2c6bf256914962ae8001006e00eca5688550c4e23644f987c50e1a149c29484970d661b7c42c8eb7119a14942a08a61113e1d144bb4525a34220045168a4507d2149443881650dc22732466c8cd1432152451649d393a627c24f9c9d3000200ec01b94ad13e3287c51949d38a72237e2a08a4891b3000401d8037295a236242ac001007600dca56885511b326a4460c5411355215636f8001007600dca56885f0aba242c47982b70d86210c24c8912909b0cec43f46d7abf23ab22f2c17d02d6420214dc035007200ec85a8fa9049a43ea000c8df109a000414d86cf11b22a240eb86d7117202840358035007201b417e8ebd1f21000642686cf11be236436b8001006a00e44e983410bca35e44ef8eef12cd179646f86d700d601a4036806f10aa25dc2f2947490ab21540f5800113a6237c42686d70c5a1adc4f88859234250541a581bb118127c68c687170666259a4e9c84d0d4200041ab81bb1da925fe14591d90509246611d8011001e4b447948324909b236442a897f133a1af446c897f10aa26740008a6111d6291424c89190da601ac03689c31d7a0bf417782b7109a3cbc420497f8002237c42a86b912fe274c8c6897693a7246442a86d310be204476086f292ff23ac0dd8a18923300044758855007200ec2d1955312321ea4155868108fa0a7a48cc5a30a86150451b8a110b5a5b4451e490994c2150452248eb806e00ec25085030991237e48988df0556000477a806d00de150c484854108fa242c34082cf0bbd237e0008039007601b403788df2aa6178448985430a822424167890a91bf01b403785e31252247c01b86d710aa23642d686250da601ac03682fd126623ec479968b05d63bfc81d48d990aa0004036806f0d962b8429485e311b224a446f891e91b30004036806f0d962b842f188550dae18b401d80370a521b34265849725ae2b843658cb711b2293c52c897713a61aec15c942a91b3236446f8541146d237e2d6917491b32a044c988b303ae028477848558dae000401b803b10aa14a452e8a9f07d2150c3148a270a8229042508503059e132454886990d6e157c323921309da4ad41a1839b10c2491c4159625045615140f2956311d521560008e9f1482150452e46d7800200d401d88550dae282a42ac001007200ec036806f10aa23644ff95531dea17844fb85410a8627cc16789f091b300d401c803b231e149c2158e9f08e621de7538a3690ab000401a803b014e1b5e293842b1d3e11cc14fcea11d49029e00a85031d6d005635d80370076131429489f7141e1504311871513e6150c43084a113e2491c26482cf0d32280cb7e84ec800300540009278802b)) (q (ReplayFast.packedGroup 6 0xdc01c8a81123e261414a90af206a1b5c163910706da440200ac2510d9602cc2f2800100d601a401a803900da1bb400a82fd0566160c19f805f1502247c4c2829505d643e485482531f3d017e05985e50d76017c12782952ad223ca127c06d00d61bb417e80350072264c49481d705d642c41278f9080bf01a4059800100da0acc2f2921710da204403586ed05fa0d3c36993f7132624a4175829a802b19ac12880150bca193c369806d016601bc36586ed0bc60cfc02f806900020acc34986b71d851b5e01b803504a60b247bb46b7806a00e435d861b0b5a42b45768fa5220a0b0c7634693816626ea02fc0b31376017c2f2466b80da02cc03782510d961bb42f186d30bca005401b80390d2619ac14a88e711fe23cc35d85ad06921d149cd82c3058a4092349c6d3016617944f489930e8a0cb4459466b8166179400a800100d201b4159866b11ce5bd447f466b80da02cc03782510d961bb42f185e5002a19ac4f78985069258ba335c0390b5a4fdc856834903ae259a2c1c0b30bca00541a781eb13d223fcb1b89ee84a3160c12880b3000201a401c806d056642ba2c1c01501662a6c2c185e484a300540598a9b0bca09442c1c29512650fee0bf908884a300544ce80151266160c00a80b315361794327800100d200d401d806d045a18840eb82b31512444c7d38f230d8e09444668835141e0fec4144583802a02cc54d85e50c9e00dc01c803b153e1b4c33590350b0624cc4ce86bd058e075c5768a890b46554a335c0690166000403682b28b0700540598a9b0c4224ca128c039007657bc2c186192b0502ce00a866b0166267412881d71dea2a22128c0b3002a22e43358035007200ec7cc80a10dae283a059c0b30cd6179400a8037006a09c4128824d1f6a3df419f869303ae0b1c4f78fad06920d7c7dd46938bca193c48c896684a319ac05982710bca08b401a80391f324314128833f0bda259c1a48363218d17b601c90c5067e1b2c2f2864f002222ac44885ed06920ae434987450d8a1b444244011867e00d401c8f99006e409c008800f02fe05f484045ed8bca2244b1e88b684e300d401c929884df093c7cc40b384de02cc19485ed289201ac03686b705fa09c235bc03700720b0c162902684e300dc01c90bd059240f2059c26f065217b4a2486cb0bca19ac116864f000200d40098039130a265c35b896712c6485c1a7886f2b0a476c923835904e255c445f80b3131a15244b786512c2e25c235bc26f0cd601ac034806d00de0cc4a3a45ed802a09bc9fd866a84df1794335822d0cbe005413786b70bda2a244ef86f115291d1615c939e8de3005454f86d3133a193c4e18ebd069e0adc3dd46b7802a09bc4ce866b0072075c35b836f215d1ade01c90c484df21cc2f2864f0cd608b43658015067e1adc4c289ef0692505415c87cb273e476c36986db04de2a1442a8a7c8d6f1794327866b045a0cfc01a80390076189c37886b70d0a075c7548f9907f64322342c5e5045a193c44389670d0a56d2378c0010026003c33585e50c9e08b4318833f04861c3c01a803b2bf23acc3138035007200ec0eb8ea9215e3c0c1f2945f08591ade2f2822d0c9e25ac4e3902d0d0b0d24349879485371aec01c829b215215b4379466b802a19ac43989328cd7005449986310652179432788f3067e23fc1a48235057246149cf87cb0da61b6c8ed892d2546248a2f8c8ff046a124447d45e5800224dc00a895f0d96254c2f281d711dd1796000801512be23bc000803500721794a1a8943286622022f2c001129601ac0348011001e00e4036806f067e24fc2f293cc853f00043c288ee84cb5594b4240a786921a1202fc29511f5005602f88590bb6005400080a7053e253a053c0a7000214d44a540a780be21642ed92170a6a26aa02fc03b006e029c02f931d27e21ae413294ad002a274a132c0391416463c54240a7802a017c30e865f00d200d401c806f07ee12542f88469014e432c7e2826510c24cfc38d825312590996034806f002a017c32f83f7092a00d42f88469014e3f1401d915d07f600e48658f590c821adc30e8001104a20ac332866b0b4615b4aa98a8512a6099437f40a78be2017c32086b70a72000401b803b295a029a35bc4690c3a000401c803b10de21ac41287330cca19ac3a285a32aa6254c14a891e8be3005401b803b0d6e17c4a5688708d6f0054000894f00be1ae49f888590bb60a7e90b89ae805711a48b7401580560054475829f002a23ac01585271d6d005601586c90d9e1adc29384b3141600544ff46b780563a7c14fc03500763adc729829e8057017c01586f10d6e4fc2378c02b00be18743788541113e244c19e871a8de323ac95a86c112e100ae42c85db00561adc36088eb0f4e21344b8402b90b2176c430882500be18743208039007600acaa986cf0b4623ac33387a7052a2134485402b805621642ed86f111d61e9c90b884d13511e9e00089470a82252a378c8590bb621844128f0500be187432080010d9224dc4c289970b5a192437f86670cca0fe41328d6c8057153448487a70d9e251442f881110c2209402f861d0c82197c000802b1296297443a88c10f521b4c26786670cca1bc437982970532119c0a784c0928b24243d386cf128a21642ed885f1022017c000921712a655bc4ad49458a82150c3d386cf0d3e) (q (ReplayFast.packedGroup 6 0x62c3bd8801234246c241ec781124209545498627252629ea343c6890d0e00b4017816b031647343bd47818f020954549898b0d8629ec31a91df0f6714d4534478184aa2a4c0168031006600bc3d9818b0f023c143f4857526e229ec500852d072e3efc8269097238a01c495547b382ca05a40b588e10ed60954549802d006200bc19f835906420c8c15a898b124208ac16987b304b9096631192b71ec6255212aca5304aa150c5104255805a00cc41e8255140218a45098a5284ab2484315883d04b22a340168031006648bc40985a3052209543cb87990fb621842b9871714f61ae4a088a8e942300b4019862926e120f641e88ac92ab00c401986bf0ae920f619e892084b309645008a1914a5096632f8259142e1daa12cc921143e218412c8a110f9909661f6861d006602e435f8a7b0c6e24a44908955143620f412c4a1f87da00cc05c8825143e1afc53d8637143624a44aa4a1f8f323c141f6861d006602e4018857514f618dc494895512420966016803104b1286e322861d2566168cb1c892094331874016803307d210143f48861256a1b044c54a17942e0cd44564a17951a18740168031124208c402fc05f04b9284e1f4871b23f21012508c33d1159283e16c937e8003000450948078002201a505c00124ad281e000925894070004b8d49ff8002589a4fdc0012e2d27de00091f293e7000470a468380021a0a4f8c0012d3527be00096b293d30004b3649df800257d24e9c0012bd5271e00095989387000493049bd8002498a0bdc00102f526ee0009502936f0004a9249b3800251624d7c001235526ae00094529353000498d49a580024e724d1c001233126760009244932f00049c84993800248fa4c6c0012571262600092dc8a3b000428e498580023cca4b8c001152d20be000882e92df000491e496b8002494a4b3c00124290fbe00083ee92c700048fd495f8002471a4adc001237d00a6000802880fb000403e49598e2205e24abcfa3222e0ff488749539f6a0934862494f99c60d3c1a48d8892971abc74880b8928f188c35d931d25b2484a420c55d0d860adc42049458d5e1a9c356869f2cc5250e00083df249924fe0a3812880df0f2c03746e5869a1b92426c161109924de3618ed0801f08c400749338d66397a39ec5eb0e7924b636096768eb3189c3ac49298e224c8a491c03d1b91247e0a9973e92331b0474449138cb65b7a1f5c6b928790d161a283ea8f5f0cac3d7411b828a046a43fc0ff10fd1eee07687ba92170ef44c4406b87aa01aa484c2791d390806100950e894f129cb394903894e37a247fc0db2d5d221e250888691f7069ca3048f38dd65112477c6c3252d23ae35d935e8f5f1b0c3d748e78da64e6a46ac033283912b634f84ac8f27081c3c948cd80020f8c1128a96917f06949a7411b81fa046a003c19f028a03f426e8007292901be2a7806e917352f445c9139235e22fc4668d330a6a34d2466c1d7218e078c10f88c1843a0dca45fcd37066e2c9a45cd139235e51b40f090c72b0a092c885953f06420c8c35088b78c06460a38cc3350e3122ce34592b491570114025845311a9227e83c819120211bc625085070de122462fd860108a9221e02580470a0e1ba4279488188e64af42298c99276d21fe0c094a690eb02e475183fd1e7121c62e291dc81a300048d6408fa1aa03540688493091e023c32a953290ab00045f0484da43a147a424cfad1f9a1bbc7e440078eae1f8405b8007073d20d60a582c705e51f1601680db0e611eee22480d08f5304a4ae083548f4f128437492828f2b01d403985e08f0f000435387032a56089c98b435d819a196c1ae92ee8f0b000432d86eb076616849d18db503e6485491f813709ed1ce62a3854b18151bc636484c68daf081416c812f85ea52ac09746cb84d609a487646b79fee3fb413390048d2712940bb46858dd21b24901429d8c4208b414a8256813b027414e82548cd70adc17580108be70084012817c8be303b43c345ed81ba03847b845e580021aa43598a252ce600a22c7cbcd068e2f7a2c1c14902550a7e23484611b990a6e36285a30b4a1c0c373876a84e356947e5425184760a1a127c00101f246ac0bd8704816718bc2e5954e80df053426a819f09fa3c5c41c406d8002011c7a9406b89ca4eb401283b880d30b5ca52405f8f3200ee430871a807318542164037852a55d201ad41503ae46844244015a20e3e9c12990ae802708d42f940118d864d72007c33103ae1ce4a0a4001802a094405985e50c9e004c4968001001e0cfc2f8400f8d8a01a401a803b00de460c7da913b0c72240c1fe91410f8a1252000c01104a20054009892d0d8a1794059805f1252186c000800f0c9e00dc01a803b06520b248c18f7d20a218e42b68903053e0ff48d24011802600dc01a8039204e3e6400890c5030a21fa008c2510026004443f40138bca02cc000800f04a2017c116862703ae09c42f6400f93260a5447940018bca02cc128801500be01a4000806d05661b2c3878035001e004c01c803b00de01ac4cb88f30d8a42bc7d396ff04a6448488385dd067e1a14121896b0c7214ac8e48a1680d701a4059800100da0acc1288037007201ac8579035058e0b24880910706be0cfc2c7910a80d71794059825100be01a4000806d056600e489b405f80d2000403682b30d96) (ReplayFast.packedGroup 6 0x145c264479b867e1b148c18603063e1aa4024879b112245da3cdc33f0d161e6c0db80d091271b148c186030bf6207c0bb808d05160a3c153877b0d1607e2447c6e71e0a476c9b19345111e224610c821b0e09223e0f281f510460d0ca36488dae5650049fc45e58c060cfc1ac832302ea0c7c15f946d0c7211a4050854d0c6218042fd8885066e14d44bd80290a7614e46a48d530bca0eb41c693e708a1221631c8fb52aaa45020f6c00b03d921f603c9328855b120415680c510f3224433f485d8b46079441d483d8a721504730482d8a0e140c0d848178c8e19049a9480d8102060c0b7480b868e0d3c662480581fa529a400c02d01c248d23f3c14f041e5a623dac101032205c23d9c5630d8e1ad23c7c6c5232d00261088e6e8007080c0048755016a000c002878e82f705ecade40bb887602ea3d0c6df0dd2141c63c84a105ca0b7c09284f08f3b08ec1ab828a8f370d5c37393130d421c141b985c90b8e26123cbc6e705ca0bec17c82dd03ca16842ce828f050e03ac4ad47818dce16f436387048eff0f4c22495368ef70aa406886868eb334e419b8b288d171b9c2e387b88d0f1b1487588cd0e0d190ea2486310dce170494d836b21d517deaec87528aeb05ac38c4215842a573a2b9c6310cfd13662409480880b464ca7543838d9a1322181c45107c24f9a168c3e109290b2e0db81b500f9097631687990fd202848d34259852a567a12ac1230046076a0c6c9630705062e31b87110c2e09041c8802880bf095416882cb0652017c0c58a750a6a297a0c5c031005e09640c5862b10fa23c436088f9056e3a120c5c18b04ba00c401783030d82063438b885f0f62223415b82d2831b00b4017818d25ed0c0e4c885cb0c5e316c4b089350d161c6a12ec02d005e24744548983231a063643187830319062e016802f0cbe1c6c4318783080a062c181818d1151062e38d88630f0621843cc802d006200bc48089691126097414e86c11d0a062c11584d912810c0e2b98637281e0c0a2b9c02d006200bc4be891711461b048c6886110be218c3cc87b10f06097414e82d3031608ac4a684d9856a05941ab8326860700cc05c80310e3621844318799104a1e0c321830310fa225c14e83ed12522a8a181c02d005e063202fc25505960ca402f89ed1262191cb3589c080bf017c43e88fd0606191c24888f8860700b401785eb0e36216443185db0f06483c181818a80bf017c11889d70a6a274202fc62b005a00c402f4405805a00c401986290e3621843f48799080a17dc12e89170ef6249a165c329005a00c4017833f285e0b2c2c096ab25e6186440087b309b208c412e87970f361f6c3c187eb031605ac2ba857313e915d6019897d2302298a2b9c77b0ae513664e289d713ce13644ee42cb8d8a1c3c1948033017200c401787210aea27444e2888f12ca23f44eb91a90f6214c44e586e9094231e435a82e5056a0b2a2bac02d006600bc343857512ea25a4478816b0c5a062cb6c93708d0f00b40188033113a224c43e83e90c5a08c412e8805080915d615c802d006200bc343857512211a1e0168031006600bc343877f2352062c0b589f48d0f08c415c802d006200cc01787db0f62460416982cb0d0e0b9452389f5149a31e48c38a2b0f361fac29b877b080228543ac857289b31364a13877b805a00cc3bd475988ba172c90d457582d61a1cae34573805a00cc5028a570c5a4dc226cc61b0ae50b463c084d905a215d43ac81bb11a61524515478189b20b442ba87590a8215140dd88ca8eb31b1c28686e90e061c1c2e885d305f61d6402589888eb31ba4286954310ba06e403645e98b96113a2baca4d0a8a06ec46e456b81a231e226cc2d104aa2a0c26c8a3f0ad62a749618a090c5215d43f48861256a1b044ca44d98a82296a168c2550ad60b4431284d9153a255440a87eb0aeb15d452d44d985a209543ac84d88aeb00b4019937089b315ac4e084d90d86266a26cc625006600c42ba88170f6a17a463c84d88bd300c401782e50f02266a168c2550ad617a43ac8a0d13821f9c9b48a990b4a186c2b9880d101620c436d88170f6a3c142af82d1133513663ce8a4285a30e6c018802f0d860adc41682d109b20b94521850d0f411f9e4ae887900621e74521850d13361b0c4e091c1153212144d9479d8a82297a3c0c2b705a11d6601880332a4517a612a856b153a188c4aa87db10be24ac2b58a9d231a26522b5c02d006200cc2b59277150617a450491f7132a0ca419f892b230227ac313881704621e722f4c56b14b649dc5418625297a32dc19488b50bd224aa2b5c56b0eb249dc52647598ad61d642af852915c2477ca5e8cb725e6186419489dd123a29fc45482310c7e17e23acd52d24ee27f22b5d52d0ad6189431389008ad700b4019883d0ad624449b887e70fb62b843c0456b907a00bca5e8329067e15ac2f4897513a22b8415c875914ad17a6018803323521f6c2f485750d0e25922b5c56b15c21eca41ed52d112627d448094bd005e0cfc4b4893713892006018802f11e2247447e86c305724a542f447598b4a1d623d9c02f1162223c44288a90b4a0ae43ac47818bd226442b9c031006616942b9425584aa294a3bdc4690801095612a88ac8bd300c401986c30ae9095612a8a930bd20ca4a5e87b28bd300b401787810bd617a441e876b02d6)))) (q (q (ReplayFast.packedGroup 6 0xb36a248329102a1fac009830d04922b8431886430bea15ac2dc868518f21754172835f06d6034418282cd0caa48e4b1f45b98ad62b84938456b80260c3457087eb28920ca440a82490bea15aa21ec43d0b7117d648d8915110e14c4487456b8c6210f4a24856b0b730dac38e80d08ad7512419488150fd6004c186824915c231e42b58581acce32922b5c30d28920ca440a87eb002609242a9c5390a6a3272124c2b92c6250542d187cb0f921c2c78287b105ca09221f3c55d07cd0c36a24836d061a2b8463c927086c3261c29e853b0a722fea1a2c54b15ed0c3631894490ca60c349d5925a861b18c4a248653061a0dbc33d430d8b020c342408553068a14644fb898118f225ec2988972868b168c00987eb102a58c428c89f7123614644fb853512290c3631894490ca60dbc33f43058a6a150c64a42e99c561d3429a853d17f90b366548c47068a31a2139d4d929b605f202fc231282a478c6924013a89218c42c0856b0b96215c17487eb04e6205416686430dda017c62d801315c2376c93a42e98b96194ca74836b09621c2a171c52d0b01004e2e58857070a02cc0e8858128920ca40098d25282a1f2c12e852d1b1d004e11885cb10ae0e1405981d10b025124194865f0dda0aec18287cb248e09741718cc71abe3504009841510510b8e17191e119e90b8e8f089f905d23822139c7eb102a512419482e3061a315c634827323090c363f582e3046a0b342b585cb102a5124194816b061209cc2a0868518cd0b8e2b582cd0c62172c62d87eb102a30fc6208c47061a09ce3f5856b0b9618c462d8273046a0b8a139c6310ad6172c62d827305c72b849fa8c4884e720543e48e690fd60aec36f85f50f9615ac37694490c86017c194865f04e6249417182f905f60dacb5b94e91386194c6ed873b192d0b8e2e5864321d61ba46508541195109ce32786df248e476c0f3834500260d843db82732c4a084c0a380dd078621a2166c56b0b9618c462d87eb102a5124194864328260b345618abf15a61b7c94e864f03ce0d1400987cb0f6e0b9414891db248e43aca7482732c4a1ba4329844109ba3242166c6310ad6172c62d94490fd6504c40a8329059a0c14a0a82bb15e50b362b585cb0c62316c3f588150dda5124321805f0652197c3e587c9248e39a41668af315b62c0444482bb0dbe079c1a2801306c2589417192c505260f0c0a385b8859b512419487eb0ad618c42e58c5b0f921ec405981d105720b3431688dd161e151c29c8b0d089e2c4a46ec5cb0d8a3ac445acb13115f14d458842cd95e22b7c1668ae905ca14e487586e915c918b640a87c91cd21bb432f864328920ca42c0805f0fd615ac2e587cb248e1b7c15c85f50fd2215c17488af0c5a0ac4157836b21d61c2c374851d16a614e45b4462d870a5adca74845d082a194c59b8b450c5a54ba174c1e7068a004c1b09625258a0ba414983c30b7115ae44e87eb102a160432188b511ba2b842b5852d1c0d15ae32188150fd62274a2488b511ba08c4194863114a2398c6ae855f0c8e50543e587992b6656d47168291087a4e64934871d0ad5237646e8ae10a6a39da46ed449065216042af86470a6a17e42968ae11c1d17e6118862d0bf122d61188b7115fe157c32391e1282a2d7459a87cb0c5a59ba451c54118e520a614896b68fd71fac2e588e08fd72384a24833f0c8618c43f58655055658fc57091e10b3231e43d3835f0efe596a3f5c8a328920cfc3f58c4f056e318a3f5c8a30b46512419f86430ed6157c3f582b7198a34dc3258361045a4784313881b105234cc1f48d2e8fd7512419f86430ed618c46908b0919a247843258d831b020fa43f548a38b46512419f86430ed6205419486c5116a2374451870705ca23c447c92491a4223bc6c348f9998a23bc67648f198c6492462148dd916a512436288dd06be1c1c451c6e928920cfc451427f84fe435430b48dd8c6258fc15586550baa512419f86430d8a596c02280ed01a21c1c37484890b3122d6a24833f0a0e228e5708598902b2054451486786920d1c6204815a3c22b84a24833f065218c4321881506920d1c1a58867116a1a1462d8cd70a62336a45ac34b068e0d2411885cb116a337c66e8cd315ba157c32386270bf122d62ea83430caa0aacb1f965b01da1dfc24787a7019a22d45e44867935a336446e8bca902b512419f881513aa360c1a8834f17ba23746744815a8920cfc321876b0c8e478431888f11a422c246c083e911c21fae31680a10b46172c6c393632ae6205466887eb10cd23c6a24833f0c86478457083290c620d441a788e10a82172c2d1834311e2339c4058ced18f20adc17288ee91e3175432a82ab2c7e596c076877f091e1e9c0668bda91c3512419f8ae10d0a166246ec8b12d3922d6298858e9147512419f88a318ea0d1c63448a395c2228c1a3853518d5228e5709449067e14d463b489d913a22d445148d38d820cbcb6948cb865a1d1245ac545194d22c60da81b713ed22b685f9123058e40fa454c33f0d0d228e0dd8b8e891314540df81bd135627dc2449456913b32c429a8ca6912f1ad426183850171224e2d2936291230cfc439479b857e05cc19046f585d61b6437a46878d0e0dca1c6c33f0d8a460c301831f057e1acc354832328da17ec44981750f360a1c147804500521a1c3bd92d3071a) (ReplayFast.packedGroup 6 0x1dec45492d30f724ecc47cc3dd099123de137837104de0d0c3ac82a9054e1b148c186e5102a47949c185fb0c0246bc00986870dce23dc3858eed05a20f5c47c8451118123e67e290cb228244b412982c3189d23de28b89708eb3004c36291e5068609bc31688152306180c8d78759063e1aa447b806505f222a247bc01304de23c607a82b28eb315bc47785f511e2075c86590c50eb20cdc2348b1c91e35b2467648ef90163482257c075095d18b607b93bf095f01ec159426f8d8a460c1a1860323ca1c9c009862d04de03dc2ab82d12a760f7c38186a90dd20c7c2cc426f8d8a47948c185fb0c02004c13784af0376069c0d2888911c349c446ec6e90f1912bea5e86c52306180c1a1801323ca17ec1b982fb04de05e418f86a90bfa1c3cb568601038203a4444878d06c109be3168343102a1b148f291830c06004c191826f0c060d0c1919383037612bc1a181bb0c060c8c1b985fb0c02537c4608889036e06ec02280d108a20e9c2cc48c1853e373c6f3429f853e37042318dba895f0d0c2fa8c77009e033429d8c7084df18b41378b8306a2318a137c6c523060d0c1b982fb102a47949c191af297a0704074804f095e42bc13790c491732e0c63a8169158918b6a5e862c914b422484d8663214118b61a1837305f61b148c185fd0bf646bc39380130e1e18b437486850a0e1284a6a84c907ba35f49e292db00420094013804f13bd18b636291e505fe0d0c1b988152706460c2fd8601002649c4444804501d20344b388517019a219c2b7862d220e2294860824d1f6122962a790c5049a2212444c45708b6221e07b964690d314e466b462d90ce0bfc3164857819a013a316c62d0662202c579482982fa516a40ac343235e078c17c88c08bf30cc42fc47eb868e366a3e4c53d0a7214d460547b78342416239dc6e90e751d3680688ff1f891ceeb0387028dcb180c2fd971e8c87190c66183531761190e1a78351173118b619588668beb310c1a78c628b7300cc018802d1f2915be2b78ceb069e36122b7c349068e336a257c4af069e15ae1a48353178512be21e8347198631040eb8cdc887b2e741a88cd086bf0d7c1c6c05f068e10f46c8435f80be0e341a784af06bd0b362b182cc86bf36048d7805f06be0d0ca368d9303c22c2c0eb833721890e361c68cf50a6a33da257c33f1b010e361c6833f1b8214d46df438d80be0d7c1a186c5230646bc2fd860306f20e346e181d7218a0cdc58e4379a98a078c153828686bf0d0c1718c6f18ca0d3c1c68c4485c70d1c632405f80be21ac8c482e3282a0ae41af8329060e2b1c0b58c8486bf4624a0a82b9158e0cb499388a5170a31141ad913885c7017c43782e3056a0adc6328d811e0a004c362833f2626460c8d78d9719a617ec6c9888f11263652171c05f10de491c436801305c6321c6458c6f067e46bc632889d0dbe1b0c6bb835f0d521b9c9898c892abe31121afcc650dbe1b1419f91830c3217ec8d7801319162274320886d1cd221bc41292471e0a0d7c17282df05ba07941bc859d19121694aaf915906ae31121bcc89d1202322c48285a3276615bc333866506f2080c072846d095e052497a44af86ce45521afc90711520d6429e8b8485c70b8c02f835f10de3c14257876b067e46bc45c8e1726c6168c1b390ea895f017c1af84af10de476c78288930ad60cfc8d78d932ba222e41ab8cf88ad7017c4368e691b82360429c87a11b790b8e02f835f095e1ba41718dc10a7236f2171c6e90d52017c4368e6910de3c1419f878f262646bc2b5889305c6364a2b5ce010a823822257c86d1cd2004c6e28e1d067e365c25786a90dd21e3c9898e0317ea1b9467d44afa35e38642ed86c50ad60cdc59c435f80be21b4734886f1e0a004c36286e707ce0d7c6e28e19067e4d8c8c18d970b4617ec875859d05ca079416e43e78dce159438792f30b7a4c1c257885686bf1884373805f10de1b141af8dc3067e19048c188b90bf60d5c67c8295045a56ea1afc6e700be21b4734886f23b63c142ed86c503ae15ac9b183290b46460c87585fb05ca0be42ce81e303ca208c16e8d8119a60d5c86342dd8dbe0b72186c5a52c610b3697986350d8a1c3c16642e39bfe2fc43728cf8859b1c1c87584ab09624decaf381cb0b09017e166805f00260c3415c832b282a46841af8e130c420b8c9078e1085c71b143738657259e0b8c707435f80260f9c1af456b8c4e4b3a171c6e705c50f9e19586412cd610f2186c30d07ce1b7c21ec5351b1d0f9e186801323d60d7e29a8e0a861b017c6e0833f235e383c0eb8e050a8a2fbc3c78359057a2ccc0f08337217d0b361668df30a863812166c05f059a0cac29d80131bee1904b358d8c85c716f48f342cd8a7636ec19f853d11720d645f4405f990e14d464240138d8a51243188329102a1fac00982e3061a2b8402f835f0492241c643853b0a7232041668c8286bf350c4b6853b0a7234f469f82cd887a467202fc7eb06be0b34570830d00262054a2486430d8a0f9c38386e900be35a46ab85311abd0f9e1af82cd00261faca2486310c8615ac1188329131e34a421e95611a9a0f9c3e5456ba8920d7c00987eb102a017e1948647241e08c4312855d10de21acb37918900bd0d7e1668ae1289218c447b8c5906be10f4629435f859a0c345708c590d8a1c1c374853918a9)) (q (ReplayFast.packedGroup 6 0x19862b78874895b0ae433043038d8a14a428a942280bf478401a833f00261b14387805f283212b401286f9060614a428a96bb098e1b9c3a081228df31be43c7468788d21a1a028c035067e0ca40098050868b0d145524303806a478402f9419004202b41ee837d046e18d42d187c9067e0ca400986c5121e49c49d183030bf6195cb5585dd1dda12c40398707092a1b441af856f07cf24442cc89010a822224b18926886bf1f248f08013122239c429a853906be11a4a6f8c9c80bf1f248f083e7109e174c93b805f07ba004c48788e1036a223c0db82d0911f56044f4438d806a0cfc6a1838d1b8103ae075807c80bf00d48f087c9067e004c362870f00be223c93b890e82db05b4559967d17bd05b60b68b2502d237620b6c16702da2d6a447d419095a00943c7813d0dce1d0231ac5792849017e0da87c9008e0f748f086c5027a009401183990c6a174c0db958e80a3017c62880511a5d22264448c570e8a311a444c5410a6a327a442cc6b0a6a31a23e4c03506da31e23c6c6e928fa1e323c7c385283202e49504727a8b606cc074807c80a301446a34661856e36122fcc049043601f22f2c0cd25a911fe0db807c860b14d463a429b8a6a2b32028c6412cd6348a01ac6c5235e460c00985e50bf200d418294bd00a2396c732846916ba0cdc050888480a30c142fc80350bca11fc02886c52306180c8d791e50e4e004c330800f0f1e0a6c6ee478fa7a60c940f086a9057e1f243b5c4b52841198618285f903ae1b0c01a847f00a21b148c186190bf6004c5b08661164648a45518b112382485c5af888f10dd198618689050dce2d7a182c035002632ac8d7889d0bca014436291830c3252f465284690a7214ec64e8c9318d21b7c8f5886f104a4c342d185a52d4100d623f86c52306180c01a8323064a0d6435486b3057e0c1429a85450a822e3446b8b88860b00d42a28535060a1b148c1860308fe0c8c1ac92290bca0fa42fc94bd174e2acc3279572860b00d423f86c52306180c19282bf0d661aa41918359235e15142a0830511ae303a182c5351cfd00d618280350bf211fc8d78013297a198429a8de28cc3198414d85351bcd0a6e19b81d7235e0a6c8a5942521890a6e36291830bf646bc8f287270b460a6c2d284b50ed61f2437381dd0b39198629a8b24806b17e42f280510d8a460c30c91af23ca004c15c832b046250543e58799297a1e3c2ae800f2c6200d4816966f0dce19843238b768f1f1e3c050816b2b151e3e29a8b66860b150429a91af0d8a004ca5e8305193e1e9c283878f18f117e62fc8c570a6a151462c81bb16fd17e600985f91ac217943629183297a356c57d8469014222246998331110922262fc847f0d8a460c301832306b214f45dc45f98bca11fc8d78013297a222448a86410a6a359c57e85f91a69245669c8b03127605ac8484889a97a11fc36291830c060c8c1ac85352cf51f2619b81d72706407a2f2c0510d8a47942f289171a81179602886c523ca52f402f85351a8511fea5e85e50d8a1c9c23f84b5235e479448a45e58d8a460c2fd85e508fe4794ac480510c0246bc009891b297a1f242839275121e069c444491b8d8a47940288917a97a017a3e4cca51cb62d6c00781d7066e02846ec94332be63eba0e5c1cb03c117963e4847f0a7214d402886c523ca153402f91af2306004c28392691ce22d3464e800f0bca1662482c2b9006b0cac01a47c98f92141c23f48f782221ad4987817c8f1f1ba41d983a725c911fe3629183120a245c2fd88f7238647943018601002611fc3c7888901ee069cb38478f8d8a460c30085fb235e47942288457046e023426486b30d261e3ca66447f85f60be40dd817908fe115c1b3808d063e0afc0bb447f88fe11e403e49178c0217ec022804b08b5245648894ad046e1e9a488d6650a6a14e46a9490f8f92243cb088c18921f15149254905a97a2412483d4bb0a8a152c59f49058d8a460c47b82fb0bfa1c3c47081a52d5924066528e5b1bb20926195824891f3344c2308cfe91ef004c36287070dce1c2c47b91af0e824714a9588f891fb06ec40a48f7802646bc38586c50e0e1b9c3a086e9230618042fd87270bba3bb4039837303520704900855729f6114440ac8150e72387c2a48bfc902b15042a2854317f51ee6234845f168d1dee5b58b3308c22d022fcc55d0bf11d661a78aa28d0f118464a458f8696163a028d4bd00a10b8e1a88b7e84df1aa418f405184de205436291e5270646bc009875900a21a1c49d88f70f72240448282e30ef623f4927490586560cc41a38af28ef71b148f2872705c623f43bd915c9203433c8b88fcd04a60b8c47ec469068e31aa3dcc26f0d8a014400991e50f7123de44e832b262922a6129856d11391a1e028826f0d8a479400986870f734efc1ef94548d0f01448a586c523ca4e0c7da8815218a1d6413791af0e4e4504343913b0ef712c4a2a468787fa15b41a38d9280a309bc36291830bf646bc009822500a2177437395db1309014636291e5270601e41f183e107ae0f7434386a70ef645047da913b227e451407183fd00a11dee3ac86c50ef647142644687868609bc03383710d0d1dee18088150d8a47949c1877b1f1e426484d825307fa0b8a3bdd0c5060242023acc26f06861b148c18603235e004c3ac86e511ee0c7c35486b3057e) (q (ReplayFast.packedGroup 6 0x296e1ef84948d97172403e46b78d961adc52f9108945328a425984ab09621d6c35a4a299296296a40fd56d103e05dc4b38a2894d3051c50f40398c0600e21f8c3f1012d29960a588d494c717f43068428920b17f43068430831b0fbc482818c929b51b43cd894c94c3090401449cd864225bc4e6832294bf09b486b4a1f85b2000a4e2c03f1389285e019802d142d286e50d8a1f2152083487f416382c60bf2524caa9154a0cbc55e49e780f64f023d1ca4913ce18743d1871a94bb089407547b996fa2cac1978b048d971b2c35b44619bea38d46fa84611c1d1dee32f877b0f72118c5974a5b896e10aa0aec15d259529660e481e094af186c35d941f28712956669846919b5294e15f802894a3197c6b985ad1ae1293e5c1832f172d24de49b81b0831b06340144a4d8296527a522c61d27e62912524ce8f1d263a32523ca47052a22742d68c5e948f332c2d68cce948b1b043e64a4380f6078a520c3e3246528fe10c8034938b010c4e246878d0e319251ec65f1a96118cabe4a37870a02e41be9302946707fc0fd82069437287c50d4a17942e3e82018c02f006200b47ba4a29811a115a2d9ca29186216a461745ab8b5e16cc2d58e8a92971a744a54a2d85ae0b6c86f4a298b5a5b52513c6a11dcd11b651383b688cf11b42338bee944f159c950405389ba04040294a23839e00a2510c5e10bb20884af843b988a60fcc1dc4a1f842208241078a192175285e7e086631f7927f650b89fc9437286450a41cb839607842b486b4943307fca398206942f0f141e69110942b082c10990ac8fa700c42b683c90fa5284e11b837b239d28362c48d289417012410b807c941353ac9c98f86940f038c06d900c9337084c4cd49e793ce06c2502cf271e4a1ad2075c04501d52806024807c93fb44641e4910c93f34024801901311523fa24fac0db01c63fd24f6c967234527ae4b184cb022a24124f3c5a92c45277e1f1851e90971904986884b2d7d27761ee837b046e16f41db49d79d9e12522ffc5ff0c2210ba4ead2b70d7e4e5231dc20f13a915de2bb863a93ab052c9e782f6812308f4048828891f3197c67988f919ed106620c94c893a3012c1e8807c939716b42d28cbc938b00f47ec49c181fa04b21c0c381099526b682b898720f523d602188f4935703b4480499b879e3b4a4cac26704d63f3a43ec87d027126460798494931f1b1c8ca498b98b60aac02749878a3e133c4c2c83926fa07624c1c3d509ca055c28f498180664bd24bec6110bfe1c3c29784b1267125ee1a3834919b11d6e2fe860d085910e621c95090eb6242a4bac0e30e621cfc3a8874b29d6117c052497392e643f410490b892e7082c10790aa840f25cc103821104064382103c97321a2081c87f4973840a084c10790d892db438c101910092d30b1416490b292cb35ec5964961842657924aec9f307c64c224aac27912a7085c0fa4069828a0b5c03494ab05e525369a38028928336b43a195d31a1d24de3a1846908c637e249ac2eb03ce0b72498d46d06b255e2495c5ad2c611e163e393130f0a0d741539176800709a400140078882001a36bc1470dad249e1df8437000d1e3e220878e924b45bc7e583fd22c124867fc84392229247621d84372015246e105820f215d005600a8917a532254a1fdc3fb1f4d245629a8b4c92275ba40d84905871e00a2480c3d909292386297914891af281c494488f82be03dc42a4523a342176c15d83470a451a463158690911308c4199849090eb4d3490b48678942141426447c9808a282a3c7c0db000d1be61ec93be8d8b07240ed4133879604ca049c08d01260a2a330c02f293517d620c95548af315e40ee45e597a20bac3a1447f80ee59d21c6c65b0bc90c0e43385f480bf02847cb4035839e07e2009c03500261454181805f06da1c2a166c16b17c5004e3e48013121d03060b58bca80a3154c2c0401380a219848f0803500261b1432d80cd059a1b9c1c6836f25aa030403d8494859b196c01a82cd0d16576c1b690eb1efe172423f42cd819a196c01a82cd06de43ac17c92d4871b198402886c5019a196c3e4803508a6200c30a83f312260a2c8e8836b21d61c2c28b94d280a30e3402846c58f9249c2028c035067e15bc0098035067e1f242c091e100a20f9c2ee89111ce21664256958c8cc347843e48035067e004c1a1835b00a20e344888e710b3212b41f385dd2b1a16022eecb4f0a822d6a1f3cd030a8234221c6c7c9006a0cfc19480130aa614d429c8e710b325a5c6cf435f8046048a166c05f0606478400982cd01ee0b42166c03523c2017c181838d0d8a1be4166952b09861c8443a946b0046579ca12938306bd0b3601a805f0dee1be48f09383071a0c0c16680130a2e177403982d1284a0d7e1b7835e871b478401a938306de1be402f83030f920cfc00986c50e1e0e341f388750dee146428b878f059a177409e8073021e0b443304875aa5613223c7c30323c21bdc16685170bba4cd410d878f10960ca4362856f122239c42cc963511122414935484b8dbe1b6c36e8da28cc3212c33043e7806a017c37c87c9067e1b14a3e81590246008ca4c887507ce1a94b9984b50e0d0f9e181856f0246129408380230b460ca4362870f29aa4dec36884c30e42579c1f34875806a0dbc02f83030f92243c3c7c285019a238237cc36d0069) (ReplayFast.packedGroup 6 0xfc53781452e8e0364074836d06c62b7c41c876d0ece1d5c50c873113fa119c80688ff04d6454a42dc5070056133c1fb885b130612c46508abf03562474a598c9899432b8c015885b096a29bc53b8ca1034a06b40d588a51912311a650c85b09ce00ac270ca77096a29bc27084b3062622940bf8c2e993345948b58663222932560bf88a490b7216c57180ef06c631be9f192ab0365216e547803f0056133c53b802d10b6063c25884b514de051441c8b03157e1db43b38be318cb0db450c4be397c61cc242dc02b09624f54ba380e910b60ba2597c4b318be2cba623c17f1889081e1b6870483bb0834109820703ba42a25f1d50d079245c25b8d3d508ad2a2626f846c91cb5b3c472477b8a6a3362042c53b178d00ae7b2865f010a141c54484a100565d1c99a879526ca1bac36783128057197c042850715125d1c3ca86eb16e2197c5448507010a5d1c99a936501d25d242508ae317c600ac4c184530ef500ae267802a985f27ac0614b719ece29ea571c0ef2e8d2a265448a6a95bf067c0d0900695131424042919e93ff4d944ff85d8943f2cd42fc920a942b17649b291ef13ff086c905402b93fe2bdc01549ff87ee227c4ff8fcb223e311c80849ffa0aa20e483c49eb8a7a15145ad49d5835e27fa4e9c17315bd25f62aa897c9383188c4ea44d98ca6136205dc0df01750ab632a82ac84b3188412c47c5807a1f1239cc5430e7120d61058834936f05149eb49ad828a27024c8c20f1429252e0ac9744920b194caa844a787e6129a308c02313a5093e1ef824e8013039400445ff8c7e47fa25dc711136d0fc654491528627317c0bc41c980364892061cab10a6a2aca042c36d018603bc042836318de072427381b28393072425d8f671eca05720e4c5050a12030c63781c901de0d8c82a912f14d6052c2fc8313010b02140544313a2ae43d416a911f04ce45bc072818f191240441428a1f20f2139448e8cd485db478405741c98a0a030c637865f01e64bc44c88a2723c20d8c5c283408187072406184bb097224947b38f6502ba138c2738ae28187197c1ef80c32a750b06303861108b5030e1ef845d0392197c27c832923c2128428384b90582319406189d70c6e06ac2f785d90f4645d2160c1c90972241463791e10cbe321c1b182ec839331bc0c7865f0a1214142838363036e0724160877b20aa2bdc6448987035641e2160c65f18de0d8c0db81c90a0e141428484a1031e2f8c16081ab15ee077e32f8c2f188a077c33185ef0bb226b2160c65f18de0d8c0db81c908560e3c2ff93c909422f8c8f0894b0a0e141428483f1192a011c27384e5026e01f41898a2916e227ac1608228992b31bc1b181b293d7178c0328a528393252c28385050a121284643849523c22f8ca2d807d05da11240d580c9297217bc34c86a30d523b7c2ec89eb082e52d40e681c904510bb6a2d890307da06cc27384e52a7a116c1f8860705da294c25b4c9395ae2b140f58ac299231b1c2e987048ef745bc57b877a9913114c27281b2990f0f7c640c0f7092531be0d3951b18dd2a0e82990cb225a454c541907498e7118c6404c6f8a1247146398435031e133c6374c838be60eda639c509238a06dc0d28505031e197c267849318e5320621d856f200d31ce2029011087645ba637c1a5080b3f2c82a901120f2101441c4c67a216419416b910098cb03b4aa24a1b88a60a8c7a34a199432286a62fc71126b1314e388831514061ad2628c53b0a6a33f2623c7690eda1d243ab9609052a23fa622cc450a7614d459f4c459682150c5ad4abfa2c62afc88947b581061ed20efd101206a442c0ef9064988709a47cd4c3f8d921c12618c437222930be8299153225a077c83a4bf1a9a60dec76f4571a80215c25f4c04b0052258c1bd84ca97c71b3c9f54be1a73249a25edd1eb23da21da5e1c5670aca183430296b4976338142a08dfc973317ec3018286971f321414a8cf486270e3c25b82bd057e0c4c1f88028922b177429c8914970b4c641934b83843a078a5bed04120720b0c8114b778dba1d125b8c049039e0632529c3411856294a511c04b299e0ebc5114b5f8c36188444e4b4f8f36048a5a3cfd31ee205fc7f14b45803e02a259cd31906452cde4928ae3a2de41e48b49161086e2b8a59ac3e32b221762428c3e310a121169f18845015529f653e8002965f12ccae1491d923a47c2576c0df01ca3fe2001caed00052c9e30284b709660bb258ec3c310012c2e7fc81a32215272e4e5889c96070384071911a93eb03844fa4aff841608148534af7a13e41540bf8fca95e3004c2974aeda0ea43cc16c912c88ab08dc1be845495cb0b6487a4adf82ea0af40144ad39bca4eda563cabb154e07ac5544abf8cc6457254fca8114fd2a760e681f4953705140a5906695332f045bf833317652a365469120952f00545504a95896210b2549c17f03023ed2548d01b030a3e32547d07b20ca198c83a4a8da1b6162488a4a898cc64562176c5fb05d9000e88d90f3225a41d4001900c950b429c81890ef21c6418c541c2c700d1000e06e814700052a0616d82d9225529fe838906305aa419a53ed00d2136064483a402b8056227e44f909e80572aac0158ab294f712ec0ae4a779f4e3f343318fc494eb019c031851e94df40d482b866320a529ae8b7911f0cc645d252fd6ff2241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e606d85b49aef081410790da9ae7308c5ee832f1771077610881dc8eb702e41c2875a9ae326a41934d5d8482025a6abd6892431353610f81da9a8f56b43714d438ac61b3c08845cf8b9e173403e46758102020c7b94319a7a60c641208115005119c686a86750ce209da69fc083032e5cda54cca991a6e551a54cc65308ae551c2e083b8949f293c54c4d3da7a60c8c120818c99ef11d432994e716f50b461ee85f881f303e433b82d099eb03fca8a95ca8f6b1ed4a2694c098b30b5c49f4a4f949e0cac19c8be6965b33d462c8cf686fb0df45964d3787ae114a697d18d197534a607e8b3098b333d419d833d18b13496692833d066a31da692ccb9066237aa691c6c112ed3456635834718ed33fe19a843c99f737040f58d908b1f163c67d8bde99f333e465c4cfb86a2361267cc231107f37ac7438db70c8220fa574cb131df62ba443a8b6899ef2bf419c8ace99eb32e45b783371add103667a840d067249fa67acd6f1a6a0ccc62c440d99720cac6f540f381e6555498c840c89af45cc83c84d722d133c635384c2965b08dc5974b07965a2c1c1958ad899db0d441a58b0898f701e417e493b927631ec19b8d3899cf1cac5ab4ce3adde2a8a348c6911595334e1968dd08ad7190c6698095065e15aa668cc7b067234e22b5c56b19a1223631f888c9337053c4cd4cdf81e64e9a66ec23b06ae547a66bc1f305112a7610c8a9c989f0cf46274cd586660ce457a47a5a206451c7d9900104221e92669ccd317ce0d4c6784cd3869658aa501ca031879333e36e86df1b41332e6ec85411ba9331e243848300f9330e1089234997b1d443e24abf957e37aa658c6010c1219fa501d6eb17cd13d630786b1140613d2653d3e3015a5554045845696532ca43a14ca181da102cb6380d2993314bc25895f896532ca40f58b1698e75af45b14c65a08a424c0bf8fb698bf379c0f58db298a307ac5e64c43962607ac59245738ca615ca4cac9951886099c1358f6c9887310c7b74995932a05fc628826704d63f72628cfe104d2420a4cac995205609a47e84a1bad4a286a530c115185629841934c47961a5b72047c0ed011d2f8e839907b0b12418a5a4c2371d06475259ac6552cb92cbe329845a880b45a4808844108092c7e6f08e74961b0f8c1ef868096174584a599168957f07ac6db4a83857636ca52ac0450096114a3d1c53d0f45287e6f58d172a2e36da26cc4d90c021c7250bc26b0f4927fe35b895093fb366c2a18da692fb3aec4be928e93970e14292497d8c46227242dd3831f951e8e29a8c1e8f1f14d4717468783a2553a2cecddd068e36aa2c2c3ad005113862ce8eb4887b1874053431385ae40f20fbc5050a125362015c36f0055077e5e58535179902561a3834f087900ae04a81f70cbe077c76c83df0056403c2b185650ad2004c0f08f692dae272a0fbc65f012a077c0fb85630aca0ca427c85070f4659220efc65f00560254258869d0bfa15942838b34812b077c01584a10a0e12cc04a865f09c25d1c3ca86eb0625138632f802b012a077c270958907c654ec1b1836d096a12840b0818f034e06940db83e30bf20a14001858509c6114c586878e8b0b17e41428a2509ee01f474081ff150a118454f8a5489c30d8c1b681df005612d425884a10a0e12cc0b0809507c6197c4fe86eb18be0c4c0c781a7034a06dc27b85ef0bf23a046438285000631cc58584619faa2bfc8808abf053f0b1c85741df805612c425085070966025432f81df2e8e4cd43ca93650dd61614297974712fa2b8c0b0919f096200e431b91c905d1077e01584b10a0e12cc04a83e30cbe077c37589fd142d077e04a83e302c206dc0c7836306da00ac25a84b10942141c25985a30cbe13e4512807d03fe088442d81b309c254ec9bc8a830a5e1c8419f858503be287c51e829f143224dc23086d3068e295c0eb868689c30d8c0d9809507c605840db85f9031e0db401584b50962141c259865f231e27f427089ff188a2a14637803907f628649ed8a1584ce260e6288cff0a86342242dc09507c605840db84a1144a01f411081ff0bf20d8c1b6802b096a141c32f898303562854a9d8c89123a14bc14282ed067e216c87283fb161b2bfc47c4a1587c605842fc81ab050a141c4c184b50962197c1fb918f142a27fc532c91d14ca2bfc585ccfd0a6a33fa57fcf5d04ce09ac7f74a65a202446c81a911522262bb4532474da0a61d3477490748f1f446c8328fa7206a44547fc83bf0f1d2b7e0d081a31fb52afe585910115fe28868809065206a01a48854a19a0923eec0bf909487f70fec81a4191832228640c981971fb528667f2819d20b1064680390710322425250bca210a5d27f62ec8637166927d64e394b88b0b1c3c39086b520fa4c142c2485b96922c7c0f58b0c89c312cc2588a15083641f43e4446792ce571204ac02b0cbe0ca427c84cf0a0e119c22e83df094214242588c872a76467c21a936707ee106c959852d06c61e8c7b59163296645ac27284e3088e11240d98095165d119e015885b096a119c2708a6f034a06b40d58c89270622946238a7689c3119c42d8507151e4e0c01584b514de05140c784cf10721d9c3b685090a0a261c01f802f096229dc0bf88a5034e27d46328be3157d119e571802b08ce139c270446795c600ac42d8a8f096a12c42678a77142e) (ReplayFast.packedGroup 6 0x3d0c34584ae860f10342b78165060d029e2b780170822029c65d83351bce36146f186bf2ca9029e00b84111ce20f9c5af80a70b311a3e7288e551baa33fc68140a7814e32ea214cde71a262ddc6b544118dce1b1ca0d40f38c822912045c0af015203cc20984110c66022c21446838362332c334c1eb0c03369c2a08da08baf1b7436d8e4e8ba72a0c9cf44cb869e1b04a6844478c824dba035d40900d6384a1dcd043061712d48a44307943e1874185830687035c1c42c430b8d121a3cb0643078e3621642ed91a1060e379ca288d848613146428b898c806f33e4a04885923420c1c18582311a29005e01b8017051b279c0b142358d6635c201bc161036e005c17c89f306e20d9c38086fb0a2e257c068859f008a29b41428a8d15fe254200bc01706b2005c1b481af006e279c53a828d13de49c2104d4650c662a52035d7091ad500de00b81af068605840c781b706c60d6c009806b161a082401b85d70b9622c45338a79114e276c4d889510d7e08d419a82bb12f900de586865f002630fcb4a86e7006e4ffc2978653165e2114a69840d004e1e940fe90e6841306bc54c8a1c80d7004c00b835b036e0d0c0b0806b08ba0f7ca9d83811ce20824223807c8413168c2e485d317c2186c425406b8026005c1ad8363036e06bc0b0851724e201ac2978e7114d617e420690e707cd01aea37845317860fb422b86070c162b4c8e780210151005e0b083b929ba03dc1ef801700d60c240d38209088e25aa104d4dd19ba0f7c364801301ee0584acb91c524e2194c23a8c9929d20df42658edf1b1a35ec1044309a8b625ac4fb94ef26ee30fa035c3b929ba005c1ef801301ee05840358e2306120dbc15582af12d615bc20689f3146a44cc26e9068861305841dc80f729ba0f7c00b806b1c46069c009818f006e337c9ff84350ca653a41be83090ade14bc894900520de3edc884914d028e53ac5d88be1041e0e1c65e44ab9f76442c0708d888613262c2fc961280d7005c1dc94dd07be004c07b816128b625ac4fb8c3f0dce00dc9ff852f0ca619ec42288570ade3edc48a8bb10142014201bc47524e1005e1dc94dd07be004c07b81612a76124c035836f1416005c184879b28da0d740ba84ab009626bc9598b2d006d12ae0c684478c0228d200bc447002e0064414444780260f7c4d7898d07034acc206803680d70ee41ef80f7092654ec1f694dd0d92058403587110f8e0c240d384070956111c4f98373062e471430b841b17e219a41c044aba9ba0f7c07b84932a760fb420387110d92004c8c5837306520c54acb84ab0dee4acc01bce7107ce01444888be1006e1e644308d2e89571ad425b84ab086118062a08a4a86131c441ef80f709265374364816128b613d418481b327ca04f435486e7004a0c9ca7a953c861330ac1ef80f7092654ec0d580c908924f8c0c68963057e045419384b50972180c4eb406b87720f7c07b84932a760fb4a6e801308ba058403581a70be6101c300837306520c244f994f529a619a62e48c3e86130fb422d82c10c7a0c22304c0dd14d10c262b781650b320f9c11a83090f96209430486f725661a0a304ce710d9230fc08885a302fa53646488be10c36182433446838ade166448a83e717c208d441f86bf0e31182673883e7052a0142300d61323463cfc0f889f280d70ee41ef80f72a76058430083df09260fb4a2d807d036601ac48a9477027a15bc00e80a9143118061dc83df01ee124c0d580cd089215bc2cc891520e2454484a84dd02d6390a203c605080e116a035d613234607c403544afa7ca1c9a05ed1d901790ee60b081b7077249c425789df07c6175c4f444af8ca6295421e904f0d0510f630086090cf10ee60db8161031e0ee44ef86fd0dee0f8c2fc843d0e2249c45e18a5513d20d749f288cd03fe174c11085c906e6057463784af034e0c549338452895f2ba454283fb1432099c1f3443d87720f8c0b089df036e49c44f485c9087a069c22985f329e910f61dc83e324e2058452a88cd2c66277c0db89e90b922f0c37b86fd122a10f40d9806b08a510f62b78f4302ba4f8c50c43b9a4e2295421e81b7122a39c41dc81b1276a279c1ed89ef034e033461580511222076c19b955317c216b494883e6877349c452a843d1ce2245438881b702c212bc1b796331b1a01444c781a7062a4aac2298a7707aa02849d88bb10772213c5b8498f836e05846158517187e01f435486e7170a0c9c0fe8c950c0608a425c898f14b112be21e927114aa1e6ca368967095e069c22b860b04de30fa257c3210d5230fa21ed27114aa06dc21e89e713de069c0d580cd276a0f542cc89151ce212bc1b788a5151e05ac1f38e43069213748a844afa76a12bc1b9443da4e227fc1b796330652004c21e81a708a60f5461f85f329a510f62cc89151ce222940b583e7087a39824ffc373002649c452a816113fd363e6c78dd50a8e37326c7c7eb2da6151c6d049ff8a2e263420689fe9b1b1a7c35387049b13442c8389007225629a48774d87809e48b26c1d047030a3ee24ffc56f227126468a59043224e41b4956821300d1082624a89ff13ed07764c881dd2176082487f47358c3a1cd21f8c3f1221536060578427884e548250ec681143a22c264aca6f192a29da1c0d4f5109e0e026bec3270681287651a8547143935ee97585f9187d)) (q (ReplayFast.packedGroup 6 0xadc138417d810e0c7c0be4841a8fa12d4278483f87961302280c3cb0a011fae3f58d4a907b132c6a8449387a6124a419d4ad23aa1e9a414d0d31fe11fae2a68a3d26b51c6e25f8686884f03c421346fd82fe4102207c4c7081e132237ad03d211a05fc7d646218c424242343c1592595188654990428b33382c22f8e2e89f713ec37a455385560d6c24dc34106e508fe11f86010a9a49c220fcded1a723334695929d24824dd2098c6bd0de9014640982b1055e48bc8bc871109ea54d412093192bf257ec91b8051135212f40b982bf0262045211fc23f0fd6107c2a986011122126a2a9c6010a9a244430086210aa60cdc34385990e86375cb4b8da48d0f0cfca1a46218c02126c2a99293067e4e0c49881e10a9a14d45f08eef1bf5107e300854d1222188430087eb0d0e1bf42a685351c96107c7b193428dfb1bf430046878aa61802310c6010a9a2444300823f0fd6188424dc49b0b33153429a97030b311886300823f0fd6154c37e868f09360fb42a68e710a6a1884725871b10c23c1441282651c8a18dc46b8d01281e096224dc5351c91107e3cb849b2bf259841c2918117c10ebe19a8c4e861314bc7e5429d9bba232c686423f905208fc300854d1ce2004c3f58601053a14d43208c9d1c96374c4448d9e853b20a41f68359053a235c3728308853b180441487eb00261a3c3208535193a354c7258d0127de1b04ab3829510c2391420f87990c6e168c343829c86130fb446b87c706ba18dc1d7836b061120a630087eb00261bf629a854d0a5e32746fd80a110b51a3e37e868e8b93200c2e48d3a90070cdc196833b18fd1fae29c8600875f0d6c49895e31d361f1c1ae92d102ea0a9c4e99177075e0632184c0490d920c24383870b0dce47443a089af2b890a7e14f91008ae3186c2b847a5803e08aa248c5a909211e5e32993e3117a329a39ac0a10d191c6635c93f08dfb0cec19e8c548def1214319842e8dbb1b7c6cf4697867a0cec62b468f9ab20cdc651468b8cb20a2a344c7992d0516062d68a568aeb16042ba468388a60f5c21e42398472335a334cfcb2292061482a462387ae29722e4c32d066231821d4c6570752171caf041f183e21724ace46018376005a2f5c6d31331175e03e896b10e1168636387028b03151c2a08e2e8aeb391c2a18e268ac319640f985a08a47148caae8aee89970cec19a8d30895f0cec19a8d32873347841cc8382893757e44278904892359444198258845718dc11544758ac2126c421444790661992170c1e505c110a69598b6687cf1aa43834017802e2452183c23b0caa0aac82f89f0847f45e4458922e80a31c4423a88132a6a4abc11f805080d70d6419f83210d421c92028c029071e00e200bc06b002e224403580170e2201442c08307146a390c27a85431c4254d411f8d551caa18cc45e93e3045657e44e58e4c860f01ac2c0830700a108ae1cb822a860f18cc41e92710a82244445e847507da4f8c2168385072e149472d405180d6014429792711762194c0508ca71f9509c6175892c84571b3c912408981be45fc9c9406b8456005c0358d55193e0cdc19f8359252624c4a1a80891c9a0784b978f92845701ac00b833f06b24a4c4989435011207842c08541045509962d693628457356c7028eef1cb501ae596801700d6394472a8da11aaa1b0493894d1069e340c13287c70a5e5cbc138406b9cf601ac00b822b1976099630e864124e224440288d2f07da1f1c4308803052256aa115c0170a5e16042a08e05014249c413887c680d7333c596806b1ce208ac6db8d6f1a2e398465c9217069e0a5424c862110d62f6c42085a3256639f2115c54112220f9c2658da680d72cb42c085411cc239746ad8d091c0a099403540a7a28a135483640178b32005c33481b0802f004c00b8598806f168c41840179976005c11585d706860cd41ad80a6802f00dc00b85eb0d0508ae21480370c02333c32a82ab060e53a40d8849103d61ae46d08d270aea08aa183c2ab199e0cd418384af2da6111c6d08d2704570ae41154601999e10a419a8037002e17ac0d881eb0d72368469382b92c5a0aac1158629095e598467d422b866a151c3f580cd099a08ac539816b1b4d17ae2e085d38dce1b2438145758c561602257c62324d512460d886b9066a58b422382b90bd615d46ad4447ac5a4c2c15c86471ad110a619a8ccf0ade029e05382b908230aec69340a7a73e58b43608cc8806f00dc1a180a71bce37546f586410dba1cbc43587331a4a5022053ccbb066a00dc1ad8410806f166401b81b1157e00dc0d886b9066a10a201bcd25006e3a1c6f58db70c8259ac65c4037814e00dc6f38db31042191cb358cb4806f166432084290d12111c0b58036888f369cb358ca488535b4c3004411999e10446f385d31a2510462238ccf0ade1cd439740a7814e104420684291d0e379c6d98d6b0d825b4a214c40d0cb210a46f58db7199e1904771834709221a5c1158e690f2d10a620680170dce1b2421486c11a6a349c2918859281110a698884288823349400b8411095e3a1c6f38db31cf21afcb6944af802e104405386e70d921c242d18cbb0c3a10a435f8de31b62148c57744298c82333c30e930b0f9a363c430882510ee1994148845d2c650c1e36086bf1acd029e34780a7081a10a417c82fb0ade1b9c2b286c9060e) (q (ReplayFast.packedGroup 6 0x331c53d89bf136a169c4dc44cb875e18820fbc1c9047e01ac1b485ed036a0dbc15882ab055e2ce4a7b9715075e22f431984a1106607dc1ca869b0cde0c1e89c961b129d072603583690999022e8da968d141501ae11f81bb036a06dc045806b0aa606ac33686cd09961284247871b047e022c2a98045036e06d40dd84cb00d606ac33683070942123c2e7942527c6063c0e4965707c2584c16581ff14321bd41fd8a850ade099c16a877a839308fc04583070bda154c02281b7036a06ec265806b035619b431886cd0e46128424785cf284a4f8c0c7963f0ae629140e481ff14320fec50a8a848e3f14ec29a8dca8cdb18c4387812323c21b34011801d0e4612d442084ef0d4a1dfcb1f82428aa7022c57384cb047e022c1838373037606dc0da871f0942154c336848f0e3717e41688866891f18c4340867b0ca657f424783d9070519b6b7c86310e1e06d4a3589730e36008c529969c8aa7022c18384cb03764e0c0358013036651f4241c28514321bd4241856f129e202c3bd41c98942004c318838310ce311c0e482ca89ef44547fc911308724222266d47d0365132e8f0808a89072bfc1fd430786c621ca045c1b7036a06ec11f84cb09060dcc04581ab060e154c26683411856045433686e1018e1a8435486b317d213da336c1fd25f25a34b0c848f0d0113361b986330f550c1e241808b06e6132c0da830726f20d0457b81231d3630ac0918107064e53bc4258425a2ae43d4897911f1f96433416a8267049a3102183c23f0bda204c21283410c6606ac02281b7060e25bc0698e9704820c9c35494b8884b2874a4b408b89060dcc0db866d2df21094266808a884b06d4241866d0aa6132c32f818f0849154e1b981230aa6041c3018d7c8f570d0461583070f55154e09189731d36154a212c4252b35022e1a093190e2230ac045865103f925ce09180230f572afc0fa466d8906132c33681b328fa1e5c57b46b78c064a32336c483099606ec14286b7130517b63288a3d2695120e265823f0cbe133c0c781af06b206b41b1835b090629b4336805b075e25cc881908f20d6430c7d985ed028e0404095824d0f5519b62658a648baf194ca37867e89074e0c336835b099606dc0da86330906299402485d7168a07f2532c1ad035e2a62336c35b035a06bc26581b70d0227fc54c44cb847e06ec0db81b50a5e204c31984cb0e220d641838c2b04560784a2d84f514ca2b4c241840b198e175c0fe8a57045219b430b824119422652569c633102619fc9ea860b0ca22b4c8ea91d3064d2996265835928b613d4615823f037606dc297822b060e1c44319881307ee31e463793e31592108c5c294f71b0251f43408ae90d42008432888670bbe0edc0ff8a6495df22746358cb9128e32ca265c49b037608fc2978813035e06b41b1835b144212d45778ac909961882577c63310262ba40c784cb0c13449c801906d21d21824883499587f626544c14a21894213c4375869f09de204c39b84c914ae120c1eb8680853f288414f903495cf1b345734ae98cfe1a0432896529513138c5444abf90e207f254cc18f152b41e487a912f223e18248084a9187820f1c8ad499da8062672420c4a110812a0e5418183030a4062541cf7903023e2253dca910302060c7bd4a7994f6488253ac5972e091eae3d582a4912f128444b84c324e613ba257c40d0a6a12ba539c69f265504be377812e933b13c434f86b3133927a619086a906460904914945b036627a4069442598ca10945a3820f1a7e5cdc03f8f8a94db449484581831f5529a62e792b292df4f24217896f064d133698c84cc94cf0b5c37794f2895f12bc58f4a5d87fa1cb24d8c6d30dbe26c252bd47d096a51ac96f84ee94a71baca4c4a4b894213ca522c4b1169213ba216c42d23aa34f251ec6eb2d1a576c2e282ca946b0c8419186a9007212c46834a1f8e6e1a7c26448b184ce22c239bc4b10e6d28769f182848d3728ec264869b2995202e175880a8997103429d84ca93ff2d1497c49f585aa20d24f8c7112bfd268659689a10a6a1a5a41ec147025d132e2658cd3107927be370823b050a1a2c01a411589520afc08a49e992621e6c4ef49e7a8b6253419183ad2a79277e01489932d95161652a858508a525ee2f984df12f60eda4cbc4ef0096265a4edc42b2b464f8cad7417d835206940be84f08d3f1a6434f84f093af10ec9c946fd9f661bf484749c789de012c37593dd132d26c636d8db8825f0b5c097417d8d6612a40be498f89c63d1a4c5c0ed092525f69558b389007128477592308b93271c0fe43af8b92200c1d7442d807210b418f896f0d521acc51247eb8dd627d23a2c7450fd525ee2b288f692d34f1c9d781fd0dd623da488c9112c860cdc63b4963ad460a54662485790ae1faa477c8ef0605124e224849291df0cc419b88ee8b3b15bc29a897b1b7e11a42ce427d98be14d42ce424381a6090c13e432d865a0cc4b51495180b6475c3cf4501879611bc92f85008d97171c36549118362349c0f58d3491f30cb419b8c628e8b24dc46086d3065a1d140f588f919c12416032806305f9235e1a08a5314c1215e196833710ad232e4b49021058640da458c26b1fd5215e63b893b08c631c2425c22103b5107e6bf841f0e8521166a78d6b0a663582421cd9d1c7e39049b58e3c84e3347c6708d191896) (ReplayFast.packedGroup 6 0x3241bf84a101160dcc0ba94f70a5e0c5c388801b034e01340d28329007206dc0da84cf031e1a7c2778a3b09e2103c264839b0da21bac2108397082a274439b86170bb207fc21a863d04e22a3c53780eb14ee0514017876d140e1d5c91a94eb00d509c62ec8743104249b40c68aff03ca483440d873326ea15fa0c6c271199903260dd801b011600e41bf80c9031a1f1c8ab8af7223e427c89793e3041e0a144f79011043647bc5358d3e831b032401c8af7047e0dfc1e88137037606dc01c808b0036516c06481ab031a4eb41b9802b170a289c9788c89123a1e3c71b418d8942131426393b9243e13b43678b85031a08da1e8c0c9011600e40db8c6f15ed0326045823f06fe30ac0dd801b06e600e4297822b07a23a6c37087c7047603240d5828505161a2c4f781e50c7a47bc20f84f900564eb43a18821123a163471e441f8d42128456891d287a3022c1bf8c2b047e06eca2d852f0456128427a871100360dcc01c81b7019204dc0d5818d170a2b2498c841307a20ad4644865d00564eb42c38845123a325c7208e3d083e24b20c6cc2b07de3574014818d120617244ca43d1970a1a84a2740c981160dfc11f81bb28b614bc250801b06e600e40db81b318de1bd41e8802b083e032448188d6883f1d0c42282eb1b5636cc2998d9c87a3128434f84ef09e213241bd86a914c10dfe045849a853b271c0e440518e86107c62f86d300a108a6250869f289d022e11f8c790115061e257914881170d8c0d48039011602ae82a909f03024522045c1bb00360d6c1b181ad06b206bc0d48039036e0a74297805b231e0ebc8838621255a27fc20f8a47229500e611f80390e1e1b3406981b50246041c8cb801d036e478405596a901f651f40dd801b031e0f441b981b3011603340c38229112e12e42828a89166d08a60c3870f0d9a034c8f08c7928fa12d452b84ef07ae08a4547824322da0dfc8a94243926e230438f81eb13f908a63a1871f18bd022eb54947d03661c3c36680d3024600740118c7904e6022c393824325e607842ec822884871c3ca3e8721108212d4352824309dd0f4611f80390e1e1b3406981b50246041c8cb91e1004631e4b54947d036e06ec00d81af06c60d6c8d7940d04e607842ec84b5045213bca6d8887074e1d1453e437fa25a299c8b8437d89ee446a069c5650dd61a1a01cc23f036a048c083801d0032008cb54947d036e06ec00d837d06fe1c441ac84f50dc20c9c301861514f206cc37580d3011609cc01c83d12a76455c88f907921ea10945168267109629ac67043d1ab6e10c424984b909dd00e6a3e84b5097a14bc277849300710dfe1be823f036a048c07d947d099e063c1a083af1f6a441c836912701c200fc1078147229204ac25a84bd0eda4514a54913a86fb06d4091835f803a53da14ec18f095e1822149c4df09c623dc151897a84e707ec0fe807706bd061e8f0848c81d729bc41c8a8e80d716ac80940518a6a0a7200dc051034a08fc00d806b055e0ac40da836f0e4a1a7c4f996da80d7006c318823f085a06ec0da86cd0e4606dc02892ab06e60cfc0d396a9031e12848f0837d096209cc9e3848f20fa07fc0f0821b050a2a1425584610ade2a7c3bd401b87a2006c02583d500d606d44b5406b80a210b41e8801b047e138c26f83730376012c1ea82cb00d656240ff81a70cbe063c297911f20223f2c50b915680d7012c1ea82cb034e18cc45e8871076e0dfc03580210ace27c4388831518a653dc593401b830e08fc02883d128ce06d42828503055e03aca5c836f0dd654fc267818f052608fc1e881b50a0a25ac00d955b055e03ac63c8503117a08ac2ef80512a7e0f44a33842d031e10144d08990880b41247dd81852271061e02883d128ce06ec0d381872b1208fc267818f052714bc202418787a208fc21681bb036a2c340c3882d00a2069ca5c86eb0c662cd445e83f7138a06dca3384cf031e1334024805b03f617e45748a6903fe565c14f840509622bbc4c189fd1faa0a4c1a78a9b0bad061e2168051034e08fc1b983d1037606d458694b90dd618cc59a88bd07ee0ca40db946702ca197c267818f0aa605d4a7b857303ca012402d81fb0bf22ba453481ff2cd2117431e89c509f20a7c20285510962026c404877d1306061c0c48a9b01c2175c1358fdb107a3ff204dc4f90962154440487330efa4dd40c38189153603842eb85ed01360934b9b8fe88bdb22742c68cbe8baf456486387d3229d15ce3198b35117a13322a9c42d00a2069c11f81bb29721bac3198b35117a1a8c25096db12d213364c1842f95fe442c86d826d1ff10f46028823f2d5206d40db81a706fb13bc025869f09424cac26484f106f60f44375896b039228842eb842f06f909ce0da850504e5132e54090ee885f173c67b442d835201420fbc5071a3907262508a1f14e501ae4098c8280a308fc03582af05560ac4028804527c606bc1b781b503560b2c4f4808b10e6132a045c1230a0a007427783a701a5014603582b1055608fc0da808b00d60dbc439806b00a256941b481b503760dbc0e48b4f0a5e19a20e4c1bb075e2382028d1e1047e01ac1b485ed036a0dbc15781c903ee132c028879b0c6608fc2178047198e10b2217cc2b2ab6463c11f8c790c6610bc3108a83099a29fc16b8a18885f0c8435983230c2a28d421744cd8cee)))) (q (q (ReplayFast.packedGroup 6 0x1c1c381854d0aca159c30094fb027638941b6868f1e69123635780b9070a1c32241ca8713f5118639c845997f615045fe44318c0a17f433f96210151109e0788427015d102e603840b178d10b6b8e96d71139109630285fd084a19ea032c06700ca29c2212d7110cfd107e7dd90c7049a442a20dd4fb0b8a256a209d37d136d103e53f82d70115102e0f58bd8880b18bc319874f16f61a021eecd7712d90f4619b8bc0875b12fc965437f884215da1aec33b067a2dfa196c41b081627c2159c3d305650c560b58be4860f43bc540907084e34784138430580f20c0e03d82fc85db17945de42b3883a3b1214ec68108b219fa149d4430271076e00f81da851f19fc34086510bbd09f699783dd098909c636692f325f9090e1218be484df01e412a424382d6308200dc1e1003508fe51d8412845303bcb3841e38d8a47a40f141c997ee2f5c0f58bc4830f0074969869a80a31ba4277869f09e2012c39d8786800708fc0288003036e0be40b9c8dd0d0a1e9c1eb806c80a305cc001805106ce0db401c81870f364b4c334418780060ebc028836d2291014602881738006057c17e821f0432089c01c807b120a0db48d7837106ce06ec11f84cf031e478436694370e4a180c5cc953b02e61e6c8cb832325a61aa44e981a5034e0054a5c83ad06f6227452f8aff1892312c679874c82e706ec001815f05fa01eca9d821906ce0dc45cc821f044e00e41b68015060644e41f8893a80a3000c0af82fd00f624141b381bb06da08fc028879b126214bc0c381731902240c0bac94d02ea00a20b9c23f0376000c0af82fd00a214bc01c836d126208ac1b3879b120a07240d281a702ea16143f5873702e507264a6838f1399061e0dd852f0072000c1b689310456089c1b88681102610540b9417b916220a20b9c003043e089c1b881bb06da00544d0913b113a43142b6914a80a3000c0af82fd043e0864113803900f60dc41b3836d047e0ebc00a91390606584cb49828514ae069c310403981de000c1b6803900a21ca431c80ae818f1284a5c89f309e10146001836706da03bc4be8003007206ec1b68186807300e48f09382807306ec11f80390a0a14bc20e800306ce0db4077897d0376000c1b893ab0d020db402884af02e50146001815f05fa2414077836700a205ec06380a8807308fc001836d06ce07240778039034a2ce20e4c23f0376000c0af82fd044e0dc4297841d0d0208641b3836d048608a40d5828500a207241f8405183760142121c00302be38a417e41c9895e15bc8a2818d8a9e45020bed4ad13ba1e9a0b9d141220e198c8a540d3844e31ec2f1409b805e00cc828408b85b6438a01cd319007206a4137817c807313bc025899c80375924b618694800706ec001836f06d206dc0da823f18f2006c267818f0072026c0d281a72a7e1014069808b02e605d449887eb2ab606340e489a10a0a21448d79437281a282c25885fb0c060a3c159898303fe2a1413689f91ee506360c6806500920d74159418d805203ac282898d12060eb4316845281d7128434f934109dd022e1b78369075e022c47786e5286d034e893900320da3ed482180db00fe0b5c41c876f0eda1f0c3ab8835298e032686294c521d1026e01c800306de0da40db823f013606ac0648b390646279c3108603286e2682064c0030072026c0d5836928b60dbc0da801b047e03243108a19075e23bc8f086cd286e263443386f921ca51bc42b40c9800600e404d81ab06de569495791e1003e0ebcaad91272006424495690c5208602ac07f820b0296047c56484230ec64504491913a81370da4a2d836f036e08fc0d993e30c4228644f4808b847e06d41b783af11de478436691af281a263443384b1013500e6001836f06d206dc0da823f18f2006ca3e96a902462d3c0d9802312aa4f8c045870f23c21b348d7940d01a6176425a80390192033412191411f8a060c84d40c9860e23bc48891550a9e454a045d47d000608fc267818f075e449c83690e90dae452425a84ef0c46586a035c3970d9e132201cc4ef092606ca001c01b00d647840dd823f01160dcc001802b00261d0c0db8a5b0a0a1b3419f870f007203240d38c5f0526114c38f40c980261d0c176833f04fa2862001c1bb00d647840db801b007208fc25083831202022c1b992ed0e4228ec17686cd067e004c38781b5000604dc0d281ab21ca120c12191b909d2114a001d1e109420e0c48086cd031e13bc04d84f113a21bac90481c92c6603240d384ab0b3a000a064ca190b3a4392045c06b06c60d6c1ac81a9002600e40dd801b23c24e0c045409b894213bc11b838281170fec310893b12220cb44b18337060901ae11f8c79011600e40c780c9034a069c035915720aa447c8979079152a083c03482c7298a4332035c0c9034e06940458373007206ec00d823f06fe05d418b852f29ee01ac3e3804f05161a2c14e8737190e4d52035c1bb01920dfc29783f7047e12840458373062a1c4400d81a7009a06940b283290072063c03584f90056141425984b10e8603ac2f78a1b1042117420d95910bb20634519864b04e207944a8858d053e026c73c427195fe3c544c78a8c81d7006c11f808b06e606ec035802b0e8603241bf84b302ea53dc29783150e22069c01c84cd190e4ebc4a88a29131e463c3758983123a210a035c23f0376) (ReplayFast.packedGroup 6 0x149c23995a3072a0e3c29384731102156c28184f4890706ec24140f18a4e0fb437b852707da18cc3299179253e512c07881bd2a31120e77e95ae882f120c5834409882e102426f45ab8d72511a144c6b70511167632984568b1b086495f44a98a822eda24dc49b08ce304a24dc5490a82307a249c493183d119e2a2849a86931d64584834915b9113e89888ad226a3512212c62f089e16ec94f85cd137507ce25481f3030d0d4e212835308cd161609285a30f7915fe36c936c86d7168c60091910b650b360b482cc862b05a418a4127824e2f8a1b2c3511b3d0cb61b2836b063d05ce3428c79044e05ca000c0010659109e000842683c700040f143ad80020eb22bbc001259515ce00086708adf0004509415d80020572048c001012109fe000827e831700040c5456d800224a2047c001011d09de00082768ad30004b5645678002489a2b2c0010c21158e000953084f7000413d4553800255322a8c0012a69143e00094d48223000408844e9800213a2087c001021d13d600091ce896f000425b44e38002211a084c0010211137e0008616899b000435a44bf8a8a12aa259c0010e2227920bec8dd0d0a4d3c0be44af978e0adc5da44ab8a86302224dc5491c8d124e2a08c12880f180c305867887a3101c610435d86ba0f445cb435d80060d72246c35128a1122e1bc836089073354a8e8ac482eb51b40ba400f8696003a235cdef06623302233c35119b110965e5834f1749080e35c93f110be204443088250c3a46cc1f585ff2b625724020820308d6109222fc33d066a31f2218c977162110b635086a910822722212c14f107d101e2a08c1482b700040ad92ca87cf153430043798a8a15245a643619562150455743458a8a326a186cc230a82305a127c63f2c99007e05795a500e6007a05ec6d32dcd007e9bc80ad015e0a1400f80bc847f1b4c37942398d420f9a0b9c17318f107c623989da83c3140c401418794aa119a033c2b700cd00e603c80388037143c00d40b98cb208e204bc65903e100f601e897480db0d645a74067869e24d2032ca5906f101263548a22807301ec4ae401b8d3e1cea00ccc43036100067b280010d4a1abc00c80670036155451293b480370064b9d800100ca012c02480470aca38943a3401980321a940368841122a006403686a51082000c4874019803617f434e918306de006200dc03900360064af6836f095500e61a28018803700642b18569291a0c341b7801b0c0a17f433c80b88037006401c80010c0a183c3559713047d006600c8f410032006c0f086050bfa19ec05c403980da14ba00dc0190bfa0d842b180010aca176403686050cfe1094a85933513aa0dca00cc06d000218142b185fd0ad2006401c867b085a006a01cc06d003200042b185650ad217646778425049d006600086050bfa0db40779731030e19f400c809700725d1a1b0c06d000218142b185fd0aca0c340c3867d1db21d0c4108f69291614d42d38e64868b0004b898a3a861b01b4564424fad865b5cb5140b99ed2000405c83850ac61594b8e849b1ae907862b1856903c101b62ab855500d9061e00086050ac617f42b2867f0bb101b62fe869d00da061c8c140978002158c2b285d9292501b6127806d147622fc403860d0c1e025c151c1ab269d01b651d96a9049e061c35786a509e2000430786b10aca159c192806d06e23cd41d787b90e565214a7d8e24849f149c9c1418786da0dbc00c406d800218142b185fd0aca19fc00c85d90859006600086050ac617f42b2867f0bb23b6a000c18700321564000806d040f229c29a88a08033006405c838514c600040228187054601b41b088a71132225422f8f548033093c0c38001096a01b42b18019040d093e000804900da1814307836f20be0d8c78a8882840f209c3ea41878d3a1a9438380198002018c00c806d06da1fec4458123093500060c383450ab205848cf830d01ee081c352860d0d3a093c1b98001035e551463c8406868b5b8c186c18701ee0c341ef80d0861b057c0c380f710aa43720c3cf65030e1a9434e830d068a23343824345840e061c2aa830d02c201b435286050bfa159434e8705091a19fc2d196212b5212d40e08aeb1d962bcc580887515b50c361b88492830f1a7435287071eca0dc4186869d040e17f48c181870eb614ba0c3c6a50c0a1a7438185fd01720e14357818708610c3630686a50d3a1c0c4fd8a870c0a114424185d5040e01b430786b10ac615940dd83672e460c7c143943f19c638941a28b5516a22d4c590830d1595081e03697390a0e081c2ac8914840f1a9434e82072e721c04466848d1eca12d424544ab8172158c79a8f691d5e22a4781449b9e6a3b841648f02891b1a9430285630bfa159434e867f091a1c12249c7012e163b643fd806d01720e142b1971d16e5122e03686ed0d4a1abc358869d140a3b8479896c30c7510b63fd80b9070a158c216436180da14345e1968080db01b4245816106c2123e001919e86c3000c245806d0a0e2f0c1b0448d84423c4a245c6a50d3a1c1c245807500c203dc4fd90dc891701b4352869d0e0e000cb38406d8a2a123c24686a50ac617f42b2869d0e061c1c545899f044e056c96d929f0916270ca9489a700da389493d448f8ab6120c294848e89071a7435287070e061abcb9d848309d9123e246869d0d4a)) (q (ReplayFast.packedGroup 6 0x299ca51911d096a40d2100c0770066467a0e1c0770066467c01e90650386040407e90892d5240d20e1c18f007a419403b807b01ee17e486d82d9044242bc0e1802d028e07fc01f81290ede1da43c887c3040220d41798261206a0b0cb548123220e422400e83630102442c006826d06ee3fe42f89114807b00cc023815328fa40d401e911b01ee247c8cf9089031e06ac0d680ff009a3fe48858083089a01f40ff846509ee447cb988fa701b612c4889856f2202052c526811d079211bc3ae456f82a651f401e911b01ee00cc48f919f035a06ac0268ff9008e40d484480ff089a01f40ff84f7223e12c488997311f4e0db4447821f220e44848579553115113de81a908901fe1134885911f223a11948448083206a03fc0c797311f4e036c0a6811d293e1d741e7846f8ea24484a6385f921b511961fd8455ae62447a226d03507760f7c1ec83d3223a444c88a814d06ee1104269839f0fbe0dfe3af8003023908361109120832f0b14883403da8fa40d4106836d2202052c1b1910b062242240178153008e00cc01e81c1031e06ac0268ff915da10ec9c987550f7e258489081970436088486d89f5215d065e03e923712b60f8c27b911509a6447201ed47d206a08341b6910102960d8c885831121121174017803300ea03a407781b70bbe3fe433a8fa707f6065c9d28ab3155a0fdc1fe846908ca444c55c803d0e3a194c48d857b08a9083610681ad02a60c44844803306fe0664a3f8ff886ff51f410681ad206a0d9c880910706224224162818115490836a3e903506224224883818101fe442c180820d031e06ac7fc8aed010610ec2fb9392841b441c188908902a604e4086832122160c04a3e903503022d2a0dcc5491aa5042eb9e80b6806700cc88f40af842623d2019c0330aaa4472019c03320ca155c08584cf09a64454a3b803320ca388c844911b0796153481a814d03723e9c07793e31ff210ec05741b9805e00cc8328e232112446c0a98b0302fe08340c781b9035601347fc843b272653b43aa91130e7e07fc4e8420d80664e04832410b806641940a9810b034a2762085c10b006641942ab837f1f4e11349a7820d03563fe2226d08922360f2c2a69035071703fc940437fa112155c88d83cb0a9a4f8c7fc8aed0876020c0cc80b70eaa1fe41bf9035029a13f21bfc03328fa4192085c03320ca155c88d83cb0a9a0dfc07793e31ff210ec0859089015f066404483f7015d042e0858087034a05da1bfc03320ca054c1bf81ab269e27641fd437f806641947d38ff9041a0fec188c10b034a4c92106c03320ca155c88d843b079615349a788bf031e12f4844911307fa02220eac4b5223d00ce2a685cd223600cc8448101223e155488e819509aa0f2c5984033a23e07547fc80332226173488d854d0aaa12f488e9035033e13541e58d2883ab447c2e6911b03aa44541df81a72d5240d407e93e31f4e04942a6855502f2447427784dd09162cc40c281a1220e0c4488541d5834e23ecb549035028a17349f18fa7160652c42cc80332226446c01f854d06f611340ea823724ee447c2aa8179223a15b426a883f080a0dfc2bd9121041a42ba0eac527223d00ce2eb9035028a173488d85c90a9a179401993e31f4e2c0c88f85550ade4472019c5cd2236175c81a81450bca17241e28033007e1534576846f0fe61fc43f781ff0ec21f644db838b03aa4f0c85745e5886a52c42efc43b1ff1175e2e6911b0b920f142a681051ff22bb40cf843b0fd917261fb83fd0b9117362ab911e8b9356247d34105820a069c91d45bb832a16ceb5490888b3b0f248904599805a4f8c7d341db83b602a22c0caed13ad15be26a872c8a03089c4ad447b88f61a0a223c6450b52111cb2844bb837e06f403e44ad8a1a05b424444998b3a2052241c65b0cb247520cec19d05b6238ca6340c78272031a20bc3af082d116e087926e821304243b54413882620e2008c3390021095e31592c72aca095a0b6c0471fad044697095de80d71ba4364800300d62564088932480d71bb441684a128761e9ca3e94ad0de21ba426786c90006116c0b687110ad2043c0aa84bb0e120904578806b0aa21d0222dc6c9098e10d457886c9098e132437683f7289e105422d8ef71d923a64779814d01c6140222dc6c9118a15a2208c45b1356114215ac2b5099a1c4425684111a6911ae35c86d32c1d118e0329379083d117e66e963f21aa159a215c42b17d615146fd442b87ce37ec29a8dfc872b1ba436484a109990b362cc846908c637c215cc45f08d502f657f910a801f02f429491e124ee2b8428a85030a9a32dc300800f27060ae41668bed1b7e32147038e0d1a820d2c49542cd89f2140c28a852924ee478405e8cb70a9a1804570800f27060ae4b798b8b18ea32b444e834b27110ae60bc82b9059a5bcc45142cd8a8a2f5a15cc16b213d003e0bc800f059a427a007cc1f1bba382c6558d61001e399205ec5290d9a1c8c30c91e124ee2b8428a850309f232dc05e82b9165210ac2a08acb15f20e545a8442b959a2bec5ae839583ae160215cc74316ae2b5c59d8b7516c62cac58286410aba12641f4823105721b0ca14438f8a4e11cc65781bb08e6149c1c7842b0ab60e5425c88fb15ee2a8a1cad2230a4e11cc1f6888108ae51bc8e586070c1615bcad1438f8376120c2fd86070c16) (q (ReplayFast.packedGroup 6 0x436c130805a81630114019836d007a0d8c633921d00ae44748328f27011e112427784d517910296022836d007a0d8c633910120ca03f48858c590ede1f0c41a90af0eda1d5c3b4875f0fa2015c88e8a67224200bc0a4803f0796038c91a83dd038e02947fc93a9211223ec130835505fe05e2052c07f298623fc88a826114e901de3ab80450066487499a803d20ca015c88e8149007e467c0e094b7223603640748fa707963fe491a807f298623fc1ee911504c2071c53a4057807a4194022803302c2447c02b9101233e070488d80e901de3fe47d384b5206a03f403b8185220e0d8c8858c590eda1d5c21d94ea80ef015c01e906500ee0d8c63394a280ef00f48328161008a00cc0e080ef00ae44048838a97058a283c037d4c521b5015e0198045223e12d481a8161007a41940e0921d045246f41b3836d01b203a47d391071ff2061403f8a97130e067400990db12a22922029d3e12725011601e906500a6063c02b911d02c201bc7fc804501d21f244f9807d223644541ed84dd222653843f2877110720752037c06f2112015c88e8161007a4194029803300ee133c26e911500960f544f9950101b2005c2988537223e1ed425a83fa80ef02c40378057223a063c03b83df07b60f541be407780a60b2c037803d016206cc83290890202063c0259115088201dc3b6838906ce440203bc7570fc253aca84890b1f4e446c2fa911280df015c88e81d5034e3fe4037911b15da015c88e803d20ca014c493911500960f54165406f8352442c0d38ff900ae44740b0803d20ca014c07b83df140201f486d828504da24f202bc03d20ca13540c78057211204042c187690eea01dc88d806f06ce442c0d9836d220e447c180880d293a3e9a037d101031e00f48328057211201dc88d80f709aa06d408085830eda1f8427c805300de441c1b9911f035e3fe405283d907a6444c88a84411215029603e973102da226c0c18fa680ef13542a7813280df00f483284d500ae06d40c790890202160c3b887ff0292014c01981b706c601dc88587270a9e299c88d83e12241015e02b910102be5aa4037407789f2005c27e816d077601f2037c1a92216069c7fc803d20ca135427c8053206a03f4037911b01ee113403e8a0102da436c142826d1291015e0d4910b007a41940c782d705e5014e0c781ff00ae0b9403b911d029e0294029910b007a419426a829f025e0832029c05303524222052c0530b6501de0ea80770066014c84481a9007a419402b81ff00f6063c07e80a50dda000c4c34053807a00cc0948053040205941e4836306b2441c8f0840c825300f4832810100ae051c01f8053040205940ff818f0386133c09587690eda1d7c1bb911d079206bc1b1910710fe40d409484b92236444c576950c87934f8c0d941c380a608040e1911d06ef153c88f841d2235070e01e9065020200cc02b81ff00f6063c9da86ed014a0d8c883891503020752052d065028e0b948858c6729e23162029c1c31f4e020410083f700a6015c0c78033007a06bc832910b020231643b487490006029458184491889070e7d38081005a08041fb805703fe063c0268ff901b600f483281470202070c74a873f0eda1d2c62c80a52216060c0ec41c3807a41940a380db00ee01cc03d81c322360f3489085f921b60b6421d85b48387070c8898415223d070e0e1859c84030ddc7fc804d02ca08049c18fa68403015c10081292235080606d8099005a015c01e9065028e07fc0c782010e621d4421d8a0884030f14100437780a6015c0ff818f00664de43bf8fa7223600b4581803d035e4194885803f028e040462c876d2a1a48d4100d11307960f22029c18f222a014c100908900ae00f4832810107121db43ab83771f4e447c9bc97311ff2542488d4377a23e0804844802d00ae445401e906502020e243b6814706ee04a45814377808607fc1bb9234871300f48328147031e2cf2100d11f00a6445403993a71f4e08041bbc3c1077a4474258911280a7014c88f41d986c6441a029d1150086015c0ff818f00a63e9c016803d20ca051c0ec911b16060efc91a873104021db43a890892a1204047fc8c59035e442a0ecc057007a41940a380531f4e0fdc88a818f082a444c1de83770402422408081d901b63fe40d7910b18b21da43eb83888403015c01e9065028e0b940ff818f034e06a47fc8c6701b61f1422093bc80a70fdc20e84232236444c88a837700ae063c01e9065028e30c40ec8aed034e014c84441d983fe235202bc057220107560ea903480af00f4832821f215e01cc03d807712be436c1b691bd220e0b6c0018af3059240d48e1908900da015a094c12908aa3e9a094c0770066467c100803d20ca051c0ff807700f603dc0c781d9224208842fc90af21b60b642329089020204a43b787c3106a40d425e911e88cb063c172803d03525aa414f41d9831e0b9401e906503b242240d48c6705e75aa481a8003294507660c78099007a41940ec910b06c6441c0c182f3079e0f26945911c85e7119488f41d9820205945338c59223a1da425c875f206a0fec0ec4201a226070c89082010006063c1e4803d20ca0b9488f8465211206a463382f3294603eca35903488cb063c01e9065028e07fc080808105e606bc7fc8e950f8a1db43bc8751025605c429f94ea85e70b94832910b18ce) (ReplayFast.packedGroup 6 0x217c907803715761ae440e8aa6806f122c01b850d018500de24586e906ee2af41be8ab906c22a8443092471e0a217c1c48aa90e222a943608893156a1b1c5539349092e13b427887b3073615a40aa80372bbd0e261bb8abd06fa2ae43208aa111122a9a1bec38915460ddc55e836110b2176c1be438987122adc61794bb059e122a1c4cc2f06ee2af41b088590bb62184923920f06860e2423e94ba87130aacb1f868110ba2e621bed217154d0dde061801315760ddc55c8aa515422b1c9498ab52ad62a9a1bbc63115621c3c2a18aad0ca611f482584d12c7e08942b1845708f60cd21b0c0c306c22ae45588377155603c4a5d4377a56a150c35f86b9155a2ad42f48aba86c30ddc0df817306c10dde38c8aba86ab1ba43648c7902b61bc2023c0470f090cd602384ba8663011c2124175808e05d218cc047111d0c2602386ca85e7011c4ef42cb808e0b2a169c047063108d602382348583011c2e7429f808e27b2140c0470911062e023818a84c7011c4a1425d808e233212bc04713ed095602389c2849f011ca5b422d808e26ca114c047135d083602389a8840f011c91b4201808e26920f6c047134507a6023899283b3011c4c641d5808e26220e2c0470a39070e0238970833b011c41740d1808e25aa03ec04712cd01de02383ee8053011c0144063808e01f2030c04701a1012e35c861d0e2a217c4088861104a491c2af863f0b520fac8d986d52b62572402580770cca053c1f2955710561e2c13181c503d1012e31f85a9049e5104332404783b207544648a55033a018c03081c703b2012c023854d0ab2155c27786010385076e29c803a83b3012c02381d909de15242a28a3083b3063c03180610382156445541c3838623420eac1bb033a018c03081c7800607020e1c04b008e135a0cec19d10f61514450419d8376081a0cbd3b92656131427686cf046d05b6369942d0dfd055eb608c3a8267307c61085ad1835043e167936707c6482c10d86eb0cae576c25085ef02ae01f408784532b020314479410f894217bc0ab93670a0e1bac32b95db07c6482c10d807d090211dc3e4936527ce0b0436783f307ea13340878029057a38e2094c84f0821046631b9590822331341998d2c81b3358c5828003177d031e277869f09424cf497f40b3878616240f683a0816303a407a84810ca601cc03a829d076621e204ec65b0f3901fe03a807900f6031a03bc20f0426199a02bc0e9127100660098019159e0cfc44891af16262dac5b3805715f901ae22d84e7267500ee5598077185a01ac5ef833500762e34320966b179901ae03b8c2d15662e3419e803b00fe06c40358ba71776246404e88610d122fba04ec03b052a08b4559833d0d822464ab3825710c230940e888250d8e18dc999825880d700ec03b8c2d15662e3419e8bbb0d822464430885f1e0a1e64035960b07ee1ec411d871100762acc46d865b07da137c31b8c251126075c9b191810b62309c04e85a30b5e4d9c5e68c0d0dbe0adc23a82d302322602035c07f03622e345f7803b156601dc6168bbb123221843f491f517fe30642a0806b181901fe01d8077185a2acc5c6833d0c3a1ae423587170686218478287e900fe2e9c5dd8265184a02945f780a123ea2ffc32d8ca706110296ac9822a80ef00ec00981b100ee2f345c68bbb252655ac6124077802601dc0d8406b80d6237203bcc5117bd00ee6148ab3171a00ec0d880b1185a0cf435c92c710be1ec403b8c25179a19ac5dd407f971a2acc19e86b9014a4b1a03bcb8d156602c4616833d03621ae496388590bb601dc03f8ba680ef2e3455980b1185a0cf40d886b9258e2184923807717be18bc2b3865504760d5c66e82ab21aa0a1cb628e8303ca168c41d8c26816301dc4488bde8077004c6148b8d185a18ac559833d01663094058803a81672acc5c68c2d067a01dc5ef92b710c23c1406c80b318190366388850711ba0e54086811120b62eea059c541183102c6559857d016650441c281d104ba2fba052c8590bb601fe90b8bcc80ef2e3403b8c2d15660cc45e695610f9e21949c24077802631440d8406f8966243a02bc0132ad606c2022c017156500f634c8cf0806700f48328033008a06548444045806600f4832819f03423fe488593e30b763e9c81a8045030a0762022c03d20ca00cc0cf8ff90b7640d407e81a122160d9c88088fb0502436c16c83dd06c6065c9e84033807a419402b911d02920114019806f206a05644a58939233e3e9c074911b1ff20f2c03b910706da0d8c880910b18ce5aa40919089004a03ec6bc893f14ce10d4490876d224254e41ee8e9480ef00cc022806f206a24e40748ff902b2467c88d80d912963e9c01e906500ae44740a4832900ee060c88f9089097a444c2e4854f09aa10ec396407780660114037903512962a5c019804502b24cd412a406f8066011401e906500ee441c0528fa7030a2a5c55282c5220259c48de80d901d23fe403f819d00dd029602280330452440403b9107058a03bc55292ab0302422203bc03d20ca03f4017804500664cd402b911d06da0d8c880910b18ce299c62c88c322421dbc3b687c3106a42bc03b807103b60db41b1803d18ce419407e9101221631643b787c3106a42bc7d380a5223604a40588ff8825300f483280fd2202442c62c876d0eae01fc06d819d11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x18d400a4265863206748a5803304222c72103c143028e018c893821f040d095e8938205042643a42bc914a8463544c5bd4207843243a403d819d006601cc99a836700c2000c89c826715460a140d393e32452005464940e787820f1c89f837b227502a62ab914880e30e5c03887972bf101c695980710d9e0e5c05486ad09920f8c303863720fa0fb42f08519040e018cafb80e708ad02a6054807900e218dc367839720fa488c959918f0d8a15442f094ad055902a61cb863725661b3c83e80a9040f0f8423b8062815318dc367839720fa4accafb93e31a6e093a038c6370d9e0e5c83e92b300e20f8423b8edc80e30e5c8c786372bee01c495980ef27c63a04229407180e21e9405441c3843a070a0f3c7f909f907361bd94fd2796535c2cb81cd0886137a0a8c225040d04d62aa97468213085c0e140538882014a061d015033e3f4202cd069033e3ffa022d335243a054ca83932480332c4c0228b6b0c820064592805911122b3a00cc5dd01862b3c00c805915fa04d408494ad070a14945b383970a5d042609a80c30dd21c443648108826b030c37487110d9202fc378812325a63dfa061cacf162606c402c86b9008a2dac57e82eb231a217c40882ef2b92168c5b4823126ce1772022c9eb008a2c4c25080c315461d6409a8b6903ce054437486c911ba1a1415a858482a301640d886b90bd6187c43585a30b4e1ccc95a8256826b011458980c30eb2128436f86eb15fa04d44368e69102209940d8936d02a204c2132c5c10d0904d60228b130eb22a8c5ad85eb0a8606c47f38b408187030c01d8cdd019a3112061c045188606c4374803b13c21b24250882d11ba1e9c342817311be04d42ea80c309b211b212bc429166508c662281bb120d06e65958ad701b22dd41188d6d0f96590408dc1bb006d028e31b808680b300645b74005807e082c1638661023601643b180050145065e0cb8b59164206e45a886bf1596236458741b983722d5459082570b96339a12bc62f0d22316c55141b98c822c840cb8b591596222458741978e56004c5ab41638942031ca3e819681a7043ca1d40bf894a0afc266408787da15b2035c06b03722ee2035c5450951011e65b8047121e011c65b80bf002e14e40018b4c808f2244949801301a60cfca1a8cb700d6021c0b18047017f14d465b80be808f011c6d38ca51cba55ac6ad4047808e072e0018b60808f0d643cd817513622d7c2d680471c12505c41b87db04ad011e35d853b008e072c2538385111a153c47541cb859a36642238cfc808f011c0018b3e82c7021c03580d325260cfc4488cb7113a02fc29a8e651b52398c248853b1a16011c71640bf80060062043c013252632dc0d880870a6a399a043c06b002622443a18cb70362034c19f85351b5a39b42d2853b10ea38c40238d0e80d7004c65b806b187206c2035ccb7252601ac1be808680d702fc03584a1067e50d44488cb705d20df40b193132452196c35482bf103e21f4278416386a6099205fc891196e024a035c891196e01ac049c37d0f463972035c89101a60cfc03586a92626205c27c801313624a4c65b837d06a61cbc43791db12824e24043d6cd1cb501ae38786cd0942133415f893309421b34043870f099a0afc15e806b01a632dc04982f305d1024e19f943509421b3438784cd06360afc15e8505196e00841db807d0126329c6ae80bf2e8d024e36695dc810f0cfc38786cd0942133415f85090a0a034c043922903b248040bb83b70cb6024a043c0870d9a0cfc90088b70645021e069870f0d9a128426682bd2526072c19f9435046e0afc44880130bb232dc01482410646021ca339335185e0df41a98289066e221c0b1844e866f17646c18337074235821bec5350a8a00ea069c33f0d9a0df406983b1044a085c1cc43b181a61c3c366837d09421bac26682bf057a0cfc949889100260f941ac8175076213b4282850926ca07640fa859e87cb4a4c1be80d30e1e1b3425086eb099a0afc19f94351122004c1f283eb085a130a1f5c6eb046e0f74279847f02710f9638786cd06fa128437584cd057a4a4c069833f1122004c282850926ca07640fa8399abba4d2a069c70f0d9a0df425086eb099a0afc15e833f2526224465b8013286e17ec069837306b20d5c9929335243a51a4b0c81f50bc60ec427040d38dd6128418280d325a64d2c2cd82190762058c1cc43dd846e5684984437d996e0ab61be890e85134a4c19f9435112232dc0098cad194a227464287fd1955099637f886f1e0a1b4c19f855d0c364fdca058649196e50d45c7846907f234248be8ca484af32a46af82651cc5050612b8481018a0ab48e88288827f04ec99d8141027e251426384c5004a01e499643c999d24fb4675854503762e721d0ca5101b10e262a68e7086fb000c48a43778d6e0c64a774361a98a107a158c6bd0da62db2087c3b3021d0556193832106de1ada061c2b104ad00de01b84f906ee2af41b0885f10222a9c5528131157614546174037806e2adc1bb8abd15420d844308f05018605542d185bd156a4d8c5524155806e2adc06186e715420ddc55e836110be1ec45538aa5056e055417280110b422ad20aac037156e030c37386c90e11030e2458377157a0d8455d8037156e217c4088aa7154a0bbc2d19367297500de1be8ab906ee2af41b088590bb6) (ReplayFast.packedGroup 6 0x41b4a58924321222a4c0ca89848177014c8a2800b014e41b402e904301fa05140c7858306fe1da2059c3d9016502de005906d00ba410c07e8145016e0472059c1ff0166057c031408980a6002c053808900a64514005906d00ba410c07e80b701762cc4056c00b015a41b205dc089016e014c8a2800b20da01748218145005e00fc260912700a64514005906d00ba410c0a284fd0fea1fdc3b3875f135a0b9caa540b780a64514005906d00ba410c07e814507960f1c1e783c101ce450489d914b227e0c6489380b7025a1da43af80bb255a26da05dd4c90832105433440b7801641b479b82d9039a43a2056c367015902260448053228a002c836805d208603f40a28f37250204741e583c7079e0f043ae91412276452c89f8767135a073487482d90632449a044c0530016029a029c0530103002c836805d208603f40a280b721220204044811d15c62a4a044c00b20da02dc8488195010200ec02e90430eba1d9c29c88388103002c83680b721220654040914100ba410c07e814502c2000c08e898529461d743b184cf09ba1d443b3913f07aa147c044912718b20b6489c90e9035e04242c09002816f02dc001805d2086002c8368081228202dc0d3900301be249c89f83d5035244e40b0818f01fa051408e94a3130e1d8c16b8089224d02de08180812282002c8019601087645240b09745026a3ed499a80f529d61d4c2588749227652fc1e283fd27860052044c00b20da01748218145005e00fc0ce87010066452c07283cd198502060408089001641b402e90430032058407b81c1031e14e44c24089a122017482180b7015502060448080816b063c005906d1e6e52c447d844b04fe02b60d09138810303dc04084cf00ba410c005906d2e8e063c4c24081810202260b0848e81030f7c02e9043001641b48a493b501ee04d4030818f0352528c89382d72271017602696a921210136005906d032a002c8368101009a4504040808900ba1564156405d801641b402e914481131dbc3e18089228a01348a080f702b20f7c03181ff001641b42ac82070102537436486ed1e6e5d1c030912705ea0b6416b90e9227205741ad86e704e50226005804d228202040ac84f9229202b4053806d0006065a026c30b009901760538582809b45142a791450796002c836804d2292020425a9145016a017425a800b014e056405a81c101d2400c25e913b12963ed4005906d096a45140a48088816b002c83684b5228a052425e913b020a149c05390032b1202247da4081ad520202056c557233d022606d854f08762972040c08122760c2c8a283c7001641b484889cf099e0c2c8a2800b20da424408081950b061db4277808122760f1c0a48159007e15342a791492282467c1e982cb2e6207fc7da88011d2a441c80180d11315020625e9148809b273c848400ba8fa002c8a2808122820f2c2a79043019202b4801843b009a063c0d29091152602241fb9382809b02048a080ad2006002c8a2854f009a00ec0cc80cc809b02048a080ad200610ec005804d0ab502b6064904327c603e2026c00b228a410c0a6802f010245042a780b5099e3cdc026900301be03fc7da810b01760dc421391270bf620fc3968213040a0fdc8a590e904f602b205dd13903464514821814d0796153c019826b0176079c3aa410b80164514821814d005e02048a083cb0a9e02d4267836706d2449c019820f098103fe064904302fe033207cca930199032600580b5099e451404091410796153c821831107164242040d47d01924244054800b228a410c0a680ff229202dc08e80190ec2020206ec449227d020606490910152054c8cf9731031e06ac7da80812005032605480f7123d02d69c08e232122002c8a281ab200651dc821914907ce01748a080b5016f5cc454940b5a08603fc8a2814d0106063c08e875d0ee605bc17f80f88103020c3aa877729d614cc0b8405d8a9e005a005c00b00a715548a4400b82a6020402e800b026e467a005c05d07be26f418890910102139c27284cf02a604e40d581ad200644e409583b92006020c0c780f707be44fc08b8053006609ac06e80b500161d541e1876122960c6411091270006097c8624053a27e088c12e8a0b038651c4893914b21d24ab416a8a0c801700bc801808303fe010c05b80530eaa002c39f814b224e089c1118219229605ec3c990e880bb0c44848808109ca44fc267914100ba063c0d59003087244ec258914880bb0204272913f228210dc1df83110086139c2678f3724de4d3c0869043005e042c1b4803301ca12dc89d890b0fca0d9c89380c902960172085d13f228210dc84891390642066c2c7810b0206114a085c085068e2f62040c153027a020499d410381d25d1a040ce2321220d7c7da80810206410c54980fb031e06ac0d6879b2006036c085412b886a11041da913e821700640cb85370a62042a07cc171003214c40cb40c9a24e081410580c8819b0c4484840b3a24e082c12b90c4815f03dc24a865f26f23ed4224913f09ba00fc21a8f3702020654095876f0eda1eb43f0890b2276099489380b30ae602ba059c435089244fc26e8101032a04ac3b687e1121644ec3b787910f5a197c9bc81af019a44e416b80af01f2452c10983c301660e7c1d190e906ea161c10a8230815f3ed4016803301c2083c05782a52296)) (q (ReplayFast.packedGroup 6 0xc1a002c0d106de0dc41b48007004600142078311006a060484282d5211900d61b4837100460014207831106de020c9148758800b00141b7800306d209d401a831f0107037c011403586e20dbc00280f5036a282c10b800700fe0da435486b3039e039c01a8953055600e4041879b02ea0e9427682ac810700d435986a90d42105c8d791e507ba0e0a011c36f000e00140da818f01a203d41b8836922560b14041821700460694838808b087e54fc05a408b89aa13748aa89f322a1008e068836f000e0dc41b4912b058a00140c7807f016e425400c802320e214e421f402386e20da4895836f000e01fc0c78019058a052c0d58023200d020e068836f000e0dc41b4912b058a052c002818f00fe0c1c18881ab016e425480380190047020c29a8cf4800b03441b7837106d2022c011946d00d2001c8958a9b20e20c1c13a895304f253141919007218e546c7dd80b52b0a036c00240698622030a011c023055601fc90e8069012a0dbc8d780132ab102561b780ba80d303d403f974701160dbc1b883690e16029c04a91af00d20ae43dc409597060302011c07f00464cd436680c88047022c1b8836922560dbc00380d100fe008c1628d35058a14f45d9402381a20b140a5808b06d202b402d8953218e008c105932520e2037404a40ad858a052c87780ad040a0c4484a887f01bb1d943e181eb05ed02561d7880481170dbc07a837106d203740718095000e022c1889325003a0434067832121c642347fe830104da0f22045c36906e20dbc06e80e3012a022c833409592a651b404a40e386de001c06e80d106e2038c16490bd298a556c871802305b64c9483340e784721a84354825d0e09038e1b7837106d2038c171946d2452556ca8d90bd04a63eb206ec0d106de0da416b80dd00d20b1407380f328da48a4aad951b05c641841298f8481e701a406882c501c5039e188922901c70d441a38bb281bb034432182c500d1034606880dd06e20b5481e40d181a240c206fc34716950346068807f06d2038c06f904881c703d40a981c681bf53141b7800701a20c4480e830106e240f41b482750646409c1618af481bb0da482440d186d2412480b83710625033612e82290ab503261b7872511e102b60569070814f44ac8aa86ef22b101fe1b4807f2d520dbc0de8123020e0c84044407f80fe0dbc044d4bd017501fe05383350a260dbc04481bd037603d41b486e300fe0544114895b08a6031c190831103c22052063c6a11dad02be229881480ff06ec1b4836f01ea022437180a7066a06f44788255087a101c18f86a9057e01fc24c40a786de52f40de8369015e02ec05386b3041a0c7a057d6a90246041c19080ba814f0dc411292bb043a0dbca5e81bb01ea0da405d80af026a001c4be8669014d02be1b4836f06e206ec04494bd042e089415792bb017603d414880c7098a487c2638385063e0c843679319062219a405740c786d20dc41b781bb011252f410e82252576149c9c18007014e0d7405a854506a5030606080d881870c8415f93248183232c45640bb882e001a05bd0950302412205acfbb030a412202cc059018606147b7819f1f0102ce121831502ce377a057caa3006e02bc5e88b150c8a569c58c40af94fe0d3426540ad85b243ba054c3450619025e28d85d10e1502261b794bd054e06f40ec81bb06de0da4034841728da4c4c91483110d521acc15f8089012d029e01b80a701522b0c5608ad706a2593a054c3392b0a0d4457940a795b22c6c1a89584812f13c4245868f0a920d72044c50b04c60f540c3881480d30dbc0034053812e0c240e2870a80174f8c005404d8a06031a005d09f009a2bdc00580e9035e0a8c49c80530a062052029c0c71029002e0268af7011201340748af7035e0d8c02982a3001624e42a6855b089201a41e089ce811303a40ac81af06c624e42ac82a3001612e428a81f1024600740678357124a06540e44069a27a060c7e1404d809a455a02ec8b902d6059c5c5404d95ee3f2c0c1804d02b203a4001947d024641e400e80fb06da064c067912f04c20b5c0a380c10f5101563748a3880a3143402840539f8e060c8a1400b9f06060c8354007800e002c80180db1f6a037c8a097312291002e9f18053001641b402e9043014e01540c781a721222a4c4c24055800e3ed4070910701c64504029914500ba002c83690431e6e029c0548371224e01540a2921d0ae6023c86a8369131654ec225913909de09dc0d0812f182618e403480f3182d001e0299145011206340569003011215340299145001641b402e904301fa05140578007227e029cb00858322921da43b6877101ee0acc3af87ff130a104c7da80b709fe3a5417880032ce2449a003c0ad2006014c8a2800b20da017482183c1000d02be21a80ad2006014c8a2800b20da017482180fd014e58042c191490eda1d5ca7597311f6902b6044854d00a6451479b854f228202ec05683bb0782037404740ad80a64514044854f228202ec86a80ed2292002c053854d20da017482180fd028a00bc01f80c9086a1124225913f09de02b41d1839f1216161c1ba913b07b21054059812916f602bc398862f21221d9c05a8582815b014c00580a7228a41b402e904301fa0514017803f0fbe1f743f2875f0fea1dc408f84ff0b0602b489382f10e61032602e90430016) (q (ReplayFast.packedGroup 6 0x2c4202ec04700ba004e00c8013024101760278013196e14a4570800f01e62ca402e80ef16b9017664985ad0c821af40eb8b790ae1013e8f0801300ba013c489405d8026013c0d880031871013e3668013196e14a4007927701b201a4001805d009e03740598dc71c361ebc0eb811720fe290c6ab406980262b843a19277196e2cec3208b6307d206e2027c01300ba323200dc04f0376006c03980c106b2000c03440738036013c0da8303036e000c0da8063043e0d9c01c800518de00540398ad68037006c1b38c788037013c01c81b70182006c030404f800a0db401c81f7000606ec00c8363009e44ac079853516220bac5b1404f83ee013c034c1210031013e00c8c450f8e1d644574039800a06ac0d680390006032a01cc1b5035a02f40d581a5037600140db800300d20ab401c806303de013c622406980060d2461581fd188a5864156404f826e196c14f828b09ca13ac11e81ec807301ec01c838d188900e63458613009e196405c86eb075601a401c81e909d902f600180bc824314d463940bd800a06ac0d6812102562a8c0da81a5017a030410c8a9d064604a2095c1ad018206ac0d28005036a56b41428219025302ec00982fc8243000c00281ab035a0db4048947d2256412416390c7298a0a1405e8aa2821f36a40878535037636c2087cbcf0a8a36a2076c3b3021e586422993d909dd010e38890d501da159c021411b811a1eec2774101848200a2039c073000a0db41b3800701e60404318837723362d2c0f5832b15850406376807302be0224002836d06ce00cc17282fd2d220c1410f821902022ca44be891715a9040607986bd000a50dc019863917324e0c24a891702021d64561410187e2168c47340738112001400c836d06ce00cc003810100e6087c08d897d25320a6a08dc0f30dda25941978b4282031bb40af82fc811306fc0dd80370112338c676836706da00140af95ad0476047c090811b05f902261b6800706ce0224a3680f3020241241648d4d218d02261b680888247412416490c6823f56b411d92be81970a142178aa2801b047c00180d9001a05e405980cb0a52427a065c00301b2047c05d800d808e2e5461e934310b2176c2a08c1510be21842a18c0717a6485c5d683572b2600343238122801b18ac3608541000a301c32d823b06ae491c60a88e911da027414380cb03ca07a40698c350abe4d2441d9625093e127429083c3073e20ac3ef8233045e0032091c2cf1869047e001837c81c74d3c995405982be0162048c00301e501fe002803280d308f404885530515016602c807f01d20db40948367000e000c20b80690322034203fc12302520db41b3812a80b30db4003836d06ce546c08f80e3008e034447d96a90622000c02c835100fd04ae001841701a201a46a3819082530db4001801305fa52f499a412386da001a08fc00306ce0014071823b02420bf408f811b05090486039858c823f000c002836705fa004c0748121023e4afc11d80ba823f047c17e412185fa004c08d80ba823f004c91480ba823b07d48ec879c823700141b3946d03ea07e411d92290d1652c407483a900c50446aca90b905924492085d033205e09a47e94109898a128c5bd41079aca36bc1758e748207001c7d68185207904068e192d3020e0c8207fc0f729c503ee16280f281e310ac2a480e58a822fb204cc0e501c23f12035c90f181601ac233809915c2392a035cc0b00d602641a2406b9816011c0098dd31c920d2c07c962f00d502662458099067a03e204cc6dd0132126c60580f106ca583a078c6c100d502665158a2f102a10d4487847d01e2001406f80f90f2e10ac6588e452dee08dc04c40f981f215142a48c9c81f32e2c2a08b888023149c00c8535002203fc07d852716462b343888c45122a03d4283839516ba10b44e580f28023149c00c88af0a4e006414d80ff0c5603e45b186b90e2a03cc42f833905d60adc3d880c9002207448c78b5c81f3149c07c40ff8a4e0064296917a81f714b407d852722f6006207dc527003203ec07e8333053503f61a382bb0dbe148a07dc527116903e629a801881eb4ac403840f395f614d400c8afb01df151408d40e7852e0a6491a40df837a06fc00282c10d01026634085a30d7e189c2a6865f00662494b4593571dca15540de81bf03a2074c126824b048a21841c3850129be3f247d6879904b6053c23840258d9a1c3c2bb802507b200f202ec0df01320284001909f008e017204cd6a901be0264071833f0cd1038e001817881bf0fdc42d402582460094252827081bb15340bc85f30c02156c5bd92fe81ab2a448af83bd22cd02ee1a080ba8087035432984e28083010c02090f0816f121c05b40b5861e02d206dc00b168d0346001835c81931af43f140c38bd20cc205fc711017d00e603a8038818300141b940b781de082205ac31d05a502b603b818a812b00742b2408b8a2e146403140838c2a115c174406d80da1c4c0418339065e318a036cc6d1b160cac6964005800a01b2041c1111a4101fe321808b06765bc2002c08300fe0dbc002800706ba14f4596408b99ca0cec3214005808e0dbc003800511f204846264083800601b6002807f116900d60ac81c6800b0dbc03f80f5000a05640e0806d012a03d403f800502b207041b7837106d221ccb54947d004624240d94023881e) (ReplayFast.packedGroup 6 0x1c068853d031504d62a1817281bf12b4376828107a101360ae804d02e611f45c580df000a306c34085a310a62ee2026c04d0a8e302a02fc0a1006d01360ae8c21009a11f402f8caf183a050460d89471795013609a86cf009a05062ab80de826b05cc09a864d1842057431486b9183615740a8855702821c520a8c13507ee140c0b1414190c23c143c4800500661a042d1957b048a2e2a09acbed090a0014abb86810caa19442d18ba5183a21d45e541018c9e019e002810102de05ac1a78075025a059c369872f10da1ec47348037026e0344033866b029a4e5c09541238246001a080c15700fd01d603a80c5807614d40ae407580ea143405440978552031404e4075812e31e404b81010686071c0b58347069e05440b78711047601d40ce8a3f072901d6080816b068e054409a834f02de025c1a181c7028208ec37481a5065a0c9c14292bf018a01d4b0241a585f61ba435086b3057a1c0c27983d725b607645cc82510906579a04bc175012e076a0cec00524550506ac99478812f022409b816b0502052c0de81bf000a1c2c2d1823902020d0c0e3814d068e0d3c0a8816f04760c9c09692bf03ca17e441d8097103604ac407889282030404974819c820305ac0808c79015104060e3814d05ca0bec0308137056e04042d1924902de05040d2886d1cd21e820d2c1c7029a1b6c8f5814b0502060a0a0c1d90b46071c0a686db02ea07248f581a50296194c0a041c990de21ac9239189073a073c0b94101826e0adc03082fb05ca071c0a686db039a1b1c38186e902ea07240a591eb10da21ac734918905ba040423081d9039f031404e812d282a05420e6c137056e0b940e3814d0c8e1b6c09586c30d0a05d40e4814b23d61694437886d248e39a49a4858b09b60b7a0e4c28103b5071e0e385d2826b05ac1a1834f026a08ec0b741c7826e168c2e085bd029604ac0b586df038e47ac4378f0526c604b20e3c1c702d6171c1a1834f02de19640e482fb00c20764074879e83931b9cb5c41c7826e05442de812b02d60d1c124812c83870794905810082fb10d40be81c3038b150c03941c3886a003a026c50326564d3c02641b998f2140c25086e909da0e9c0ea41b5826e1af436792b3231e18dc1cb907d0bce168c2df86c5025a48941c886ad0d4e13d412c856102dd05ce174817188b206fc0b9840b180e05c45e38bb5036a2e84327834f05622e1a0dacc07178e2ed417584af0dbe070c60281b5070206e20e1c17108be18bc5c3892d180106d62578bb5180e2f1c36f81b910be204409884f9102a12840da41b982e2246401b41b585d605c435c8e69102220741778c030b465a1cb49812505c106ce094889e82bf006429a815e83631b9c1848704835f00dc0d6c54502bd05b60358c1482771af436c956f0bce04aa09ad2e32d4e4b82097d381032103be895943f20e103b6a8d866880bf03bc07640358d724fc4b2f9654802b005403a8159006a06fc28f4035802a14540db890e802b00d40dd8015091500d648a8015806a15540028015097207c447e4015a706000c09d81592e8e03fc09a84b90a26018c00a8681044203c44ab805f01f100560ac9747035a04d428980630a2a12e407f8343027606bc2d18221025e005202fc0a100be092c7d94015924a0054645412f89f2249400a8c8d025e1ae40b641af826a03fc535849a835b04ec0d5c059018106a6229946f040253d209dc003026a5aa41b1813b000a03fc02c909f001644bc8b7907922ae404416b8aed2e31022602c808881af08ec06b41a78e0e0c6438140b3a63a4fc472b400f801e02ca054c00f0151041e0078106834b003c82e40bb801e02ea068c00f01a101b6007806c82af003c0ab419d801e0c320cbc00f0d1d064e0078d72831b003c527418b801e2cb20c3c00f081906160078a368307003c8144181801e278a0bdc00f1a2105d60078c1682e3003c604416f801e2eba0b5c00f17a9059e0078c3c82bf003c5b2415d801e308a0a8c00f17cd05360078c368297003c61d4149801e39620a3c00f1ce504f60078340826f003c5e04133801e2fe2097c00f191d04b60078b968257003c6194129801e14ba090c00f0ad5045e10885b6810b14f4042411182222df2084c00f14050406007908681fb016437496ba81df034c90583b303e5037663480dd0a8a2e0206ec1bb110903360078c2317ba03f45e5401380364cd2007c00f002503266158101064d0126024859a804b155c33f400f804a14a4007855a804b1b34295855724ee003c0128109098d02f6b5c870b1c7600f205cc55b196210f40b080cc80d7063c2a4854500d502ce059854b097e38ca059c4ab1845009e34083d70b2e086ca9c829d004e164a039c00d0d72187438a88590bb61bfc1a1885f10221ec443087990fd2197c01b807317962ee419d82ef0192168c09981d1014a554c5c58bed070a028439e95b50cc61002039c00d0d72187438a88590bb601ca03dc65b173501ce5ee88191795003601b800d184101a62938473195d00b601680a10541009600785290ab60564012404f8dce167a023c65f2601004600980110a5d004e02380030025011e027804700d201cc0f5803b0a6a2f72039c1df00d301a429e837d1b4d01a6023804f03d614f4b3c4009828a002202ec5451621004e02e92930026013c5a581eb01de)))) (q (q (ReplayFast.packedGroup 6 0xec005853b02e5002e156804300be00dc9a181df10be20444308f0500160df45c58c1d26ce0ecc2d1936305de306c9608c20801700ec021805f006e4d0c42c85db03be485c4308f0510be1c442c39351241e125c1a1837d0102564c5c5823b012e196c03286e900ce224c60d86c70f660afc499807d015a0e9c2b68129017e51bc40f800a80cf00140b88507293251ea032c043268621642ed92170102483c1a1858700f230e40028171128e5314a4c818b1835017e1be8bb88087010c03a8108808704dc0b5805f02660194033886d102239a403a816701a2001415b86bd05d60bbc2d192b300d204ac01d85a709f605340ba80d9024e026c0f2804305ba052c1a7816e80cf034490b816f010e05cc2a1815c80cb017c099816b018a01d40b38527026e0194a288343014a04b4ab5812a80cb04dc17586bd0dbe21bc436882510225724ab7813b029a04ac25081b480bf060c0ae818d07ee017c1ab801f006e04b4050806480bf003c0b5816f069e1b7c4cc886f23b6017c0e188230259019609b816b00ea059c17580891f59017e02f83e902b9017e033812b0c4a0fdc0b581010bf604b40928343069e05bc09b80650296075c9bc805f1f310496080812d0bf6019c095855d000a05ac36f917d02de0d5c231814a82030614080816e80cf00140658125030a0604033418d8a8205d2098c6c5298a05c2026c00501de04c200bc04d002d037e06f80168167197c059418baa26005a0c3c28f002d009601280168087010c00b415582aa005a034c069002d061622f801682f712b400b4171a456005a061c0c3002d058eb7b801682c3101400b415b853a005a0abc6b7002d05463cb8016816f02dc00b414b99ba005a0a4ccb1002d051e32f953a828b197c0c24141ac96005a09ec65f0f2904c6abb8016825f4da400b4127a512005a092d397002d048e11680168243197c9f3411f8cbe10ca08cd29f002d045e32f85e08217171400b40fd8b86005a07bc673002d03d632a801681df194c00b40d98ca2005a068c633002d032e3178016817f197c24a40b98cbe178a058c47d002d026e33e801681271a0400b40918d721b0406c408b811602445d28aa302f6501442c85db091a3362048c5450a8614d41be8173117605bc267838f059e2e7c0dc8ba904060032045c06b174a15142a08ba2810314f429a8ba480f314f429a807280e315640d34069800a5a3a00bc0170a8a01c200bc017037601e40b98017010201a4249408181162fd403c8173002e2f4404087430d7222cc5d5865b194e0bb404480372d3e2e4a040c07902e6005c0dc849a80f3150c0384017802e006c049401780e2005c03c803a802f0e2400b407180e2020472e407180e2126c2a6860100e336ac0488743011635845b0833b0d82072c60f84a106a201c442f88591cd220442ed857f0262483c09284f92d0e39aa048cb61010203f472e4081839614f460f407181164adc38b8e650c5201c470540798a62304a038c07901ea01e4959918f044201c42f0865707da022c0f1871101220202038c079256616fc038407980f215d2048ccd1065e0ccc62e407981221c441cb86cf00f21ba4a5692b10a1e056c2884079812212848c792b304420e5c367809b099201e4375826f0bc101e61cb84a10d9e026c264947d0e224acc96680bf099a292c03c82bd02321644056409b8e2212848c792b304421b3c52086eb260a1332048d2c30126022c00180911696234c58b408b8136052c00d808a813715140a3408b829215040a34085ace20302040c13d000d01b63db909480c755fc0674055807203a4992801d019d0106350823900aa0102015c61d280d009e020801b00260014004816106c6141c8cf81c1266a03a401580b100c6361c0138023085e021466d40278d0207ec01385952971018e020800506c6058400d8013233e0704074802b1b0e141c0589335052610bca2e402b8026010400d802b0125013e873810b058a3fec86f826921f90106020801312290106001804080930d8c0a04041921e004e00980ba8043068c7f240138a06004c00ac1bb0915004e0dd855502c200142ac81bf002a004c1b1802115ee480418b93810012205407c8041093629ac01983e30bf20a5495f802300d62e6a020c1bf01720544b7b402180260d8c38881bb037e156495594f727c64c646158021003a06a4a728041123a05c2020c1bb025d004e2aa80150376004c245403f8dfa03442a48196802703b405540098112058400480f707be018c17c800907be4ed407b81610026018a004c08b02c621341b68081007e058404593610066058c00a93ab06ce0b9437682f900b201b403189f307760f6c04d80cb009e00240208efd0dc6026409080ef22b20fc482491bb22a205142c4811680134e04019868105ca10bc0048049151e43dc16d886919b5032e0fa946d02ad01b607480f30196338c02d812280934e0499b8bd1085e346c6828127175500fe1b6808b02c62134040826102c2022c9b0803302c600549d5836705ca00fc14280e905f2018c08f83db013600240c6835100d900fe04586fb02c24d849d5836701760864a36922926260afca3c91d9023a0234024961e801303bc8a99159209200fc0044163a756022cba386852d21055e0c6853d030d022e00d828d036e0be40454151800a06f420d86808283) (ReplayFast.packedGroup 6 0x42007c01100b20d0c06080272b26002c11d8015000a003400780a90cb6027427782510236535c00dc0230125005601c8036802300540058011035900560dd815f00230054008848a80335a44b384015802206ec48a40118092006c0088015003205ec5b196bd0022005400c817b16c6002c5668b1106a2007c551864f056203ca00fc00501ea04bc1ab8251003e0d8200ac53d0015004600889150022005201dc357047606f40028089037e1c2c11c8053064e526495f4011807e00ec05d81bb002100ee005803b01e61b044bb805c807f00fc024c01b0a8a002a01fc01b001600ec5b186b908610046388801106a900ee0af81bb035d00d601d907309aa459a017c00b00572b7c803819f20e1002600480c0804b05e4006402188920f4c047401d831e00360058021032a066400e8fdb001a001401a8043003a004c02480bb0056035c40a938d004900ae05d8005037a004c061804d0162055c0b18237004a1a843548577018d009619383630649007600e80210016066c0cc80bb0096401a00ed34f006a003400281bf0042002c0cc836706c602ec1ab9325003a0434a7b80cf064a180c30580250055003605d8005006a06fc010800b03360664017803f001a06449a780371fa208ec98c808b1ede0a540bf8545159900fe01780210016066c0ca804b20e100be01a81bf037a004c0058363005e013c15f8139271a01aa017c035005e155c1b1800b004206540cc8fdb264a0434192860b0c2a115c483800f02d21a5c003402f86c600d40df81bd001600840ca8199009200bc9a78fdb009e1a843548576805f0d8c01a81bf0026002c0108195033200bc7ed93e3009e4e3401f8378805f0d9c01a800506ae0d8c0df802100160664992801d29ee033c015c0db00550086005802f00da002c01780550042425202ac02f0176012e02a823b006d00be1b18367006a06fc005802f0d52012c02f934f20b2067c02d8fe480bf001c846901d015603ea025c367006a0d8c01786a90d32155c02586a906c600d40df805b8176013e1ab80628097426c84680070092002c7f2819f087641649a7938109d2407422982c50a8a3522017c035213e155c1b18367000a06f40098049001642748468033000e426c0a7820f079602ec1d6804b06ae40743768123005e0b1417b808b0a8a25e407387c0809742341d6901d058a151407980458d2e041a01ac035266a48740a98045137a02ec0258139021a0c943058082809702ec01a9335243a26f400280490016009c1b193810966012c35086cf02aa02e41f8819b1149012e11a8c2b243a4cd40a9824f137a0114002934f01c61324094801108420e5c09c8037023a061c08680950c16047c64a40498e2202ea01ac0bb121e012c00288dd00164cd490e836327a6012402780ff2e8e016c08a81b3045601dc05b80b90069016e25a889e809f243c0258363000a2374250800b2d0e4e34192804f02b224e48cf8157027a00d2027c4a101d602d2024c36306ae03a402b9747019e0124abf404b8016064407480572e8e0454075938d0191012690f80490021010e86a814880030004090403d9a46315201bc3112d4e4c92015c0f30056016c0884035914a0654547402b81e6013c5514023951e068400bc3f1012500367f9819b1fbd002e00b800d02e611840be800b0a4e003423080230f1a1bc2011c043002e00340e28172801b002c011852708e60034657802a801b00dc021800b0046488c60d8017001a24645dc402b8a82002c0119223002e010c60786bf0166002c0119223181e00dc006c8611e0a010c35f800b0046149c00b861d006a00ac006403590c23c14324838503e100ae28a80590179008e0058017006e00d400686c90a2a06e49c081bd037e0164b5d92bb03621b442d1802b0a822f24608803d103621ac41d91eb03ca0d0c011403d801600d400681b9008606fc0de86c9006e01640d880170a2a4e0495d85a3005615043999387171100ae0218c0b183a00ec418938f10360d0c399802b018100ee2699076806b005c02186ed006a15040394035801600ec021804b000a00cc00b871910c21fa401a85570c8218742a688cf181600f43318f590d1a59bc1238b888097005c01d80430e32218492386ed006a002c2ab854d0a060b3c00288e5011200cc039927d007900d6005801717da231c025800d0a8210ac167803517e5012e00581b901e100ee01d804b01ca10aa025c03b118e002c00b82cf03722fcc01a800c807b1ae495a88610fd2284442f8811104a1504369861d10ee4c342d587e7047d00ee005803b001a1b2428a81b9027e012c5e490790ab606f40df847900e2018401e92bb225e0b44572404b801606e409f85150d9200dc02c84d72d764aec1eb925129a500ee00b80430dda01cc00b80430d7200dc95a8861104a1fa4376800b086a190430e854107d2004c2ad845d080619941ff80a10b5a0dac1c286cf25fe03e200bc005001600ec05880930b4604640658619029203bc026804301be003436986b90066005c2a685410e2a16ac01b815108a206f40df886110be02641cd823712b63a043f49247102216e40ff810b106208fc4728bf31722053c41f87348077002c06f8135002d00d636980430e3221642ed91eb10c22094923861d2d9e00d4ae695b10096099c03d400b80160df40c980cc8017)) (q (ReplayFast.packedGroup 4 0x340058001068623ec015801100060c440064001800a007c005823b068600a400a80012d52015c0c8400184760d0c01b801100b200a400a80270002006c0208327003e4cd400794b10045003e01b8329004e004402c8029068608ec00a800100361c2c2d18385001e007c4e093350016196c128802106a2043a010c7812b2607e200dc01f243a4cd4005823b06861c44017800d2962023432d8021005a028c0a3801b0d260e4c094827c805b02e40a284090035008600f800d030a48040b04001806e009c0088059003e00a490e9335068608ec00a8711007200bc00680e929624f8c0e092bf0cb6050ca628001030a010c065803b0236008407b81dd0282009c130807f006a03540b6842b1092027c050890d005900ee0ad80930b2e058a000d4b10cb608ec07492bf011a487499a800b0e22000400d8117008e05dc2ca8d42800352c421a921d0e2211140108147000200d41fb8b0a80730d0c01b80270052004402c801f0476005468e890e805300dc0df8013037a0d0c11d801500220ca4007801f001600340b2956d257e480401d8091005e52c404682830052044c01c855700365264a6b85f901a603f495e87cd006a218c21587830312028401e80dc8073068483c402f803e00ba01bc34303560042011d59312fd003e007801f8006) (q (ReplayFast.packedGroup 3 0x1ba000c005003a0c4400b8009003a546c188800d002a063c0008019062e0db4b549335243a00ac47d94b100864afc07a81310076046c0074019802a063c00c80c0801b006c0068009804e002200dc01d0622005e074802a801b00540c78085003a0054a8d8311031e000418b836d2d524cd490e802b011a23ec95f94c5001e003437593df132d005600a800122ad005600e83110056007400981bf255600140c795930aae0c4400088fb020a08ec95f8089298a005ca6b84ef001f107c8389049218e44ac8aa82c709aa3152006c031022e00cc20f90491f76431c8959155014e4564070892f058e266a000c0110006) (ReplayFast.packedGroup 2 0x110006002c012800106c60d9c00e96a9000a546c0038011020615140224005803a00140df81bd00020d9c009870b06120d5c47d831106c6063c028920129f65aa40048557015d00260768010800b000418d80050e220e52002c18f121d00060c78001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34987 : (runProg 6 (evenMask 217) (s34987,get4 s34987 0) p34987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s34987 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z6997 u46 46),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z4493,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1946 u46 46),Z5006,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2740 117),Z5675,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z3982 u78 78),(R (R Z7319 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1172,Z4678,Z1172,Z1172⟩,⟨Z2066,(R Z5127 u86 86),Z2066,Z2066⟩,⟨(R Z2910 u128 128),Z5844,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4141 u86 86),(R (R Z7642 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1450,(R (R Z4794 u78 78) u90 90),Z1450,Z1450⟩,⟨Z2267,(R Z5277 u109 109),Z2267,Z2267⟩,⟨Z3098,Z6394,Z3098,Z3098⟩⟩,⟨⟨Z658,(R Z4288 u90 90),Z658,Z658⟩,⟨(R u65 Z1700 65),(R (R Z4906 u86 86) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R Z5419 u91 91),Z2609,Z2609⟩,⟨Z3455,Z6755,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,Z7086,(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z4533,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1967,(R Z5033 u109 109),Z1967,Z1967⟩,⟨(R u53 Z2757 53),Z5718,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z248,(R (R Z4020 u78 78) u109 109),(R (R Z7397 u64 64) u128 128),Z248⟩,⟨Z1205,(R (R Z4733 u78 78) u86 86),Z1205,Z1205⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5160 u86 86),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2934 121),Z5986,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4169 u86 86),(R (R Z7687 u64 64) u128 128),(R Z466 u42 42)⟩,⟨Z1496,(R Z4817 u78 78),Z1496,Z1496⟩,⟨(R u47 Z2306 47),(R (R Z5313 u90 90) u91 91),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3204,Z6474,Z3204,Z3204⟩⟩,⟨⟨(R u47 Z724 47),(R Z4314 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1789,Z4926,Z1789,Z1789⟩,⟨Z2665,(R Z5474 u91 91),Z2665,Z2665⟩,⟨Z3539,Z6821,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3835,(R Z7133 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z4610,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1995 47),(R (R Z5058 u86 86) u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z5748,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨Z315,(R Z4062 u91 91),Z7526,Z315⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z4752 u78 78) u86 86) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u106 Z2182 106),(R Z5190 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2953 57),Z6094,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4205,(R (R Z7758 u64 64) u128 128),(R Z545 u91 91)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z4852 u78 78),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u63 (R u47 Z2413 47) 63),(R (R Z5355 u90 90) u109 109),(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3355,(R (R Z6598 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R Z4361 u91 91),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u4 Z1827 4),(R Z4950 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z5525,Z2697,Z2697⟩,⟨Z3585,Z6861,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R (R Z7214 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1129,(R Z4642 u109 109),Z1129,Z1129⟩,⟨Z2033,(R (R Z5086 u86 86) u90 90),Z2033,Z2033⟩,⟨Z2866,(R Z5821 u109 109),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z346 4),Z4101,Z7586,(R u4 Z346 4)⟩,⟨Z1365,(R Z4772 u78 78),Z1365,Z1365⟩,⟨Z2219,(R Z5218 u91 91),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R (R Z6166 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4253 u90 90) u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u96 Z1634 96),(R (R Z4879 u78 78) u109 109),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5393 u90 90) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3415,(R (R Z6686 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4400,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u68 Z1863 68),Z4974,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2717,(R Z5564 u109 109),Z2717,Z2717⟩,⟨Z3645,Z6923,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R (R Z7015 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4501,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z5010,Z1951,Z1951⟩,⟨(R u117 Z2744 117),(R Z5682 u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z3987 u78 78) u90 90),(R (R Z7342 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1178,Z4686,Z1178,Z1178⟩,⟨Z2073,(R Z5133 u86 86),Z2073,Z2073⟩,⟨(R u57 Z2918 57),Z5850,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4146 u86 86),(R Z7656 u46 46),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),(R (R Z4799 u78 78) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u106 Z2272 106),(R Z5285 u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3102,Z6406,Z3102,Z3102⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4292 u90 90),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R Z1734 u42 42),(R Z4912 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2623,(R Z5428 u91 91),Z2623,Z2623⟩,⟨Z3496,Z6768,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,Z7096,(R u65 Z34 65)⟩,⟨Z1018,Z4546,Z1018,Z1018⟩,⟨Z1971,Z5038,Z1971,Z1971⟩,⟨(R u53 Z2761 53),Z5723,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4025 u78 78),Z7501,(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),(R Z4737 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R (R Z5167 u86 86) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z6010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z514,(R Z4174 u86 86),(R Z7701 u46 46),Z514⟩,⟨Z1500,(R Z4822 u78 78),Z1500,Z1500⟩,⟨(R u106 Z2386 106),(R (R Z5322 u90 90) u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3208 u128 128),Z6494,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z734 80),(R Z4334 u91 91),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1797,Z4932,Z1797,Z1797⟩,⟨Z2671,(R (R Z5482 u91 91) u109 109),Z2671,Z2671⟩,⟨Z3547,Z6831,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,(R Z4622 u109 109),Z1082,Z1082⟩,⟨Z2010,(R Z5066 u86 86),Z2010,Z2010⟩,⟨(R u53 Z2818 53),(R Z5793 u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z322,Z4080,(R (R Z7545 u64 64) u128 128),Z322⟩,⟨Z1305,(R (R Z4757 u78 78) u86 86),Z1305,Z1305⟩,⟨(R u106 Z2186 106),(R Z5201 u90 90),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6108,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4220,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u63 Z1568 63),(R Z4856 u78 78),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 (R u47 Z2420 47) 63),(R (R Z5365 u90 90) u109 109),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,⟨Z3373,Z6630,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),Z4378,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1834 4),(R Z4957 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2701,Z5533,Z2701,Z2701⟩,⟨Z3593,(R (R Z6877 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,Z7248,(R u68 Z164 68)⟩,⟨Z1135,Z4653,Z1135,Z1135⟩,⟨Z2044,(R (R (R Z5094 u86 86) u91 91) u109 109),Z2044,Z2044⟩,⟨Z2882,(R Z5826 u109 109),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4109,(R (R Z7596 u64 64) u128 128),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1397,(R Z4777 u78 78),Z1397,Z1397⟩,⟨Z2230,(R Z5227 u109 109),Z2230,Z2230⟩,⟨(R u121 Z3028 121),(R Z6218 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z603,(R Z4265 u90 90),(R (R (R Z7829 u46 46) u64 64) u128 128),Z603⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z4884 u78 78),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5398 u90 90),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3424,(R (R Z6710 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z938,Z4406,Z938,Z938⟩,⟨(R u53 Z1879 53),Z4991,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z5569,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3675,(R (R Z6958 u64 64) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),Z4518,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z5024,Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z5688,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3994 u78 78),(R (R Z7361 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1182,Z4698,Z1182,Z1182⟩,⟨Z2080,(R Z5139 u86 86),Z2080,Z2080⟩,⟨(R u57 Z2926 57),Z5864,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4157 u86 86) u109 109),Z7665,(R u65 Z430 65)⟩,⟨Z1476,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1476,Z1476⟩,⟨Z2278,(R Z5290 u109 109),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6430,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z716,(R Z4297 u90 90),Z716,Z716⟩,⟨Z1744,(R Z4916 u86 86),Z1744,Z1744⟩,⟨Z2645,(R Z5447 u91 91),Z2645,Z2645⟩,⟨Z3505,Z6795,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R (R Z7106 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4592 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z5044,Z1975,Z1975⟩,⟨(R u117 Z2781 117),(R Z5729 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z281,(R Z4033 u78 78),Z7512,Z281⟩,⟨(R u96 Z1228 96),(R (R Z4743 u78 78) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2173 106),(R Z5172 u86 86),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),(R (R Z6028 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z520,(R Z4181 u86 86),Z7733,Z520⟩,⟨Z1508,(R (R Z4841 u78 78) u109 109),Z1508,Z1508⟩,⟨(R u47 Z2402 47),(R Z5329 u90 90),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3319,(R (R Z6530 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z742,(R Z4344 u91 91),Z742,Z742⟩,⟨Z1805,(R (R Z4937 u90 90) u91 91),Z1805,Z1805⟩,⟨Z2679,(R Z5488 u91 91),Z2679,Z2679⟩,⟨Z3566,Z6843,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3861,(R (R Z7151 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1092,(R Z4628 u109 109),Z1092,Z1092⟩,⟨(R Z2024 u111 111),(R (R Z5076 u86 86) u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2833 117),Z5798,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z329,Z4088,Z7567,Z329⟩,⟨Z1312,(R (R Z4762 u78 78) u86 86),Z1312,Z1312⟩,⟨Z2193,(R Z5208 u91 91),Z2193,Z2193⟩,⟨Z2999,Z6126,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z574 68),Z4228,(R (R Z7781 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u63 Z1572 63),(R Z4870 u78 78),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5371 u90 90),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3382,(R (R Z6650 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z864,(R Z4389 u109 109),Z864,Z864⟩,⟨(R u68 Z1848 68),(R Z4962 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z5540,Z2706,Z2706⟩,⟨Z3611,Z6892,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R (R Z7264 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1153,Z4662,Z1153,Z1153⟩,⟨Z2055,(R Z5104 u86 86),Z2055,Z2055⟩,⟨Z2895,(R Z5832 u109 109),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4125 u86 86) u90 90),(R (R Z7617 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1409,(R Z4782 u78 78),Z1409,Z1409⟩,⟨(R Z2238 u111 111),Z5233,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),Z6270,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z621,(R Z4278 u90 90),(R (R Z7842 u64 64) u128 128),Z621⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z4889 u78 78),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2582,(R Z5403 u90 90),Z2582,Z2582⟩,⟨Z3430,(R Z6727 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z950,Z4470,Z950,Z950⟩,⟨(R u117 Z1907 117),Z4996,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z5655 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,Z6972,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,Z7057,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4524 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5029 u109 109),Z1963,Z1963⟩,⟨Z2753,Z5694,Z2753,Z2753⟩⟩,⟨⟨Z228,(R Z4008 u78 78),(R (R Z7376 u64 64) u128 128),Z228⟩,⟨Z1192,Z4713,Z1192,Z1192⟩,⟨(R u57 Z2095 57),(R Z5144 u86 86),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z5968,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z452,(R Z4162 u86 86),Z7676,Z452⟩,⟨Z1484,(R (R Z4810 u78 78) u91 91),Z1484,Z1484⟩,⟨(R u106 Z2284 106),Z5299,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6450,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4303 u90 90),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1761,(R Z4921 u90 90),Z1761,Z1761⟩,⟨Z2659,(R (R Z5456 u91 91) u109 109),Z2659,Z2659⟩,⟨Z3531,(R (R Z6805 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,(R Z7124 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4602,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1984,Z5051,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z5735,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z304,(R Z4042 u78 78),(R Z7518 u46 46),Z304⟩,⟨(R u57 Z1242 57),(R Z4747 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R Z5176 u86 86),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2947 57),Z6050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4192 u90 90),(R (R Z7740 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1518,(R Z4845 u78 78),Z1518,Z1518⟩,⟨(R u63 (R u47 Z2407 47) 63),(R Z5336 u90 90),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3341,Z6578,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z793 80),(R Z4352 u91 91),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1815,(R (R Z4944 u90 90) u109 109),Z1815,Z1815⟩,⟨Z2692,(R Z5500 u91 91),Z2692,Z2692⟩,⟨Z3575,Z6854,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R (R Z7187 u64 64) u128 128),(R u4 Z156 4)⟩,⟨Z1099,(R Z4634 u109 109),Z1099,Z1099⟩,⟨(R Z2028 u111 111),(R (R Z5081 u86 86) u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),Z5812,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z334,Z4094,Z7576,Z334⟩,⟨Z1349,(R (R Z4766 u78 78) u86 86),Z1349,Z1349⟩,⟨(R u47 Z2200 47),(R (R Z5214 u91 91) u109 109),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3003 57),Z6146,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),Z4238,(R (R Z7796 u64 64) u128 128),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u96 Z1582 96),(R Z4874 u78 78),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u80 Z2498 80),(R Z5388 u90 90),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3388,(R (R Z6669 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z885,Z4394,Z885,Z885⟩,⟨(R u68 Z1857 68),Z4968,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2713,(R Z5559 u109 109),Z2713,Z2713⟩,⟨Z3635,Z6910,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3966,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1161,Z4668,Z1161,Z1161⟩,⟨Z2061,(R Z5109 u86 86),Z2061,Z2061⟩,⟨(R Z2906 u128 128),Z5839,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4129 u86 86) u91 91),Z7633,(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R (R Z4790 u78 78) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z5252,Z2242,Z2242⟩,⟨Z3087,Z6354,Z3087,Z3087⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4283 u90 90) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u1 Z1668 1),(R Z4895 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,(R Z5408 u90 90),Z2602,Z2602⟩,⟨Z3446,Z6737,Z3446,Z3446⟩⟩,⟨⟨(R Z967 u91 91),(R Z4483 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1925,Z5000,Z1925,Z1925⟩,⟨(R (R u53 Z2736 53) u61 61),Z5660,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3727,(R (R Z6981 u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7000 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4494,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z5007,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2741 117),Z5676,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3984 u78 78),Z7323,(R u1 Z186 1)⟩,⟨Z1174,Z4681,Z1174,Z1174⟩,⟨Z2068,(R Z5129 u86 86),Z2068,Z2068⟩,⟨(R Z2911 u128 128),Z5845,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4142 u86 86),(R Z7648 u46 46),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z4795 u78 78) u90 90),Z1461,Z1461⟩,⟨(R u106 Z2269 106),Z5278,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3099 u128 128),(R (R Z6398 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z660,(R Z4289 u90 90),Z660,Z660⟩,⟨Z1706,(R Z4907 u86 86),Z1706,Z1706⟩,⟨Z2610,(R (R Z5423 u91 91) u109 109),Z2610,Z2610⟩,⟨Z3456,(R Z6760 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R Z7091 u46 46),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4538,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,(R Z5034 u109 109),Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z5719,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z249,(R Z4021 u78 78),Z7491,Z249⟩,⟨(R Z1207 u32 32),(R Z4734 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5163 u86 86),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),Z5994,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4170 u86 86),Z7688,(R (R Z487 u78 78) u90 90)⟩,⟨Z1497,(R (R Z4818 u78 78) u109 109),Z1497,Z1497⟩,⟨(R u47 Z2308 47),(R (R Z5315 u90 90) u91 91),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R Z3205 u128 128),(R (R Z6489 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4322 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1790,Z4928,Z1790,Z1790⟩,⟨Z2666,(R Z5476 u91 91),Z2666,Z2666⟩,⟨Z3540,(R Z6825 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3837,(R (R Z7136 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1070 u86 86),Z4613,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2004,(R Z5059 u86 86),Z2004,Z2004⟩,⟨(R u53 Z2809 53),(R Z5789 u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z316,(R Z4064 u91 91),(R Z7527 u46 46),Z316⟩,⟨Z1299,(R (R (R Z4753 u78 78) u86 86) u91 91),Z1299,Z1299⟩,⟨(R u106 Z2183 106),(R (R Z5193 u90 90) u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2955 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,Z4206,(R Z7759 u46 46),Z546⟩,⟨Z1553,(R Z4853 u78 78),Z1553,Z1553⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z5356 u90 90),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3357,(R (R Z6600 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),(R Z4362 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),(R Z4952 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z5526,Z2698,Z2698⟩,⟨Z3586,(R Z6865 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R (R Z7226 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1130,Z4649,Z1130,Z1130⟩,⟨Z2038,(R (R Z5088 u86 86) u91 91),Z2038,Z2038⟩,⟨Z2878,(R Z5823 u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z347 4),Z4102,(R (R Z7587 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1367,(R Z4773 u78 78),Z1367,Z1367⟩,⟨Z2223,(R Z5219 u91 91),Z2223,Z2223⟩,⟨(R u57 Z3014 57),(R (R Z6168 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4254 u90 90) u91 91),(R (R Z7817 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R Z4880 u78 78) u109 109),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5394 u90 90) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3417,(R (R Z6688 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4402,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u68 Z1864 68),Z4975,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2718,Z5566,Z2718,Z2718⟩,⟨Z3647,(R Z6928 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R (R Z7021 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),Z4502,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1952,(R Z5021 u109 109),Z1952,Z1952⟩,⟨(R u117 Z2745 117),(R Z5683 u109 109),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z3988 u78 78) u90 90),(R Z7349 u46 46),(R u65 Z208 65)⟩,⟨Z1179,Z4688,Z1179,Z1179⟩,⟨Z2076,(R Z5134 u86 86),Z2076,Z2076⟩,⟨(R u57 Z2920 57),Z5854,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4154 u86 86),(R (R Z7659 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),(R (R Z4801 u78 78) u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2273,(R Z5286 u109 109),Z2273,Z2273⟩,⟨(R Z3103 u128 128),Z6414,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4293 u90 90),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1738 u42 42),(R (R Z4913 u86 86) u109 109),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,(R Z5429 u91 91),Z2634,Z2634⟩,⟨Z3498,(R Z6775 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7098,Z35⟩,⟨Z1023,(R Z4589 u109 109),Z1023,Z1023⟩,⟨Z1972,Z5039,Z1972,Z1972⟩,⟨(R u53 Z2762 53),(R Z5725 u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4026 u78 78),(R Z7508 u46 46),(R Z277 u86 86)⟩,⟨(R u96 Z1217 96),(R Z4739 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2163 106),(R (R Z5168 u86 86) u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2939 121),(R Z6014 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z515,(R Z4177 u86 86),(R (R Z7704 u64 64) u128 128),Z515⟩,⟨Z1505,(R Z4823 u78 78),Z1505,Z1505⟩,⟨Z2388,(R (R Z5323 u90 90) u91 91),Z2388,Z2388⟩,⟨Z3209,Z6498,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z736 80),(R (R Z4338 u91 91) u109 109),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1799,Z4933,Z1799,Z1799⟩,⟨Z2672,(R (R Z5484 u91 91) u109 109),Z2672,Z2672⟩,⟨Z3548,(R Z6835 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,Z7145,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,(R Z4624 u109 109),Z1087,Z1087⟩,⟨Z2013,(R Z5069 u86 86),Z2013,Z2013⟩,⟨(R u53 Z2819 53),(R Z5794 u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z323,Z4085,(R (R Z7556 u64 64) u128 128),Z323⟩,⟨Z1309,(R (R Z4759 u78 78) u86 86),Z1309,Z1309⟩,⟨(R u106 Z2187 106),(R Z5202 u90 90),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2977 121),Z6114,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4222 u109 109),(R (R Z7768 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u63 Z1569 63),(R Z4857 u78 78),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 (R u47 Z2421 47) 63),(R Z5366 u90 90),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,⟨Z3375,Z6634,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),Z4385,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1836 4),(R (R Z4958 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2703,(R Z5534 u109 109),Z2703,Z2703⟩,⟨Z3594,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R Z7253 u46 46),(R u68 Z165 68)⟩,⟨Z1137,Z4654,Z1137,Z1137⟩,⟨Z2046,(R (R Z5095 u86 86) u91 91),Z2046,Z2046⟩,⟨(R Z2883 u64 64),(R Z5828 u109 109),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4110,Z7597,(R u68 Z366 68)⟩,⟨Z1398,(R Z4778 u78 78),Z1398,Z1398⟩,⟨Z2235,Z5228,Z2235,Z2235⟩,⟨(R u121 Z3039 121),(R (R Z6230 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z609,(R Z4266 u90 90),(R (R Z7832 u64 64) u128 128),Z609⟩,⟨(R u96 Z1643 96),(R Z4885 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2560,(R Z5399 u90 90),Z2560,Z2560⟩,⟨Z3425,(R (R Z6712 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z940,Z4409,Z940,Z940⟩,⟨(R u53 Z1885 53),Z4993,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z5570,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3677,Z6961,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R (R Z7036 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5025,Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z5689,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4001 u78 78),(R Z7366 u46 46),(R u65 Z218 65)⟩,⟨Z1185,Z4701,Z1185,Z1185⟩,⟨Z2081,(R (R Z5140 u86 86) u109 109),Z2081,Z2081⟩,⟨(R u57 Z2927 57),Z5866,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4158 u86 86) u109 109),(R (R Z7666 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1478,(R (R Z4806 u78 78) u91 91),Z1478,Z1478⟩,⟨(R u106 Z2279 106),Z5294,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3158,Z6442,Z3158,Z3158⟩⟩,⟨⟨Z717,(R Z4298 u90 90),Z717,Z717⟩,⟨(R u106 Z1746 106),(R Z4917 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2646,(R Z5448 u91 91),Z2646,Z2646⟩,⟨Z3506,Z6796,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R Z7114 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1033 53),Z4594,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1976,Z5045,Z1976,Z1976⟩,⟨(R u117 Z2782 117),(R Z5730 u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z301,(R Z4034 u78 78),Z7513,Z301⟩,⟨(R Z1231 u86 86),(R Z4744 u78 78),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2174 106),(R Z5173 u86 86),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2944 121),Z6030,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z523,(R Z4182 u86 86),Z7734,Z523⟩,⟨Z1509,(R Z4842 u78 78),Z1509,Z1509⟩,⟨(R u47 Z2403 47),(R (R Z5332 u90 90) u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3331,(R (R Z6532 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z757 u111 111),(R Z4346 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1808,(R Z4938 u90 90),Z1808,Z1808⟩,⟨Z2683,(R Z5490 u91 91),Z2683,Z2683⟩,⟨Z3568,(R Z6844 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3862,(R (R Z7162 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1093,(R Z4629 u109 109),Z1093,Z1093⟩,⟨(R Z2025 u111 111),(R (R Z5077 u86 86) u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2835 117),Z5799,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z330,(R Z4089 u109 109),Z7568,Z330⟩,⟨Z1313,(R (R Z4763 u78 78) u86 86),Z1313,Z1313⟩,⟨(R u47 Z2194 47),(R Z5210 u91 91),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z6130,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),Z4230,(R (R Z7786 u64 64) u128 128),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u63 Z1573 63),(R Z4871 u78 78),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2491,(R (R Z5382 u90 90) u109 109),Z2491,Z2491⟩,⟨Z3384,(R (R Z6652 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z877,(R Z4390 u109 109),Z877,Z877⟩,⟨(R u68 Z1851 68),(R Z4963 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2707,(R Z5551 u109 109),Z2707,Z2707⟩,⟨Z3613,(R Z6897 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R (R Z7277 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1155,Z4664,Z1155,Z1155⟩,⟨Z2058,(R Z5106 u86 86),Z2058,Z2058⟩,⟨Z2897,(R Z5833 u109 109),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4126 u86 86) u90 90),(R (R Z7622 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z4784 u78 78) u90 90) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2239,Z5247,Z2239,Z2239⟩,⟨(R Z3074 u64 64),Z6272,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z637,(R Z4280 u90 90),(R (R (R Z7845 u46 46) u64 64) u128 128),Z637⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z4890 u78 78),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2583,(R Z5404 u90 90),Z2583,Z2583⟩,⟨Z3441,(R (R Z6730 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨Z956,Z4478,Z956,Z956⟩,⟨(R u117 Z1909 117),Z4997,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z5656,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,Z6973,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,Z7066,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z4526,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1964,(R Z5030 u109 109),Z1964,Z1964⟩,⟨(R u53 Z2754 53),Z5695,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z236,(R Z4016 u78 78),(R (R Z7387 u64 64) u128 128),Z236⟩,⟨Z1195,Z4714,Z1195,Z1195⟩,⟨(R u57 Z2097 57),(R Z5146 u86 86),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2931 121),Z5974,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,(R Z4164 u86 86),(R (R Z7677 u64 64) u128 128),Z461⟩,⟨Z1485,(R (R Z4811 u78 78) u91 91),Z1485,Z1485⟩,⟨Z2285,Z5303,Z2285,Z2285⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z6458,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u47 Z721 47),(R Z4305 u90 90),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1765,(R Z4922 u91 91),Z1765,Z1765⟩,⟨Z2660,(R Z5457 u91 91),Z2660,Z2660⟩,⟨Z3533,Z6809,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,Z7126,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4604,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1986 47),Z5052,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z2805 u86 86),Z5736,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z306,Z4053,Z7520,Z306⟩,⟨(R u57 Z1248 57),(R Z4748 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2178 106),(R Z5181 u86 86),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2948 57),Z6054,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z541,(R Z4194 u91 91),(R (R Z7747 u64 64) u128 128),Z541⟩,⟨Z1519,(R Z4846 u78 78),Z1519,Z1519⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z5338 u90 90),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,⟨Z3351,Z6582,Z3351,Z3351⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4354 u91 91),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1818,(R Z4945 u90 90),Z1818,Z1818⟩,⟨Z2693,Z5521,Z2693,Z2693⟩,⟨Z3577,(R (R Z6855 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3874,Z7202,(R u4 Z157 4)⟩,⟨Z1100,(R Z4637 u109 109),Z1100,Z1100⟩,⟨(R Z2029 u111 111),(R (R Z5082 u86 86) u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2848 117),(R Z5817 u109 109),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4095,(R (R Z7577 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1358,(R (R Z4768 u78 78) u90 90),Z1358,Z1358⟩,⟨Z2204,(R Z5215 u91 91),Z2204,Z2204⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6150,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u68 Z586 68),Z4242,(R (R Z7802 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 Z1587 96),(R (R Z4876 u78 78) u109 109),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z5390 u90 90) u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3390,(R (R Z6670 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4396,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1859 68),Z4970,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2714,(R Z5561 u109 109),Z2714,Z2714⟩,⟨Z3641,(R (R Z6916 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3976 u78 78),(R (R Z7292 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1162,Z4673,Z1162,Z1162⟩,⟨Z2062,(R Z5111 u86 86),Z2062,Z2062⟩,⟨(R Z2907 u128 128),Z5840,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4130 u86 86) u91 91),Z7635,Z387⟩,⟨(R u96 Z1439 96),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,Z5254,Z2248,Z2248⟩,⟨Z3088,Z6358,Z3088,Z3088⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4284 u90 90) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R Z4898 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z5409 u90 90),Z2605,Z2605⟩,⟨Z3451,Z6746,Z3451,Z3451⟩⟩,⟨⟨(R Z968 u91 91),Z4486,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1931,Z5003,Z1931,Z1931⟩,⟨(R u117 Z2737 117),(R Z5672 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3729,(R Z6988 u46 46),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R Z7005 u46 46),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z4497,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),Z5008,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2742 117),(R Z5680 u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z3985 u78 78) u90 90),(R (R Z7331 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1176,Z4682,Z1176,Z1176⟩,⟨Z2070,(R (R Z5130 u86 86) u109 109),Z2070,Z2070⟩,⟨(R u57 Z2914 57),Z5847,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4143 u86 86),Z7650,(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R (R Z4796 u78 78) u90 90),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u106 Z2270 106),Z5281,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3100 u128 128),(R (R Z6400 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z669,(R Z4290 u90 90),Z669,Z669⟩,⟨Z1712,(R Z4909 u86 86),Z1712,Z1712⟩,⟨Z2611,(R Z5424 u91 91),Z2611,Z2611⟩,⟨Z3491,(R (R Z6763 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,Z7093,(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z4540,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1969,Z5036,Z1969,Z1969⟩,⟨(R u53 Z2759 53),Z5720,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z250,(R Z4023 u78 78),Z7492,Z250⟩,⟨(R Z1208 u32 32),(R (R Z4735 u78 78) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5165 u86 86) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),Z6002,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4172 u86 86),(R Z7693 u46 46),Z493⟩,⟨Z1498,(R Z4819 u78 78),Z1498,Z1498⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5319 u90 90) u91 91) u109 109),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3206 u128 128),(R (R Z6490 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z732 80),(R Z4326 u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1794,(R Z4929 u109 109),Z1794,Z1794⟩,⟨Z2667,(R Z5478 u91 91),Z2667,Z2667⟩,⟨Z3545,Z6827,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3839,(R Z7141 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1077,Z4614,Z1077,Z1077⟩,⟨Z2007,(R Z5061 u86 86),Z2007,Z2007⟩,⟨(R u53 Z2810 53),(R Z5790 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z317,Z4066,(R (R Z7530 u64 64) u128 128),Z317⟩,⟨Z1300,(R (R Z4754 u78 78) u86 86),Z1300,Z1300⟩,⟨(R u106 Z2184 106),(R Z5194 u90 90),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2973 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4210,(R (R Z7762 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1564,(R Z4854 u78 78),Z1564,Z1564⟩,⟨(R u63 (R u47 Z2417 47) 63),(R Z5357 u90 90),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,⟨Z3359,(R (R Z6626 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),Z4373,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1831 4),(R Z4954 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z5528,Z2699,Z2699⟩,⟨Z3589,(R (R Z6873 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R (R Z7237 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1131,Z4650,Z1131,Z1131⟩,⟨Z2041,(R (R Z5090 u86 86) u91 91),Z2041,Z2041⟩,⟨(R Z2880 u64 64),(R Z5824 u109 109),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4103,Z7588,(R u4 Z353 4)⟩,⟨Z1394,(R Z4775 u78 78),Z1394,Z1394⟩,⟨Z2224,(R Z5220 u91 91),Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z6206,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z599,(R Z4257 u90 90),(R (R Z7822 u64 64) u128 128),Z599⟩,⟨(R u96 Z1637 96),(R (R Z4881 u78 78) u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5395 u90 90) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3418,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨Z917,Z4404,Z917,Z917⟩,⟨Z1871,Z4976,Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z5567,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3651,(R (R Z6931 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R (R Z7026 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z4505,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5022,Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z5684 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z3989 u78 78) u91 91),(R (R Z7352 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1180,Z4693,Z1180,Z1180⟩,⟨Z2077,(R Z5135 u86 86),Z2077,Z2077⟩,⟨(R u57 Z2921 57),Z5855,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4155 u86 86),Z7661,(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R (R Z4802 u78 78) u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2274,(R Z5288 u109 109),Z2274,Z2274⟩,⟨(R Z3104 u128 128),Z6422,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4294 u90 90),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u106 Z1740 106),(R Z4914 u86 86),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2635,(R Z5443 u91 91),Z2635,Z2635⟩,⟨Z3501,Z6777,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3808,Z7099,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4590 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1973,Z5040,Z1973,Z1973⟩,⟨(R u53 Z2763 53),(R Z5726 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4029 u78 78),Z7510,(R (R Z279 u78 78) u86 86)⟩,⟨Z1218,(R Z4740 u78 78),Z1218,Z1218⟩,⟨(R u106 Z2164 106),(R (R Z5169 u86 86) u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2940 121),Z6022,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z517,(R Z4178 u86 86),(R (R Z7722 u64 64) u128 128),Z517⟩,⟨Z1506,(R Z4824 u78 78),Z1506,Z1506⟩,⟨(R u106 Z2391 106),(R (R Z5325 u90 90) u91 91),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z6526,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u80 Z737 80),(R (R Z4340 u91 91) u109 109),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1802,Z4934,Z1802,Z1802⟩,⟨Z2677,(R (R Z5485 u91 91) u109 109),Z2677,Z2677⟩,⟨Z3550,(R (R Z6838 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3859,(R Z7148 u46 46),(R u4 Z145 4)⟩,⟨Z1088,(R Z4625 u109 109),Z1088,Z1088⟩,⟨Z2016,(R (R (R Z5073 u86 86) u90 90) u91 91),Z2016,Z2016⟩,⟨(R u63 (R u53 Z2820 53) 63),Z5796,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨Z327,Z4086,(R (R (R Z7563 u46 46) u64 64) u128 128),Z327⟩,⟨Z1310,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1310,Z1310⟩,⟨(R u106 Z2188 106),(R Z5204 u90 90),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6118,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4225,(R Z7772 u46 46),(R u4 Z561 4)⟩,⟨Z1570,(R (R Z4868 u78 78) u109 109),Z1570,Z1570⟩,⟨Z2454,(R Z5368 u90 90),Z2454,Z2454⟩,⟨Z3376,(R Z6638 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),Z4386,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1837 4),(R Z4959 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,Z5535,Z2704,Z2704⟩,⟨Z3595,(R (R Z6883 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R (R Z7256 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1146,Z4656,Z1146,Z1146⟩,⟨Z2047,(R (R Z5100 u86 86) u91 91),Z2047,Z2047⟩,⟨Z2891,(R Z5829 u109 109),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z367 68),Z4111,(R Z7601 u46 46),(R u68 Z367 68)⟩,⟨Z1403,(R Z4780 u78 78),Z1403,Z1403⟩,⟨(R Z2236 u111 111),Z5229,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3052,(R (R Z6232 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z615,(R Z4268 u90 90),(R (R Z7836 u64 64) u128 128),Z615⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z4886 u78 78),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2576,(R Z5400 u90 90),Z2576,Z2576⟩,⟨Z3427,Z6718,Z3427,Z3427⟩⟩,⟨⟨Z941,Z4413,Z941,Z941⟩,⟨(R u117 Z1900 117),(R Z4994 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2726 53),Z5582,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3689,(R Z6967 u46 46),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7044,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4521 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5026,Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z5690,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4004 u78 78),(R (R Z7369 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1186,Z4702,Z1186,Z1186⟩,⟨Z2082,(R Z5141 u86 86),Z2082,Z2082⟩,⟨(R u57 Z2928 57),Z5954,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z436,(R (R Z4160 u86 86) u109 109),(R (R Z7672 u64 64) u128 128),Z436⟩,⟨Z1479,(R (R Z4807 u78 78) u91 91),Z1479,Z1479⟩,⟨(R u106 Z2280 106),Z5295,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4301 u90 90),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u106 Z1749 106),(R Z4918 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2648,(R Z5449 u91 91),Z2648,Z2648⟩,⟨Z3527,Z6798,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),Z4596,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z5048,Z1977,Z1977⟩,⟨(R u117 Z2784 117),Z5732,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z302,(R Z4037 u78 78),Z7514,Z302⟩,⟨Z1235,(R Z4745 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2175 106),(R Z5174 u86 86),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2945 121),Z6034,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z526,(R Z4189 u90 90),Z7735,Z526⟩,⟨Z1510,(R Z4843 u78 78),Z1510,Z1510⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z5333 u90 90),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3335,(R (R Z6566 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4348 u91 91),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1813,(R Z4941 u90 90),Z1813,Z1813⟩,⟨Z2690,(R Z5491 u91 91),Z2690,Z2690⟩,⟨Z3570,(R (R Z6847 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨Z1097,(R Z4630 u109 109),Z1097,Z1097⟩,⟨Z2026,(R (R Z5079 u86 86) u90 90),Z2026,Z2026⟩,⟨(R u117 Z2836 117),Z5800,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z332,(R Z4090 u109 109),Z7569,Z332⟩,⟨Z1346,(R (R Z4764 u78 78) u86 86),Z1346,Z1346⟩,⟨(R u47 Z2196 47),(R Z5211 u91 91),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3001 57),Z6134,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4233,(R (R Z7790 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R Z1574 u32 32),(R Z4872 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u80 Z2493 80),(R Z5383 u90 90),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3385,(R Z6658 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z879,(R Z4392 u109 109),Z879,Z879⟩,⟨(R u68 Z1853 68),(R Z4964 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2709,Z5552,Z2709,Z2709⟩,⟨Z3620,(R (R Z6900 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3943 u109 109),(R (R Z7282 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1156,Z4665,Z1156,Z1156⟩,⟨Z2059,(R (R Z5107 u86 86) u109 109),Z2059,Z2059⟩,⟨Z2901,(R Z5835 u109 109),Z2901,Z2901⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z4127 u86 86) u90 90),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u80 (R u68 Z377 68) 80)⟩,⟨(R Z1419 u32 32),(R (R Z4785 u78 78) u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2240 u111 111),(R Z5250 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3075 u64 64),Z6274,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z639,(R (R Z4281 u90 90) u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),Z639⟩,⟨Z1659,(R Z4891 u78 78),Z1659,Z1659⟩,⟨Z2585,(R Z5405 u90 90),Z2585,Z2585⟩,⟨Z3443,Z6734,Z3443,Z3443⟩⟩,⟨⟨(R Z964 u91 91),(R Z4481 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),Z4998,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z5657,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3725,Z6976,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R (R Z7067 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4528,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,(R Z5031 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2755 53),Z5698,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z242,(R (R Z4017 u78 78) u109 109),(R (R Z7391 u64 64) u128 128),Z242⟩,⟨Z1198,Z4721,Z1198,Z1198⟩,⟨(R u57 Z2100 57),(R (R Z5157 u86 86) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z5978,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4165 u86 86),(R (R Z7681 u64 64) u128 128),(R Z462 u42 42)⟩,⟨Z1487,(R Z4814 u78 78),Z1487,Z1487⟩,⟨Z2287,Z5305,Z2287,Z2287⟩,⟨(R (R Z3183 u46 46) u61 61),Z6466,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z722,(R Z4306 u90 90),Z722,Z722⟩,⟨Z1782,Z4923,Z1782,Z1782⟩,⟨Z2661,(R Z5460 u91 91),Z2661,Z2661⟩,⟨Z3534,Z6810,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3832,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z4606,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1988 47),Z5054,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨Z2806,Z5739,Z2806,Z2806⟩⟩,⟨⟨Z310,Z4054,(R (R Z7521 u64 64) u128 128),Z310⟩,⟨(R u121 Z1279 121),(R Z4749 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),(R Z5184 u86 86),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),Z6058,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4196 u91 91),(R Z7750 u46 46),(R Z543 u91 91)⟩,⟨Z1520,(R Z4850 u78 78),Z1520,Z1520⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z5352 u90 90),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,⟨Z3352,(R Z6586 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4358 u91 91),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u4 Z1822 4),(R Z4948 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z5523,Z2694,Z2694⟩,⟨Z3579,Z6857,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,Z7203,(R u4 Z158 4)⟩,⟨Z1101,(R Z4638 u109 109),Z1101,Z1101⟩,⟨Z2030,(R (R Z5084 u86 86) u90 90),Z2030,Z2030⟩,⟨(R Z2857 u127 127),(R Z5819 u109 109),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u4 Z340 4),Z4097,Z7579,(R u4 Z340 4)⟩,⟨Z1363,(R (R Z4769 u78 78) u91 91),Z1363,Z1363⟩,⟨(R u47 Z2207 47),(R Z5216 u91 91),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6154 u46 46),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u68 Z587 68),Z4245,(R (R Z7807 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1593,(R (R Z4877 u78 78) u109 109),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5391 u90 90) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R (R Z6672 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z913 u86 86),Z4397,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1860 68),(R Z4971 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,(R Z5562 u109 109),Z2715,Z2715⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3977 u78 78) u86 86),Z7310,(R u68 Z174 68)⟩,⟨Z1165,Z4674,Z1165,Z1165⟩,⟨Z2064,(R Z5112 u86 86),Z2064,Z2064⟩,⟨Z2908,Z5841,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R Z4133 u86 86),(R Z7639 u46 46),(R u1 Z389 1)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z4792 u78 78) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R Z2264 u42 42),(R Z5260 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3092,Z6362,Z3092,Z3092⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4285 u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1692 65),(R Z4901 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z5412 u90 90),Z2607,Z2607⟩,⟨Z3452,(R (R Z6747 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z969 u91 91),Z4489,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R Z5004 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z5673,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3730,(R (R Z6991 u64 64) u128 128),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R (R Z7008 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z4498,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),Z5009,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2743 117),(R Z5681 u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z3986 u78 78) u90 90),(R Z7339 u46 46),(R u65 Z206 65)⟩,⟨Z1177,Z4683,Z1177,Z1177⟩,⟨Z2072,(R Z5131 u86 86),Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z5848,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u86 86),(R (R Z7651 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R (R Z4797 u78 78) u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2271 106),Z5283,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3101 u128 128),Z6402,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4291 u90 90),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1724,(R Z4910 u86 86),Z1724,Z1724⟩,⟨Z2613,(R Z5425 u91 91),Z2613,Z2613⟩,⟨Z3495,Z6767,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R (R Z7094 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z4542,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1970,Z5037,Z1970,Z1970⟩,⟨(R u53 Z2760 53),Z5721,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,(R Z4024 u78 78),(R (R Z7500 u64 64) u128 128),Z251⟩,⟨(R u96 Z1213 96),(R (R Z4736 u78 78) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2123 121),(R (R Z5166 u86 86) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z6006,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z512,(R Z4173 u86 86),(R (R Z7696 u64 64) u128 128),Z512⟩,⟨Z1499,(R Z4820 u78 78),Z1499,Z1499⟩,⟨(R u106 Z2385 106),(R (R Z5320 u90 90) u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3207 u128 128),(R (R Z6492 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z733 80),(R Z4328 u91 91),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1796,Z4930,Z1796,Z1796⟩,⟨Z2668,(R (R Z5481 u91 91) u109 109),Z2668,Z2668⟩,⟨Z3546,(R (R Z6828 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,Z7143,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1079,(R Z4621 u109 109),Z1079,Z1079⟩,⟨Z2009,(R (R Z5065 u86 86) u109 109),Z2009,Z2009⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z5792 u109 109),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z321,Z4073,(R (R Z7538 u64 64) u128 128),Z321⟩,⟨Z1302,(R (R Z4756 u78 78) u86 86),Z1302,Z1302⟩,⟨(R u106 Z2185 106),(R (R Z5200 u90 90) u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2974 121),Z6102,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4218,(R Z7764 u46 46),(R u4 Z554 4)⟩,⟨(R u63 Z1566 63),(R Z4855 u78 78),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z5359 u90 90),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3372,(R (R Z6628 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z4955 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,Z5529,Z2700,Z2700⟩,⟨Z3591,(R Z6874 u46 46),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R (R Z7247 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1134,Z4652,Z1134,Z1134⟩,⟨Z2042,(R (R Z5093 u86 86) u91 91),Z2042,Z2042⟩,⟨(R Z2881 u64 64),(R Z5825 u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4106,(R Z7593 u46 46),(R u68 Z361 68)⟩,⟨Z1396,(R (R Z4776 u78 78) u109 109),Z1396,Z1396⟩,⟨Z2225,Z5226,Z2225,Z2225⟩,⟨(R u121 Z3027 121),Z6214,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z602,(R Z4258 u90 90),(R (R Z7826 u64 64) u128 128),Z602⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z4883 u78 78),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5397 u90 90),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3422,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z935,Z4405,Z935,Z935⟩,⟨(R u53 Z1874 53),Z4977,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),Z5568,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3674,Z6946,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R (R Z7030 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z4506,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z5023,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z5687,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3993 u78 78),(R Z7358 u46 46),(R u65 Z213 65)⟩,⟨Z1181,Z4697,Z1181,Z1181⟩,⟨Z2078,(R Z5136 u86 86),Z2078,Z2078⟩,⟨(R u57 Z2922 57),Z5860,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4156 u86 86),(R Z7663 u46 46),(R u65 Z428 65)⟩,⟨Z1475,(R (R Z4804 u78 78) u91 91),Z1475,Z1475⟩,⟨Z2276,(R Z5289 u109 109),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6426,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z705,(R Z4296 u90 90),Z705,Z705⟩,⟨(R u106 Z1743 106),(R Z4915 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,(R (R Z5446 u91 91) u109 109),Z2639,Z2639⟩,⟨Z3503,(R (R Z6778 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R Z7103 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1030 53),(R Z4591 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1974,Z5042,Z1974,Z1974⟩,⟨(R u117 Z2780 117),(R Z5728 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4032 u78 78),(R (R Z7511 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u96 Z1226 96),(R Z4742 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2167 106),(R (R Z5170 u86 86) u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2942 121),(R (R Z6026 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z518,(R Z4179 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),Z518⟩,⟨Z1507,(R Z4838 u78 78),Z1507,Z1507⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5328 u90 90),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6529 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u80 Z739 80),(R Z4342 u91 91),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1803,Z4935,Z1803,Z1803⟩,⟨Z2678,(R (R Z5486 u91 91) u109 109),Z2678,Z2678⟩,⟨Z3563,Z6839,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3860,Z7150,(R u4 Z146 4)⟩,⟨Z1090,(R Z4626 u109 109),Z1090,Z1090⟩,⟨Z2022,(R (R Z5074 u86 86) u90 90),Z2022,Z2022⟩,⟨(R u63 (R u53 Z2821 53) 63),Z5797,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z328,Z4087,(R (R Z7566 u64 64) u128 128),Z328⟩,⟨Z1311,(R (R Z4761 u78 78) u86 86),Z1311,Z1311⟩,⟨Z2189,(R Z5205 u90 90),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6122,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4226,(R (R Z7775 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R u63 Z1571 63),(R Z4869 u78 78),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u47 Z2459 47),(R Z5369 u90 90),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3378,Z6646,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),Z4388,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R Z4960 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,Z5538,Z2705,Z2705⟩,⟨Z3596,Z6888,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R Z7261 u46 46),(R u68 Z167 68)⟩,⟨Z1151,Z4658,Z1151,Z1151⟩,⟨Z2052,(R Z5103 u86 86),Z2052,Z2052⟩,⟨Z2892,(R Z5830 u109 109),Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4122 u86 86),(R (R Z7604 u64 64) u128 128),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1404,(R Z4781 u78 78),Z1404,Z1404⟩,⟨(R Z2237 u111 111),Z5232,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,Z6266,Z3072,Z3072⟩⟩,⟨⟨Z620,(R Z4270 u90 90),(R (R (R Z7839 u46 46) u64 64) u128 128),Z620⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z4887 u78 78),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2581,(R Z5401 u90 90),Z2581,Z2581⟩,⟨Z3428,Z6722,Z3428,Z3428⟩⟩,⟨⟨Z944,Z4414,Z944,Z944⟩,⟨(R u117 Z1903 117),Z4995,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z5584,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R (R Z6970 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R (R Z7052 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z4522 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5027,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z5693,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z225,(R Z4005 u78 78),(R Z7373 u46 46),Z225⟩,⟨Z1189,Z4704,Z1189,Z1189⟩,⟨Z2083,(R Z5143 u86 86),Z2083,Z2083⟩,⟨(R (R u57 Z2929 57) u61 61),Z5958,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z440,(R Z4161 u86 86),(R Z7674 u46 46),Z440⟩,⟨Z1481,(R (R Z4809 u78 78) u91 91),Z1481,Z1481⟩,⟨(R u106 Z2282 106),Z5296,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z719,(R Z4302 u90 90),Z719,Z719⟩,⟨(R u106 Z1755 106),(R Z4919 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2649,(R Z5450 u91 91),Z2649,Z2649⟩,⟨Z3530,(R Z6802 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,Z7119,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),Z4598,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u47 Z1982 47),Z5049,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2785 117),Z5734,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z303,(R Z4038 u78 78),Z7516,Z303⟩,⟨(R u57 Z1239 57),(R Z4746 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2176 106),(R Z5175 u86 86),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2946,Z6046,Z2946,Z2946⟩⟩,⟨⟨Z532,(R Z4190 u90 90),Z7739,Z532⟩,⟨Z1517,(R Z4844 u78 78),Z1517,Z1517⟩,⟨(R u47 Z2406 47),(R Z5334 u90 90),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3337,(R (R Z6568 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4350 u91 91),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1814,(R Z4943 u90 90),Z1814,Z1814⟩,⟨Z2691,(R Z5492 u91 91),Z2691,Z2691⟩,⟨Z3574,(R Z6852 u46 46),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R (R Z7172 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1098,(R Z4633 u109 109),Z1098,Z1098⟩,⟨(R Z2027 u111 111),(R (R (R Z5080 u86 86) u90 90) u109 109),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),Z5803,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z333,(R Z4092 u109 109),(R Z7574 u46 46),Z333⟩,⟨Z1347,(R (R Z4765 u78 78) u86 86),Z1347,Z1347⟩,⟨Z2198,(R Z5213 u91 91),Z2198,Z2198⟩,⟨(R u57 Z3002 57),Z6142,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4234,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 Z1581 96),(R Z4873 u78 78),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u80 Z2495 80),(R Z5385 u90 90),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3386,Z6666,Z3386,Z3386⟩⟩,⟨⟨Z882,Z4393,Z882,Z882⟩,⟨(R u68 Z1854 68),Z4967,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2710,Z5556,Z2710,Z2710⟩,⟨Z3633,Z6903,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3947,(R (R Z7286 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1158,Z4666,Z1158,Z1158⟩,⟨Z2060,(R Z5108 u86 86),Z2060,Z2060⟩,⟨Z2904,Z5838,Z2904,Z2904⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R Z4128 u86 86) u90 90),(R (R Z7632 u64 64) u128 128),(R u80 (R u68 Z378 68) 80)⟩,⟨(R Z1420 u32 32),(R (R Z4788 u78 78) u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2241 u111 111),Z5251,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3086,Z6276,Z3086,Z3086⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4282 u90 90) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R Z4894 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z5406 u90 90),Z2598,Z2598⟩,⟨Z3445,Z6736,Z3445,Z3445⟩⟩,⟨⟨Z966,(R Z4482 u109 109),Z966,Z966⟩,⟨Z1924,Z4999,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z5659,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3726,(R Z6978 u46 46),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,Z7085,(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4530,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1966,(R Z5032 u109 109),Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R Z5717 u109 109),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z243,(R (R Z4018 u78 78) u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),Z243⟩,⟨(R Z1203 u32 32),Z4722,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2102 57),(R Z5158 u86 86),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),Z5982,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4166 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1495,(R Z4815 u78 78),Z1495,Z1495⟩,⟨Z2293,Z5308,Z2293,Z2293⟩,⟨Z3203,Z6470,Z3203,Z3203⟩⟩,⟨⟨(R u47 Z723 47),(R Z4308 u90 90),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1787,Z4925,Z1787,Z1787⟩,⟨Z2663,(R (R Z5473 u91 91) u109 109),Z2663,Z2663⟩,⟨Z3538,Z6818,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3833,Z7128,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z4609,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R (R Z5057 u86 86) u90 90),Z1990,Z1990⟩,⟨(R u53 Z2807 53),Z5743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z311,(R Z4058 u90 90),Z7522,Z311⟩,⟨(R u121 Z1280 121),(R (R Z4751 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2181 106),(R Z5185 u86 86),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2951 57),(R Z6086 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4198,(R (R Z7753 u64 64) u128 128),(R Z544 u91 91)⟩,⟨(R u96 Z1530 96),(R (R Z4851 u78 78) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2412 47),(R Z5354 u90 90),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3353,(R (R Z6597 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4360 u91 91),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u4 Z1825 4),(R Z4949 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R Z5524 u109 109),Z2695,Z2695⟩,⟨Z3583,(R Z6859 u46 46),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3876,Z7205,(R u68 Z159 68)⟩,⟨Z1102,(R Z4641 u109 109),Z1102,Z1102⟩,⟨Z2032,(R (R Z5085 u86 86) u90 90),Z2032,Z2032⟩,⟨Z2859,(R Z5820 u109 109),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),Z4098,(R Z7584 u46 46),(R u4 Z341 4)⟩,⟨Z1364,(R Z4770 u78 78),Z1364,Z1364⟩,⟨Z2217,(R Z5217 u91 91),Z2217,Z2217⟩,⟨(R u63 (R u57 Z3012 57) 63),Z6162,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),Z4246,(R (R Z7811 u64 64) u128 128),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u96 Z1633 96),(R (R Z4878 u78 78) u109 109),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5392 u90 90) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,Z6682,Z3413,Z3413⟩⟩,⟨⟨(R Z914 u90 90),Z4398,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1862 68),Z4972,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2716,(R Z5563 u109 109),Z2716,Z2716⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z3978 u78 78) u86 86),(R Z7316 u46 46),(R u1 Z176 1)⟩,⟨Z1169,Z4677,Z1169,Z1169⟩,⟨Z2065,(R Z5113 u86 86),Z2065,Z2065⟩,⟨(R Z2909 u128 128),Z5843,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4134 u86 86),Z7641,(R u1 Z392 1)⟩,⟨Z1447,(R (R Z4793 u78 78) u90 90),Z1447,Z1447⟩,⟨(R Z2266 u42 42),Z5261,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3094,Z6366,Z3094,Z3094⟩⟩,⟨⟨Z657,(R Z4286 u90 90),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z4905 u86 86) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z5413 u90 90),Z2608,Z2608⟩,⟨Z3454,Z6751,Z3454,Z3454⟩⟩,⟨⟨Z970,Z4490,Z970,Z970⟩,⟨(R Z1945 u46 46),Z5005,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2739 117),Z5674,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3732,Z6992,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34987 ok34987)
