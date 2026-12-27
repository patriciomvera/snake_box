import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s24859 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138550948642874) (lf 90117) (lf 90117)) (node (lf 99517145063587) (lf 1044959919260631078) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466157489772093574) (lf 8560226083593100328986) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175194319)) (node (node (lf 1812045835) (lf 8855274924974350483510) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292621) (lf 140753059471464) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 8560118003799113007142) (lf 114912858300559) (lf 114912858300559)) (lf 1153061709118554302)) (node (node (lf 12013723795) (lf 15436906598) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 1153009475066789902) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558297154291458074) (lf 936849883871707192) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3522875)) (node (node (lf 14698373275) (lf 1022435872601735188) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1153024868632461332) (lf 1564735) (lf 1564735)) (lf 135805189808295) (lf 102265185689658))) (node (node (node (lf 1597575) (lf 2064542) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 140754334122032) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012103) (lf 792721501656055840) (lf 15638012103) (lf 15638012103)) (lf 132506789224625)) (node (node (lf 9887797121270128132100) (lf 1026933977221021754) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 6125039685380314759180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396576851988690042896) (lf 7674692308155511570480) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326217)) (node (node (lf 10256777044238889312262) (lf 138553902006374) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 7674674275065304383502) (lf 105015642742935) (lf 105015642742935)) (node (lf 139103053766861) (lf 8560172060188781084734) (lf 139103053766861) (lf 139103053766861)) (lf 3342663)) (node (node (lf 10805747853) (lf 1044959918186889238) (lf 10805747853) (lf 10805747853)) (node (lf 1144019321196298398) (lf 7231844335302459260950) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1080992019110461640) (lf 1080958476085460999))) (node (node (node (lf 1105927) (lf 16912842796) (lf 1105927) (lf 1105927)) (node (lf 3825606697) (lf 140752723607612) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 7674701306558673305632) (lf 14698537163) (lf 14698537163)) (lf 1126035161941164210)) (node (node (lf 927828394254614662) (lf 15302492236) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132503030833321) (lf 7231952416195958210572) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 8560172052492199690288) (lf 14430134467) (lf 14430134467)) (lf 3326229)) (node (node (lf 5972893719) (lf 1022431474018287628) (lf 5972893719) (lf 5972893719)) (node (lf 833265998702641304) (lf 1153042460416114702) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248788689) (lf 8560226107782356140102) (lf 17248788689) (lf 17248788689)) (lf 3490139)) (node (node (lf 88521357615255) (lf 1022408385615937568) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 7674674279463350894614) (lf 4765294659) (lf 4765294659)) (lf 1958091) (lf 13825531982))) (node (node (node (lf 1187975) (lf 13691682892) (lf 1187975) (lf 1187975)) (node (lf 483371) (lf 124807858077766) (lf 483371) (lf 483371)) (node (lf 114912724033677) (lf 140748226543648) (lf 114912724033677) (lf 114912724033677)) (lf 1153060609606779068)) (node (node (lf 10805715085) (lf 16913121358) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 5903624714399380570126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1153049059767681072) (lf 118211661586583) (lf 118211661586583)) (lf 3178789)) (node (node (lf 14564139161) (lf 1022431474152505358) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 7231862348601457147924) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 1153049061915164752) (lf 1859747) (lf 1859747)) (lf 3482023)) (node (node (lf 10805829785) (lf 1022420480512458788) (lf 10805829785) (lf 10805829785)) (node (lf 1026932878448541828) (lf 140747555454998) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15906676941) (lf 126459139104870)))) (node (node (node (node (lf 155655) (lf 125358017069132) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 1130506872374657072) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 6789149504627947126816) (lf 5436416071) (lf 5436416071)) (lf 1974385)) (node (node (lf 11476770955) (lf 119858981978166) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 1152999579327774732) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532684431) (lf 8560181054193896308774) (lf 131405532684431) (lf 131405532684431)) (lf 17249067249)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396149973103861782) (lf 1153012773601722382) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 121510733439131) (lf 140749837156408) (lf 121510733439131) (lf 121510733439131)) (lf 3522881)) (node (node (lf 120409073901723) (lf 1022401787874983958) (lf 120409073901723) (lf 120409073901723)) (node (lf 516151) (lf 891794096388620308) (lf 516151) (lf 516151)) (lf 9076870067985174806694) (lf 117658348478550))) (node (node (node (lf 1335443) (lf 1144034162723766362) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 1022431476971077688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 7010591498306157215776) (lf 14564335817) (lf 14564335817)) (lf 8892402629997261095088)) (node (node (lf 11611021453) (lf 126456320278586) (lf 11611021453) (lf 11611021453)) (node (lf 4228259879) (lf 7674566187574735667212) (lf 4228259879) (lf 4228259879)) (node (lf 14027448525) (lf 1153024870511509552) (lf 14027448525) (lf 14027448525)) (lf 3260685)) (node (node (lf 100615985488019) (lf 1022398488668962828) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8117423154432903200782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072797) (lf 990896377935134782) (lf 2072797) (lf 2072797)) (lf 3244369)) (node (node (lf 14832377997) (lf 1022413882771505178) (lf 14832377997) (lf 14832377997)) (node (lf 4228358193) (lf 1153009475603660822) (lf 4228358193) (lf 4228358193)) (lf 1080992019110232232) (lf 119858848129114))) (node (node (node (lf 581639) (lf 837769598329110582) (lf 581639) (lf 581639)) (node (lf 11879653543) (lf 1130524465500487742) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 7674728328156437577760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577781975)) (node (node (lf 3288473615) (lf 139651667968076) (lf 3288473615) (lf 3288473615)) (node (lf 131953275011216) (lf 8117423153333391573004) (lf 131953275011216) (lf 131953275011216)) (node (lf 981902380672499858) (lf 891809489551409200) (lf 981902380672499858) (lf 981902380672499858)) (lf 3277079)) (node (node (lf 3825475609) (lf 1044959917515800588) (lf 3825475609) (lf 3825475609)) (node (lf 34638710399003) (lf 6789077440436839301140) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564335777) (lf 8560280150977884684358) (lf 14564335777) (lf 14564335777)) (lf 3244383)) (node (node (lf 105014166282391) (lf 1022421579755667488) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 1153022669743390742) (lf 13624729795) (lf 13624729795)) (lf 2056395) (lf 1867783))) (node (node (node (lf 1187973) (lf 14631207002) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 1022438075651555408) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 8560081973902582349860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 210015244632158)) (node (node (lf 14027071633) (lf 1135026966689955918) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 8559955861018387841038) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068054) (lf 1153024871048380472) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3309861)) (node (node (lf 1270046982567772170) (lf 1044959917650018318) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548349) (lf 7010555462912068419604) (lf 1548349) (lf 1548349)) (node (lf 1062977070778040516) (lf 1153049062720471132) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3187075)) (node (node (lf 1319065) (lf 1022431475628900388) (lf 1319065) (lf 1319065)) (node (lf 98530627489893313900199942) (lf 8560009910810986151962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15906480301) (lf 11544018988)))) (node (node (node (node (lf 286739) (lf 981897979068366926) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1022425978875985968) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 6789194540624220913696) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510795824)) (node (node (lf 13624270987) (lf 8855401025763917086774) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 7674512144379207122956) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416656526) (lf 6936804530807277813808) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3416479)) (node (node (lf 10268876947) (lf 139654083887216) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091735) (lf 7231916388498450808846) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224362949183415074970) (lf 1153029269363392572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260741)) (node (node (lf 12684894363) (lf 1022418280549646358) (lf 12684894363) (lf 12684894363)) (node (lf 8523341883) (lf 1153035863748902932) (lf 8523341883) (lf 8523341883)) (lf 7584161865) (lf 131951999639664))) (node (node (node (lf 106501) (lf 138554572521584) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 1044959920468590648) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 8117396142730743578656) (lf 5302231115) (lf 5302231115)) (lf 2023651)) (node (node (lf 9961593089371192508422) (lf 1035953271103864890) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11142328850567661961254) (lf 7010555458514021908492) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14027448465) (lf 8117423173124600873008) (lf 14027448465) (lf 14027448465)) (lf 3211535)) (node (node (lf 6715326495144419672198) (lf 1022408384273760268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 891790797853736974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 936856480941473860) (lf 69825364451407) (lf 69825364451407)) (lf 3178841)) (node (node (lf 14832607381) (lf 1022424877887946778) (lf 14832607381) (lf 14832607381)) (node (lf 4228259873) (lf 7010555464011580047382) (lf 4228259873) (lf 4228259873)) (lf 1630363545496010794) (lf 16912908423))) (node (node (node (lf 1630343) (lf 1080963978207559734) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 1022435875822960708) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140421) (lf 8117504229121800667168) (lf 51132727140421) (lf 51132727140421)) (lf 206715166064696)) (node (node (lf 5435957261) (lf 1035953272311824460) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8560172032700990390284) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 936845485825196080) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 10805780631) (lf 1022405085873045518) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814563866) (lf 6493947549655459119124) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120960776274080) (lf 1153049061244076102) (lf 120960776274080) (lf 120960776274080)) (lf 3457383)) (node (node (lf 105014032031887) (lf 1022435873407041568) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 8560181045397803286550) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 2064519))) (node (node (node (lf 1384593) (lf 17047126142) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 1022438076188426328) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 7674737337554715590692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1720444884026638398)) (node (node (lf 1543675923) (lf 15302574166) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 7305586271203111387150) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1153025970560024632) (lf 1777753) (lf 1777753)) (lf 3359023)) (node (node (lf 10671579283) (lf 1022405086275698708) (lf 10671579283) (lf 10671579283)) (node (lf 139100906021045) (lf 8117360107336654782484) (lf 139100906021045) (lf 139100906021045)) (lf 1062975421309026468) (lf 3383707)) (node (node (lf 11476967587) (lf 1022413883576811558) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 7305703371390492999706) (lf 118211393167559) (lf 118211393167559)) (lf 7584211023) (lf 102266662273082)))) (node (node (node (node (lf 1204357) (lf 14362591318) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1022438073504071728) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 7305703374689027883040) (lf 7047159881) (lf 7047159881)) (lf 141303419347177)) (node (node (lf 1155085) (lf 112162668904506) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1153002877862707212) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434573) (lf 828759094768107568) (lf 62127843434573) (lf 62127843434573)) (lf 3178761)) (node (node (lf 1237015) (lf 1035953273251348570) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 792711606051405838) (lf 135802102669463) (lf 135802102669463)) (node (lf 23354646618) (lf 1153042463503122492) (lf 23354646618) (lf 23354646618)) (lf 3211591)) (node (node (lf 14832328853) (lf 1022431474689376278) (lf 14832328853) (lf 14832328853)) (node (lf 140200551866527) (lf 1153049057888632852) (lf 140200551866527) (lf 140200551866527)) (lf 128108608659625) (lf 98967590330412))) (node (node (node (lf 1155205) (lf 112161729380396) (lf 1155205) (lf 1155205)) (node (lf 7046766631) (lf 1022425979681292348) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 7010609512704666730528) (lf 13758980291) (lf 13758980291)) (lf 2056371)) (node (node (lf 711647915559436422) (lf 8043708269816829296716) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7583703085) (lf 8117360102938608271372) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 7674728336952530599984) (lf 16174948553) (lf 16174948553)) (lf 3195157)) (node (node (lf 1253401) (lf 1022420478901846028) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 1153035863346249742) (lf 101717107974297) (lf 101717107974297)) (node (lf 1576329145188270158) (lf 1153042464039993412) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3342681)) (node (node (lf 990895282853200020) (lf 1022438072027676698) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3825606689) (lf 7969786155846221561878) (lf 3825606689) (lf 3825606689)) (lf 1941707) (lf 981886982408585274))) (node (node (node (lf 598033) (lf 125356809289786) (lf 598033) (lf 598033)) (node (lf 15637881001) (lf 140752723673156) (lf 15637881001) (lf 15637881001)) (node (lf 51132458639373) (lf 990879885260718112) (lf 51132458639373) (lf 51132458639373)) (lf 2056379)) (node (node (lf 9731956877) (lf 119860592590926) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 1153035863212032012) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 1153040263674527792) (lf 119311441748119) (lf 119311441748119)) (lf 3211553)) (node (node (lf 12416393365) (lf 1022418280012775438) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 7969714097152671875092) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153042465383121056) (lf 8560280156475442823248) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3457387)) (node (node (lf 855771900802187406) (lf 140752723378208) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907840311491) (lf 1153035863883120662) (lf 125907840311491) (lf 125907840311491)) (lf 16980517101) (lf 125358956388442))) (node (node (node (lf 1646761) (lf 131956697628784) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 124809334472796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232238784527) (lf 7231916401692590342182) (lf 52232238784527) (lf 52232238784527)) (lf 140204310388927)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (node (lf 828761849185206420) (lf 6493974567954688507918) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311374549144) (lf 7674737348549831868472) (lf 119311374549144) (lf 119311374549144)) (lf 3473719)) (node (node (lf 12550627475) (lf 1022420479438716948) (lf 12550627475) (lf 12550627475)) (node (lf 139100905971885) (lf 7010591491709087449108) (lf 139100905971885) (lf 139100905971885)) (lf 131407277777063) (lf 3506559)) (node (node (lf 8338730055520019054755) (lf 1022431475763118118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023109831) (lf 1153018271965249562) (lf 127008023109831) (lf 127008023109831)) (lf 8523735119) (lf 131953476223088))))) (node (node (node (node (node (lf 155653) (lf 1144016570537721914) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 140752723427366) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 1153035864151556122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718439)) (node (node (lf 1812062219) (lf 112162400469046) (lf 1812062219) (lf 1812062219)) (node (lf 103915460059301) (lf 5903597691702104670220) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 1153022670817132582) (lf 114912858267791) (lf 114912858267791)) (lf 1148555360443678910)) (node (node (lf 14161207443) (lf 16107995248) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 1153011674090078222) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955624935450) (lf 8560226100085774745656) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3350935)) (node (node (lf 120407194820755) (lf 1022438071625023508) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341815) (lf 8117423157731438084116) (lf 4228341815) (lf 4228341815)) (lf 9076870068535266394310) (lf 112160790339660))) (node (node (node (lf 1204363) (lf 981902377114878038) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 1022420481854636088) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399365) (lf 8560081971703559094304) (lf 14027399365) (lf 14027399365)) (lf 141303419117745)) (node (node (lf 9887797121270329483268) (lf 1135020368277913658) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 6493974566855176880140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901283135817486237712) (lf 7969840213335401267248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3178765)) (node (node (lf 100615985504407) (lf 138554573095024) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322647) (lf 828740403070435342) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980353243) (lf 8117459209618201296958) (lf 16980353243) (lf 16980353243)) (lf 3457359)) (node (node (lf 12684894357) (lf 1022405086678351898) (lf 12684894357) (lf 12684894357)) (node (lf 139650796044446) (lf 7674566193072293806102) (lf 139650796044446) (lf 139650796044446)) (lf 1080992019110461608) (lf 138550008930348))) (node (node (node (lf 122887) (lf 139649520484396) (lf 122887) (lf 122887)) (node (lf 7046832169) (lf 140754334220348) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 8117423164328507850784) (lf 13893197963) (lf 13893197963)) (lf 17114783975)) (node (node (lf 1187857) (lf 126457528238156) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 7674674273965792755724) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1153029268558086192) (lf 14430134419) (lf 14430134419)) (lf 3162391)) (node (node (lf 2214797333) (lf 1022435872064864268) (lf 2214797333) (lf 2214797333)) (node (lf 101717040758936) (lf 140747018584078) (lf 101717040758936) (lf 101717040758936)) (node (lf 14832771233) (lf 1153035867104346182) (lf 14832771233) (lf 14832771233)) (lf 3195229)) (node (node (lf 88521357615247) (lf 1022413883174158368) (lf 88521357615247) (lf 88521357615247)) (node (lf 13356277955) (lf 7969822184643240591382) (lf 13356277955) (lf 13356277955)) (lf 1958059) (lf 963883579015348302))) (node (node (node (lf 1253511) (lf 125358017249356) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 1044959921408114758) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 1153049058693939232) (lf 121510062301325) (lf 121510062301325)) (lf 9445872513899808129212)) (node (node (lf 11879456909) (lf 139651802185806) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 6493920524759159963662) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 7010609525898806263864) (lf 135804116066455) (lf 135804116066455)) (lf 3195173)) (node (node (lf 7969822190145161576596) (lf 1022435872199081998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 8560027921910960783380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 1153042465382170712) (lf 130307766132933) (lf 130307766132933)) (lf 3252619)) (node (node (lf 10805829777) (lf 1022421580024102948) (lf 10805829777) (lf 10805829777)) (node (lf 1026932878649892996) (lf 6493974574551758274586) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15906676909) (lf 126459139121254)))) (node (node (node (node (lf 548871) (lf 138552156602444) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 1022421580829409328) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 7231871362397781671968) (lf 5973286983) (lf 5973286983)) (lf 62129454063665)) (node (node (lf 13624254603) (lf 15302311990) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 5903624713299868942348) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 1153030367398641702) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17249050865)) (node (node (lf 1220629) (lf 16913317990) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 6789194530728616263694) (lf 105015777091763) (lf 105015777091763)) (node (lf 1126020867820241098) (lf 1153049060304551992) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3547567)) (node (node (lf 8043618172539877081226) (lf 1022405086409916438) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523341879) (lf 1153030366190682132) (lf 8523341879) (lf 8523341879)) (lf 1908841) (lf 119857371365381))) (node (node (node (lf 1597587) (lf 126459139309670) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1022435875017654328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 7231952427191074488352) (lf 15638077641) (lf 15638077641)) (lf 9445818464107209818288)) (node (node (lf 13758734477) (lf 16912957498) (lf 13758734477) (lf 13758734477)) (node (lf 3288653839) (lf 8560009903114404757516) (lf 3288653839) (lf 3288653839)) (node (lf 132505178595533) (lf 7305766433879904206896) (lf 132505178595533) (lf 132505178595533)) (lf 3293453)) (node (node (lf 118208171532435) (lf 1022399588180606988) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1153025967741452302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 7674737355146901635140) (lf 16980353229) (lf 16980353229)) (lf 3260753)) (node (node (lf 14832607393) (lf 1022418280818081818) (lf 14832607393) (lf 14832607393)) (node (lf 4228358177) (lf 6789149499130388987926) (lf 4228358177) (lf 4228358177)) (lf 1080992018976014504) (lf 15302295685))) (node (node (node (lf 1171591) (lf 927841590876684342) (lf 1171591) (lf 1171591)) (node (lf 12416524455) (lf 124807321206846) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 8560172043696106668064) (lf 1679437) (lf 1679437)) (lf 16577781943)) (node (node (lf 5435957263) (lf 8486466156383682871372) (lf 5435957263) (lf 5435957263)) (node (lf 131953274978448) (lf 7674728317161321299980) (lf 131953274978448) (lf 131953274978448)) (node (lf 1761367) (lf 1153030368069730352) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 5972959257) (lf 140752723214348) (lf 5972959257) (lf 5972959257)) (node (lf 33539064422427) (lf 7674521155976508391444) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248755873) (lf 1153042464174211142) (lf 17248755873) (lf 17248755873)) (lf 3277151)) (node (node (lf 105014166282383) (lf 1022424878290599968) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 1153024868766679062) (lf 14161600707) (lf 14161600707)) (lf 1663147) (lf 1867911))) (node (node (node (lf 1253509) (lf 1867956) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 124808529166416) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 1153018272636338212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 210015244632126)) (node (node (lf 14027202705) (lf 1035953272446042190) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 1153002877996924942) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 7674701319752812838968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162407)) (node (node (lf 1270064574753816586) (lf 140752723230734) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4094124077) (lf 7305703368091958116372) (lf 4094124077) (lf 4094124077)) (node (lf 1062977070778040484) (lf 140753058463838) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3219847)) (node (node (lf 1319057) (lf 124805576376356) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 6789194537325686030362) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 1080958479173025836)))) (node (node (node (node (lf 548883) (lf 125358151286862) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1022431476434206768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 6936768493214165762080) (lf 7047028805) (lf 7047028805)) (lf 141303419363561)) (node (node (lf 11476885643) (lf 8855419040162426601526) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 7969660049559096819724) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074416623758) (lf 7010591507102250238000) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3514795)) (node (node (lf 12147925139) (lf 17047715966) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 7305703364793423233038) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126020317460381850) (lf 1153030368875036732) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293509)) (node (node (lf 14832378011) (lf 1022420479572934678) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 8560280123490093989908) (lf 8523341879) (lf 8523341879)) (lf 7584161833) (lf 16912728199))) (node (node (node (lf 172037) (lf 918833291573428268) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 140752723574840) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 828750298675085344) (lf 6107537483) (lf 6107537483)) (lf 2023635)) (node (node (lf 87420906365067) (lf 1080989267377651770) (lf 87420906365067) (lf 87420906365067)) (node (lf 11142328850567661961230) (lf 7231916387398939181068) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14027432137) (lf 855780692532379696) (lf 14027432137) (lf 14027432137)) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 1022413881831981068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515577) (lf 1153030365788028942) (lf 1515577) (lf 1515577)) (node (lf 69825364418639) (lf 8560226106682844512324) (lf 69825364418639) (lf 69825364418639)) (lf 3211609)) (node (node (lf 14832607373) (lf 1022425977399590938) (lf 14832607373) (lf 14832607373)) (node (lf 4094107697) (lf 7231916392896497319958) (lf 4094107697) (lf 4094107697)) (lf 1958125) (lf 963870384875814966))) (node (node (node (lf 139271) (lf 138550680387638) (lf 139271) (lf 139271)) (node (lf 15637749925) (lf 1022438074846249028) (lf 15637749925) (lf 15637749925)) (node (lf 44535388872717) (lf 936836689732173856) (lf 44535388872717) (lf 44535388872717)) (lf 2072827)) (node (node (lf 3288604689) (lf 1080989268585611340) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 1153029266142167052) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 8560226095687728234544) (lf 52232641372183) (lf 52232641372183)) (lf 3244315)) (node (node (lf 12416393367) (lf 1022407284896333838) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 6493974571253223391252) (lf 105016045559987) (lf 105016045559987)) (node (lf 140752254075040) (lf 972891875030270032) (lf 140752254075040) (lf 140752254075040)) (lf 3260777)) (node (node (lf 105014031999119) (lf 1022438072430329888) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953832472922519257092) (lf 1153030366324899862) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7584194605) (lf 17046757502))) (node (node (node (lf 1646737) (lf 125358688338006) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 124809066037336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1153030367264423972) (lf 1695823) (lf 1695823)) (lf 141304358953199)) (node (node (lf 1812111379) (lf 16913186902) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 675618015739559950) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549287205854838808) (lf 7674728341350577111096) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3408175)) (node (node (lf 10671579275) (lf 1022408384810631188) (lf 10671579275) (lf 10671579275)) (node (lf 12685107373) (lf 792714904586289172) (lf 12685107373) (lf 12685107373)) (lf 1892455) (lf 3408255)) (node (node (lf 12013838499) (lf 1022418281623388198) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 7674638252865355120666) (lf 118211393151171) (lf 118211393151171)) (lf 925807) (lf 113261778550862)))) (node (node (node (node (lf 1138823) (lf 14631026778) (lf 1138823) (lf 1138823)) (node (lf 6912663591) (lf 124806381682736) (lf 6912663591) (lf 6912663591)) (node (lf 13490512069) (lf 7674638256163890004000) (lf 13490512069) (lf 13490512069)) (lf 141303419347153)) (node (node (lf 9887652990688889487364) (lf 1026932877709377594) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304812884109) (lf 6493929530858903093260) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434569) (lf 8560118009296671146032) (lf 62127843434569) (lf 62127843434569)) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 138553767706714) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 8560081961807954444302) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 140750105591868) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 12684845197) (lf 1022435872735952918) (lf 12684845197) (lf 12684845197)) (node (lf 140200551833759) (lf 6493947550754970746902) (lf 140200551833759) (lf 140200551833759)) (lf 132506789404841) (lf 11543830572))) (node (node (node (lf 1220741) (lf 1135020367338389548) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 1022431477239513148) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 7674692299359418548256) (lf 14698520779) (lf 14698520779)) (lf 1859795)) (node (node (lf 7600770206283894702214) (lf 8486430127586663841868) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 925745) (lf 792710506539778060) (lf 925745) (lf 925745)) (node (lf 16174948497) (lf 7969876242132420296752) (lf 16174948497) (lf 16174948497)) (lf 3227925)) (node (node (lf 1677910037) (lf 1022421578413490188) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 972855591146553358) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832836817) (lf 1153049061109858372) (lf 14832836817) (lf 14832836817)) (lf 3391835)) (node (node (lf 990895282853200012) (lf 124804905287706) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1441185969646010416) (lf 792716004097916950) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 1941675) (lf 138550948454458))) (node (node (node (lf 598041) (lf 1080966177230815290) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 1022431477910601798) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8560280130087163756576) (lf 114912724082885) (lf 114912724082885)) (lf 141304224653501)) (node (node (lf 10805715087) (lf 15302508622) (lf 10805715087) (lf 10805715087)) (node (lf 12282388627) (lf 990868890144440332) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 8560280138883256778800) (lf 135804250415303) (lf 135804250415303)) (lf 3244321)) (node (node (lf 14563877013) (lf 1022420479036063758) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 8117288049742616723476) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 1153042464845299792) (lf 1876195) (lf 1876195)) (lf 3285391)) (node (node (lf 855771900802154638) (lf 1022408385884373028) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 918844288368394372) (lf 990874387702579222) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175177933) (lf 125358956404826))) (node (node (node (lf 7379454317793767374980) (lf 16913301684) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 1044959922884509788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232104501263) (lf 7674638259462424887334) (lf 52232104501263) (lf 52232104501263)) (lf 1153061709118619886)) (node (node (lf 12013707411) (lf 131956025983066) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 7231844330904412749838) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1794139) (lf 7969885253729721565240) (lf 1794139) (lf 1794139)) (lf 3359035)) (node (node (lf 14698111123) (lf 1022424877485293588) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 7674674278363839266836) (lf 16980091061) (lf 16980091061)) (lf 135805324288167) (lf 3539327)) (node (node (lf 1351717) (lf 1022435873809694758) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 7010591495007622332442) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1040495) (lf 837769596852715574))))) (node (node (node (node (node (lf 548869) (lf 13691502668) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 1022418282294476848) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1153049058291286042) (lf 1646665) (lf 1646665)) (lf 16040911055)) (node (node (lf 9597722763) (lf 8855355989767643299894) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 6493893502061884063756) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967695) (lf 1153024869840420902) (lf 131405666967695) (lf 131405666967695)) (lf 141304359002353)) (node (node (lf 12013756563) (lf 2064612) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 6494001589552452780046) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558296054712582170) (lf 1153035866164822072) (lf 1558296054712582170) (lf 1558296054712582170)) (lf 3375425)) (node (node (lf 102815008776331) (lf 124804502634516) (lf 102815008776331) (lf 102815008776331)) (node (lf 516155) (lf 8560145015501272629268) (lf 516155) (lf 516155)) (lf 9076870068535266394278) (lf 113260301967438))) (node (node (node (lf 1335435) (lf 1144031963700510806) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1022424879901212728) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1153018272367902752) (lf 14564270277) (lf 14564270277)) (lf 9445818464107210014928)) (node (node (lf 11610988683) (lf 117660227125306) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 6789122472035066576908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540187664) (lf 846773493277622320) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195149)) (node (node (lf 118208171548823) (lf 139654890029182) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 1153022669206519822) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 8117504245614475083838) (lf 16980353229) (lf 16980353229)) (lf 3178833)) (node (node (lf 14832378005) (lf 1022407285701640218) (lf 14832378005) (lf 14832378005)) (node (lf 139650796011678) (lf 7969714098252183502870) (lf 139650796011678) (lf 139650796011678)) (lf 8855486620552901755048) (lf 1474567))) (node (node (node (lf 188423) (lf 1135026964408254508) (lf 188423) (lf 188423)) (node (lf 7046897705) (lf 1022424880303865918) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 8560145022098342395936) (lf 14698504387) (lf 14698504387)) (lf 17114783959)) (node (node (lf 1140973581) (lf 131955086458956) (lf 1140973581) (lf 1140973581)) (node (lf 97318323159184) (lf 1153022669072302092) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698569923) (lf 7674737344151785357360) (lf 14698569923) (lf 14698569923)) (lf 3211543)) (node (node (lf 3825410069) (lf 1022438071088152588) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 1153049057485979662) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788641) (lf 972886377472131142) (lf 17248788641) (lf 17248788641)) (lf 3342685)) (node (node (lf 105014166282395) (lf 1022418281220735008) (lf 105014166282395) (lf 105014166282395)) (node (lf 13624713411) (lf 828744801116946454) (lf 13624713411) (lf 13624713411)) (lf 1859787) (lf 1080977169327194190))) (node (node (node (lf 1384583) (lf 125358151467086) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 140752723689542) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 6789149506826970382372) (lf 121509793800333) (lf 121509793800333)) (lf 1139548160517701820)) (node (node (lf 14026940557) (lf 1135024767666667598) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 7231790287708884205582) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068102) (lf 7674692312553558081592) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227941)) (node (node (lf 1269787) (lf 1022438071222370318) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 6789194534027151147028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 140751984640088) (lf 130307766132901) (lf 130307766132901)) (lf 3424633)) (node (node (lf 1319071) (lf 1022424878559035428) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 6789122479731647971354) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 16913301639)))) (node (node (node (node (lf 155659) (lf 13825720398) (lf 155659) (lf 155659)) (node (lf 6641602578041397330052) (lf 1022424879364341808) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 7674593220167616217120) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464)) (node (node (lf 10403045515) (lf 126456051843126) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 6493920523659648335884) (lf 130304007577765) (lf 130304007577765)) (node (lf 936862535504150670) (lf 1153035864956862502) (lf 936862535504150670) (lf 936862535504150670)) (lf 141304291885296)) (node (node (lf 1243006692703223812) (lf 139653412798566) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107957911) (lf 6936768483318561112078) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820241050) (lf 7674701321951836094524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3195205)) (node (node (lf 10805797013) (lf 1022408384944848918) (lf 10805797013) (lf 10805797013)) (node (lf 1040447) (lf 936830092662407188) (lf 1040447) (lf 1040447)) (lf 7584161895) (lf 119857371365383))) (node (node (node (lf 1597603) (lf 131956697448560) (lf 1597603) (lf 1597603)) (node (lf 1035927981128999046) (lf 1022438074040942648) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638143177) (lf 7305739403486046912544) (lf 15638143177) (lf 15638143177)) (lf 9445818464106941382832)) (node (node (lf 7527046280383705464964) (lf 139650460008506) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259855) (lf 1153011673955860492) (lf 4228259855) (lf 4228259855)) (node (lf 14027448521) (lf 7674701315354766327856) (lf 14027448521) (lf 14027448521)) (lf 3326221)) (node (node (lf 118209782145171) (lf 1022401787203895308) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 1153029266276384782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 8560181070686570725444) (lf 52232909938767) (lf 52232909938767)) (lf 3342673)) (node (node (lf 12684796045) (lf 1022420479841370138) (lf 12684796045) (lf 12684796045)) (node (lf 4228325425) (lf 7305658333195195957270) (lf 4228325425) (lf 4228325425)) (lf 909387) (lf 126455917895782))) (node (node (node (lf 1237127) (lf 12215287862) (lf 1237127) (lf 1237127)) (node (lf 15637749927) (lf 1022425980218163268) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140427) (lf 7674737335355692335136) (lf 51132727140427) (lf 51132727140427)) (lf 16577650871)) (node (node (lf 2214731789) (lf 1135024767532449868) (lf 2214731789) (lf 2214731789)) (node (lf 1080961228892078224) (lf 7969876222341210996748) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232775721031) (lf 7969930285327948841008) (lf 52232775721031) (lf 52232775721031)) (lf 3326231)) (node (node (lf 5973155865) (lf 1022398488803180558) (lf 5973155865) (lf 5973155865)) (node (lf 1414164371881812010) (lf 7969669061156398088212) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 17248690337) (lf 1044943972181196870) (lf 17248690337) (lf 17248690337)) (lf 3318163)) (node (node (lf 87421577519247) (lf 1022425977802244128) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161633475) (lf 8117423158830949711894) (lf 14161633475) (lf 14161633475)) (lf 9224444023323630321834) (lf 16107233392))) (node (node (node (lf 1384581) (lf 16107602032) (lf 1384581) (lf 1384581)) (node (lf 837764100167843978) (lf 1044959922079203408) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132620) (lf 8560118002699601379364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 210015244501054)) (node (node (lf 7674638256168252850316) (lf 1080989268719829070) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 5903633721598635327502) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 8117423177522647384120) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3375405)) (node (node (lf 1270064576834265106) (lf 140754333843470) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 103916399665325) (lf 7674638249566820237332) (lf 103916399665325) (lf 103916399665325)) (lf 8707908163813707907236) (lf 3416479)) (node (node (lf 2617548835) (lf 1044959919126413348) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 7010555466210603302938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211047) (lf 138550009118764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138552290820174) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1130517867491098672) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352521) (lf 7010555469509138186272) (lf 5973352521) (lf 5973352521)) (lf 141303419363537)) (node (node (lf 13624369291) (lf 1135026965079343158) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 666609716973174796) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071970524325265550) (lf 7674674293757002055728) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3547567)) (node (node (lf 12147957909) (lf 1135026967226826838) (lf 12147957909) (lf 12147957909)) (node (lf 101717107859607) (lf 7674638246268285353998) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1153035866433257532) (lf 1810525) (lf 1810525)) (lf 3342661)) (node (node (lf 10403094669) (lf 1022424877619511318) (lf 10403094669) (lf 10403094669)) (node (lf 105015911309471) (lf 1044916484390502420) (lf 105015911309471) (lf 105015911309471)) (lf 13282160193960348811304) (lf 139648581017726))) (node (node (node (lf 303109) (lf 12081004588) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 1022421581634715708) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 8560118000500578123808) (lf 6107553867) (lf 6107553867)) (lf 2023603)) (node (node (lf 113810124972175) (lf 1144052856300486714) (lf 113810124972175) (lf 113810124972175)) (node (lf 1450033) (lf 7674638245168773726220) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 8560145030894435418160) (lf 16174948557) (lf 16174948557)) (lf 3260687)) (node (node (lf 7896026202252887867526) (lf 1130500272888872972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 466999) (lf 8117504219226196017166) (lf 466999) (lf 466999)) (node (lf 1576312102422495310) (lf 1153035866970128452) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3227993)) (node (node (lf 846764701211852940) (lf 1022431474957811738) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107681) (lf 7305703369191469744150) (lf 4094107681) (lf 4094107681)) (lf 1941731) (lf 927843786880041018))) (node (node (node (lf 204817) (lf 918836590645182522) (lf 204817) (lf 204817)) (node (lf 12416589993) (lf 124807723860036) (lf 12416589993) (lf 12416589993)) (node (lf 59929625501773) (lf 8560226086891635212320) (lf 59929625501773) (lf 59929625501773)) (lf 2089211)) (node (node (lf 5436088337) (lf 138553767592012) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 891789698342109196) (lf 12148170899) (lf 12148170899)) (node (lf 1540282755513507910) (lf 1153035865627951152) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3277083)) (node (node (lf 14563877015) (lf 1022408384407977998) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559963) (lf 6789122476433113088020) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752254009504) (lf 1153040265822011472) (lf 140752254009504) (lf 140752254009504)) (lf 3359083)) (node (node (lf 720663361889681550) (lf 124805307940896) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1459205866317692932) (lf 936831192174034966) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7315497005) (lf 1080981567373705302))) (node (node (node (lf 1384601) (lf 138553096306778) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 1044959922616074328) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784583) (lf 6789194543922755797030) (lf 52232238784583) (lf 52232238784583)) (lf 141304358953151)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (node (lf 846777897163571364) (lf 1153003977508569102) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 8560172056890246201400) (lf 14564384969) (lf 14564384969)) (lf 3457327)) (node (node (lf 12550660251) (lf 1022413882368851988) (lf 12550660251) (lf 12550660251)) (node (lf 16980091067) (lf 1153018271562596372) (lf 16980091067) (lf 16980091067)) (lf 57731273252903) (lf 3441023)) (node (node (lf 12013854883) (lf 1022424878693253158) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 7969786158045244817434) (lf 127007486173379) (lf 127007486173379)) (lf 8523735143) (lf 119858848317530)))) (node (node (node (node (lf 1204359) (lf 1867934) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1044959919931719728) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 7969786161343779700768) (lf 14027399367) (lf 14027399367)) (lf 141303419314385)) (node (node (lf 9887797105876965343236) (lf 8855355991966666555450) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 8559964867118130970636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 1153022671488221232) (lf 62127843418185) (lf 62127843418185)) (lf 3227913)) (node (node (lf 10256777027746147745798) (lf 1135039062123348058) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642841239) (lf 1153018271159943182) (lf 105015642841239) (lf 105015642841239)) (node (lf 16980353243) (lf 1153049060572987452) (lf 16980353243) (lf 16980353243)) (lf 3260743)) (node (node (lf 14832328845) (lf 1022438071759241238) (lf 14832328845) (lf 14832328845)) (node (lf 105015844192414) (lf 6493974572352735019030) (lf 105015844192414) (lf 105015844192414)) (lf 132506789388489) (lf 963864887317676076))) (node (node (node (lf 1351813) (lf 15302230060) (lf 1351813) (lf 1351813)) (node (lf 3825541157) (lf 1022435875286089788) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 8560136014899087638560) (lf 13758980235) (lf 13758980235)) (lf 1859763)) (node (node (lf 927820697673220230) (lf 1135020369485873228) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7583703085) (lf 8560081960708442816524) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 8117450194722365145136) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3277077)) (node (node (lf 2214797335) (lf 1022424876948422668) (lf 2214797335) (lf 2214797335)) (node (lf 101717040857256) (lf 1153040261392826382) (lf 101717040857256) (lf 101717040857256)) (node (lf 17248788697) (lf 8117504250012521594950) (lf 17248788697) (lf 17248788697)) (lf 3440987)) (node (node (lf 990895282450497676) (lf 1044959918455324698) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1441185969645944864) (lf 1153018271696814102) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1958115) (lf 13690830855))) (node (node (node (lf 598057) (lf 138550948823098) (lf 598057) (lf 598057)) (node (lf 368683) (lf 1022435875957178438) (lf 368683) (lf 368683)) (node (lf 114912724082829) (lf 1153042461624074272) (lf 114912724082829) (lf 114912724082829)) (lf 1153060609606910172)) (node (node (lf 11879456911) (lf 126457662455886) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 1153042460281896972) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1153042462697816112) (lf 119311441649815) (lf 119311441649815)) (lf 3277089)) (node (node (lf 12416458905) (lf 1022424877082640398) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 8560009907512451268628) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 1044949469739335760) (lf 1892579) (lf 1892579)) (lf 3375473)) (node (node (lf 1318945) (lf 1022413883442593828) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 8560280124589605617686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16175177901) (lf 1080983766396960858))) (node (node (node (lf 1138699) (lf 139653279023230) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 140752723869788) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465414) (lf 8560081975002093977638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445881521099734106302)) (node (node (lf 14161191059) (lf 16913219674) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163456660) (lf 7674566188674247294990) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52233044189211) (lf 891813887597920312) (lf 52233044189211) (lf 52233044189211)) (lf 3391803)) (node (node (lf 12550627467) (lf 1022425976996937748) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 8560117993903508357140) (lf 16980091053) (lf 16980091053)) (lf 128108608413863) (lf 94568604295212)) (node (node (lf 10773096719422698307588) (lf 1022438072832983078) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486430125394151096454) (lf 1153022670011826202) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194343) (lf 1080963976731164726))))) (node (node (node (node (node (lf 90119) (lf 981896879556739148) (lf 90119) (lf 90119)) (node (lf 125906229436579) (lf 1022420481317765168) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 6494001599448057430048) (lf 4899528773) (lf 4899528773)) (lf 17114718415)) (node (node (lf 10403029131) (lf 8855364996966898057270) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 7674485122781442850828) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 7674737338654227218470) (lf 113813078204559) (lf 113813078204559)) (lf 17249067261)) (node (node (lf 14161240211) (lf 17047519358) (lf 14161240211) (lf 14161240211)) (node (lf 1396149973103861798) (lf 7305658328797149446158) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1558297154224209946) (lf 972878680890736696) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408193)) (node (node (lf 120407194820747) (lf 1044959918052671508) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341883) (lf 882786897133862932) (lf 8523341883) (lf 8523341883)) (lf 9076843046387410583718) (lf 1294471))) (node (node (node (lf 1597579) (lf 1080983767940464730) (lf 1597579) (lf 1597579)) (node (lf 819747502366670982) (lf 1022425979412856888) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15638012101) (lf 6936804522011184791584) (lf 15638012101) (lf 15638012101)) (lf 9445818464107210014896)) (node (node (lf 13758472331) (lf 15302344762) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 7231844329804901122060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 8560136023695180660784) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3244301)) (node (node (lf 118209782161559) (lf 1022395190134030348) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 1153024868229808142) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810637) (lf 8560226103384309628990) (lf 1810637) (lf 1810637)) (lf 3211601)) (node (node (lf 12684894349) (lf 1022408385213284378) (lf 12684894349) (lf 12684894349)) (node (lf 4228358201) (lf 8560009908611962896406) (lf 4228358201) (lf 4228358201)) (lf 1049465172316979368) (lf 117659824873558))) (node (node (node (lf 319495) (lf 1135039059036340268) (lf 319495) (lf 319495)) (node (lf 11342766245) (lf 1022431477373730878) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1153025968949411872) (lf 14698504331) (lf 14698504331)) (lf 17114783927)) (node (node (lf 2214731791) (lf 16913104972) (lf 2214731791) (lf 2214731791)) (node (lf 131953275011240) (lf 1153024868095590412) (lf 131953275011240) (lf 131953275011240)) (node (lf 14698569875) (lf 7969885249331675054128) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 5972893717) (lf 124803965763596) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 5903633724897170210836) (lf 1531963) (lf 1531963)) (node (lf 17248755921) (lf 990900775981645894) (lf 17248755921) (lf 17248755921)) (lf 3162463)) (node (node (lf 88521357582479) (lf 1022420480244023328) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 8560117995003019984918) (lf 14161584323) (lf 14161584323)) (lf 1859755) (lf 138552290631758))) (node (node (node (lf 1646727) (lf 138552291000398) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 1022435876628267088) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 6789194542823244169252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089087)) (node (node (lf 11879587985) (lf 8486484171881704013902) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 666610816484802574) (lf 103915996995749) (lf 103915996995749)) (node (lf 972895731106496662) (lf 8560136028093227171896) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260709)) (node (node (lf 50031738707979) (lf 124804099981326) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227823600260169882) (lf 6936768486617095995412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 140752253075548) (lf 128108474179749) (lf 128108474179749)) (lf 3449251)) (node (node (lf 10805829777) (lf 1022425978070679588) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 7674566195271317061658) (lf 56630687948871) (lf 56630687948871)) (lf 16980484269) (lf 98967590518828)))) (node (node (node (node (lf 548875) (lf 963883580558852174) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 1130511270421233712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1153012774809681952) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432)) (node (node (lf 11476787339) (lf 16912924726) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511117) (lf 7231790286609372577804) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781587041621250719886) (lf 140748629196838) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3195139)) (node (node (lf 151734215417860) (lf 16913399920) (lf 151734215417860) (lf 151734215417860)) (node (lf 105015777091751) (lf 7010555459613533536270) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126020867820175514) (lf 1153025970828460092) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3227973)) (node (node (lf 10805797005) (lf 1022413882503069718) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 8560226080294565445652) (lf 69823216705591) (lf 69823216705591)) (lf 62129454243881) (lf 119857371734106))) (node (node (node (lf 7158066364012550996100) (lf 139653278843006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 124806918553656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 7674674284960909033504) (lf 1663051) (lf 1663051)) (lf 9445818463007429755056)) (node (node (lf 1171471) (lf 1135026965347778618) (lf 1171471) (lf 1171471)) (node (lf 4228177935) (lf 6789194529629104635916) (lf 4228177935) (lf 4228177935)) (node (lf 16174948559) (lf 7969849220534656024624) (lf 16174948559) (lf 16174948559)) (lf 3162383)) (node (node (lf 118209782210711) (lf 1022405085738827788) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 8117459183229922230286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 1153030369411907652) (lf 69825364451415) (lf 69825364451415)) (lf 3424599)) (node (node (lf 14832279693) (lf 1022421579353014298) (lf 14832279693) (lf 14832279693)) (node (lf 4228325409) (lf 6789194535126662774806) (lf 4228325409) (lf 4228325409)) (lf 614443) (lf 131953476034672))) (node (node (node (lf 1368199) (lf 981884786405228598) (lf 1368199) (lf 1368199)) (node (lf 11879653541) (lf 1022431477776384068) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 8560181050895361425440) (lf 44535388921869) (lf 44535388921869)) (lf 7047159865)) (node (node (lf 3288473613) (lf 1135026966555738188) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 882782499087351820) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 8117504237917893689392) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 10268893333) (lf 1022399588314824718) (lf 10268893333) (lf 10268893333)) (node (lf 11584834534455803985946) (lf 8559964871516177481748) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140752254075088) (lf 140750776680518) (lf 140752254075088) (lf 140752254075088)) (lf 3342687)) (node (node (lf 105014032031895) (lf 1022431475360464928) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 891795195900248086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941613) (lf 2064517))) (node (node (node (lf 1253521) (lf 2064564) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 140752723771472) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1153024869706203172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1720444884026638398)) (node (node (lf 1204243) (lf 138553767608398) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 6124994650483552600078) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 8560145035292481929272) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457325)) (node (node (lf 1270064576834265098) (lf 1022401787740766228) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12685107381) (lf 7969786154746709934100) (lf 12685107381) (lf 12685107381)) (lf 1044961022799544484) (lf 3359103)) (node (node (lf 11208532131) (lf 140752723410980) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 7231916395095520575514) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8523751535) (lf 100067639017526)))) (node (node (node (node (lf 1138821) (lf 1144027565653999694) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1022435874480783408) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 7231916398394055458848) (lf 7047094345) (lf 7047094345)) (lf 132507191877809)) (node (node (lf 7453250302387237781643) (lf 1035953270835429430) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 8559955859918876213260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8117396151526836600880) (lf 1712209) (lf 1712209)) (lf 3383707)) (node (node (lf 810731505810817156) (lf 1035953272982913110) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669479) (lf 7969786151448175050766) (lf 135802102669479) (lf 135802102669479)) (node (lf 191321265094732) (lf 1153040264479834172) (lf 191321265094732) (lf 191321265094732)) (lf 3162439)) (node (node (lf 12684845205) (lf 1022425977131155478) (lf 12684845205) (lf 12684845205)) (node (lf 140200551866551) (lf 140747421237268) (lf 140200551866551) (lf 140200551866551)) (lf 132506789404901) (lf 139648581034110))) (node (node (node (lf 565253) (lf 138550546104364) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 1022424880169648188) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 1153022670414479392) (lf 13893214411) (lf 13893214411)) (lf 2056419)) (node (node (lf 113810124955787) (lf 113263388508236) (lf 113810124955787) (lf 113810124955787)) (node (lf 401453) (lf 7969786150348663422988) (lf 401453) (lf 401453)) (node (lf 14027432081) (lf 1153025970023153712) (lf 14027432081) (lf 14027432081)) (lf 3178773)) (node (node (lf 7896026205551489900678) (lf 1022418279878557708) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974313) (lf 8560226076996030562318) (lf 101717107974313) (lf 101717107974313)) (node (lf 1576329145188302926) (lf 990899676470018116) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3277145)) (node (node (lf 990879889287708812) (lf 1022435873004388378) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094042145) (lf 7674638250666331865110) (lf 4094042145) (lf 4094042145)) (lf 2056429) (lf 12483354682))) (node (node (node (lf 335889) (lf 12483723322) (lf 335889) (lf 335889)) (node (lf 15637815465) (lf 1044959921273897028) (lf 15637815465) (lf 15637815465)) (node (lf 51132727140365) (lf 1153035864554209312) (lf 51132727140365) (lf 51132727140365)) (lf 2056411)) (node (node (lf 5436219409) (lf 117661569302606) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 936825694615896076) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 972874282844225584) (lf 119311441748167) (lf 119311441748167)) (lf 3178785)) (node (node (lf 10805780629) (lf 1022413881966198798) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648939) (lf 7674566191972782178324) (lf 103916399648939) (lf 103916399648939)) (node (lf 140751985574048) (lf 990906273539784784) (lf 140751985574048) (lf 140751985574048)) (lf 3391851)) (node (node (lf 855771900802187414) (lf 1044959918857977888) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1459208065542299652) (lf 8560226081394077073430) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 16175177957) (lf 138552827502678))) (node (node (node (lf 1646745) (lf 126459139489894) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 140752723837016) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 6936768496512700645414) (lf 44535523106831) (lf 44535523106831)) (lf 141304358887615)) (node (node (lf 10134659219) (lf 15302606938) (lf 10134659219) (lf 10134659219)) (node (lf 846777897163571348) (lf 1153006176531857422) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384921) (lf 1153029269094957112) (lf 14564384921) (lf 14564384921)) (lf 3424567)) (node (node (lf 14698143899) (lf 1022418280415428628) (lf 14698143899) (lf 14698143899)) (node (lf 12685058221) (lf 6936804515414115024916) (lf 12685058221) (lf 12685058221)) (lf 1612349146718330918) (lf 3473791)) (node (node (lf 12013887651) (lf 1022425978204897318) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 792718203121172506) (lf 127008023044291) (lf 127008023044291)) (lf 909415) (lf 15302295710)))) (node (node (node (node (lf 1335431) (lf 16107421808) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 140752723509296) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564270279) (lf 8117360113933724549152) (lf 14564270279) (lf 14564270279)) (lf 141303419314353)) (node (node (lf 81000834017446539126980612) (lf 7896134307331279798330) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 6493947545257412608012) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 7305757426680649449520) (lf 62127843418129) (lf 62127843418129)) (lf 3260681)) (node (node (lf 84023517546404981246148614) (lf 1144052858447970394) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 7305739393590442262542) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810651) (lf 8117450202418946539582) (lf 1810651) (lf 1810651)) (lf 3293511)) (node (node (lf 14832607387) (lf 124804636852246) (lf 14832607387) (lf 14832607387)) (node (lf 139650796044470) (lf 6789122477532624715798) (lf 139650796044470) (lf 139650796044470)) (lf 132506789388457) (lf 981879285827190828))) (node (node (node (lf 1613957) (lf 131952938975276) (lf 1613957) (lf 1613957)) (node (lf 7046766629) (lf 1044959920737026108) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1153024869437767712) (lf 13893198019) (lf 13893198019)) (lf 1728691)) (node (node (lf 927828394321764486) (lf 117661435084876) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7583703057) (lf 1153018271025725452) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 882802290296651824) (lf 14698602707) (lf 14698602707)) (lf 3293461)) (node (node (lf 3825410071) (lf 1022425976460066828) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857240) (lf 990869989656068110) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832836769) (lf 936857580453101638) (lf 14832836769) (lf 14832836769)) (lf 3473755)) (node (node (lf 990895282853150860) (lf 1022407286104293408) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1597507) (lf 7305739397988488773654) (lf 1597507) (lf 1597507)) (lf 2056431) (lf 125358016397319))) (node (node (node (lf 79791760605869320014184452) (lf 927853685504589900) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 1022438074980466758) (lf 3959791659) (lf 3959791659)) (node (lf 130306155323589) (lf 1044923081460269088) (lf 130306155323589) (lf 130306155323589)) (lf 1153060609606910140)) (node (node (lf 14026940559) (lf 131955220676686) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 1153049057351761932) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 140749300285488) (lf 135804250415255) (lf 135804250415255)) (lf 3326241)) (node (node (lf 14563942553) (lf 1022425976594284558) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 1153009475469443092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 140751447769168) (lf 1859779) (lf 1859779)) (lf 3457393)) (node (node (lf 158331889188880) (lf 1022418281489170468) (lf 158331889188880) (lf 158331889188880)) (node (lf 1026930679425286276) (lf 1153042460952985622) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484325) (lf 138553095938138))) (node (node (node (lf 1006739467) (lf 139654889635966) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 127558583386206) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644900102929465358) (lf 1153018272770555942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153061709118619838)) (node (node (lf 10403111059) (lf 139652607492186) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 8560009904213916385294) (lf 1499191) (lf 1499191)) (node (lf 1558297154291458122) (lf 1153030368606601272) (lf 1558297154291458122) (lf 1558297154291458122)) (lf 3506491)) (node (node (lf 14698111115) (lf 1022431474555158548) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429913260) (lf 1153022669609173012) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 131407143297191) (lf 12080889991)) (node (node (lf 1315073083908046852) (lf 124805710594086) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8486466154191170060422) (lf 1153024869035114522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114734831) (lf 1144014371514466358))))))
set_option maxRecDepth 524288 in
private def p24859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ea6fcc6551bf136c60268db08af309242bc4e67848e089a3aac55b0ea9371601d8dc49b7f01446df4dd38ca6374a0b7c65702dd36ce32c8db29b53091c6d44dab849a36aa6c9c2591b2508a602782288457013c115422f809e08ba1ffc05107fd100e028840287fb01441fe43fb80a20fea200c051080119fe32a867e8d031954340467b8caa19ea341c6550d05168e32a85a2845b013c116420f807a083a287c6570a1d143632b850c86cf19641b345138cae144a285c6570a15144632b85108cc3194c33041f98ac207e21e7c55f079d02f602580bc8183012c06045898aba1622099c04d026504d60268134826f013409b40bf809602fa05cc04b017102ee02580ba815b00e405641178076045a098c04d026115ae2ad856a8adf156c2b745878aba161a2c2c55d0b09160e2ae8582841b00f41064215807a0852108c03d0421084e01e821287bb00fc1ee43db807e0f6a1f0c03f07c10f7e01f83de87c700fc1f1435f8cb20d7a1b0c65906c10d8e32c836286cb19641b2456d8ab615b22b8c55b0ae1199632986648cc7194c331465f8ca6197a32ec6530cb9392e01e8e4a8e83013c3a04aad84ea09c45564e6588e61292731c0b9011e398604885cc908f0aec15b88469cbf0ffc2af83cb0c8139762e3826b04d2190472dc4c1098600ba04bc5c70b8a025c6ec4e59987e33a41dc8ca89caf00ac01184489cab06fc0dc80870159394e04880ba9ca301442734e2b804e110c7154e4f888602dc04b4e4d883e10941e74e4b80ca007c10845778bee086c2bb46ef8ec21bba724c601095e124a703c2611c0d09fe13f85cc9c8f1804257862a8cfb0e5c33e45018a5e1402391c7610e4519a6297866889af135c3204e4584be0dac7034e39856e38e2721c5c30c5539061198a009c5f38bc02f4e3f80be38bc0514e3d8c0212bc312406980d201b4162467d8bfe19f271dc5c305411c162fe85848df71bec3824e3984ba0ac234ec7630d3a017a71bc72d03be1c0c36f4e1b80be386c0fe4e3582a601ea719c4dd03b51cc639886c38ed21b0a70fc15d1c3d1a7e34f805e9c63077c48ac9150d8d1ae63b586b89c5f388c34d4e2d81e204726dac15502611a966da86a49c570ffc24a4e29897601ea37bc7670ded389e36b86af8ed21aba39ac735122b1d8c36d48e59c4e239448a4e278a5e14cc4744e258e4e388e3b586a49c43057c70fc0e700f538761b587a304161ec23edc0e900f51f663ed87d900f5386e371869a8d3f1a7c086875b0d79370e02f8dc30e6d386639a87630e51385e161807a9c2b095416246e58ec61b92709c0df00f535be6b783ba9c23058403d48e58a622392707c4bf07960fea704c6570a1e14342e08e089c1b05d46bec3731af9382e32a86430c0619f2397c7670e5d1c2e075807a8e031c2c38047518df21d843a84e098c661a0a2dbc5b70b660e6c2d14e0787060d32702c2550689380e21b84669c03109c03d4dff8dae1b3e3b486ce9bfb370c02f47598afa169a2d8c7590b6137ee2ff867a9bf3191433d4df787ce353a6f0c6590c7e0b7416f8de10a2537d632c851f0302143c28685cb0c7e0d9a6f9c4990c2137c60ba8dec9bdf17fc3404dcf8cb20b5c6e74ded8cb20b5c1ca83609bd719641cc86828593095c16242c7859201c416344ed815e1242273c4ed0c66139a1c9c5fb072619aa6f4c443087e00ba6f3c5f50cd51d5e2ae860507f219242c44755849a091c2b546978d2e1d542d846f38b620ac43ab876d0de51d062ae856104511a4e34987409bcb1db439d4de3888e3786222802e9bbf10f421c802e8d231a4439d4ddd812a0f34083802e9bb70af43074dd98abe15840174dd38a4a179433147718ede1d72378c5d31ba6183c37887710eb9375e2f7866a9bab0ae43084dd384ba0ae4158433f867e16c26e8c0e30595373e1ca835e9b9b02ac152460d892e18326e5c16106891bd63b086f49b931bd43b087769b8f030405f802300de04ca6e2c0f7022d089e02782269b871d6c34f4dc185b61904081832a9b7f0f0c1fe4579809e15e41144dbd807a091c0f782109b77013c12482269b730c4c1a14db78d7236d63b586d882df12fc286416d82de00340b640fb81fa03ec3204db385a20d7a6d8c1310c9a04ca6d7cdaf182209146114daf8482090c61a4dad8076056403d4dab8afa10846cf457f8aba15fc2e64da983de083a6d3c04f04c608a2624cc491896103c62a4da58bc2176c2d24c49882e104c6244da38cb209942e64001801e00041e94d9f809e367a6d0c04f049601ea6cfc22b005a0ffa6cec051084201ea631cc630c16315a6cdc55d0caa190c3204d99831a064417d4d978342069c17d4d958c3e0d0c03b85a89b2710ac30e85a88dc71dac3714d91848e013c0f7822a8e2f1da438b4d8f896601ea6c6c1e50aa5362e32985df0cbd061e215807a8307060c0c3802e8df71dc437d4d8986a2360433546918d221dca6b6cd6d0a25361e09784e88ad3156c2b447098bf219a234ac6950e1136161ec802e9b07195c25f84410a1535ee32b8d7a9b031dcc37ec76d0df935fe21385a89afb09941b14d7b888212fc2894d798bf609746bbc66b1aeb16c43b9833f8eda1d5a19ec33f00ea0cf26b9c2b70bf60e341dd8d718cd635be382876f8ee21dba6b6c4c5098e00ba2d1c6470d0516862d080790b45) (q (ReplayFast.packedGroup 6 0x6247d483669bc318fc6f04fa98b9609a413587689f4f0e5c2d146d58d6a1b52317c5d906e2197a316c62f0b6618b27d2c5db096a18927d1c15102653e863038dea994b32cc1d58ca49883306c62083ad185d378628984471bc13e7e1fc864909c93e7612782c49f3704bc2734f9985aa03ec17d4279857a09e27cbc2d706bd376e2e98dda9f2b165c2fe86249cf317fc6fc41e783ce39e27c9ce9f07b60f0c2724f918bde3e3e1c38d7688fb1c8c23e4f8d866a0e0c72286fb8df60eea7c5c6550c8e3e2616786409f0f192c3204e038952380a7c2c63505e93e0e16a811305ed3e0615382a30406099c01747518bc61d427bfc133073604d27bec1351ef7040c08086409ef3009406d8f77838e02e2347cf6b0d1d3dd60aa84dd026511c623885b908d138de06a8e3709413dce16e826906c93dc620383c1021a3d441e94f6f8bc615aa7b6c15304960c541a04f6b8d86046a7b4c0cd00623d9e02280f10d3d3d962dd85cb08d91d3e3a7809c9ec70bc408b4f618bae169a390c53d0a7618aa249c7210d99123624684929ebf180c3414f5d8e2a1ab277cc0791df13b8603a8ee09eb709bc1634f599ea204327abc25505953d5621084009ea716cc2e0846c9ea31c543604f4f881a1a727a6c07905953d2e2dc85cb053d0cbe2f38664864f0cbc31a83269e93051c07884d1023d3d1e010807a9e2f036478b4105820a19027a2c0df090602f27a1c0f102191afe0f982108d57016c02c805d03fa1ba435f86ab1e830434006809a9e7f0c6418686409e7b1ba43554f3b9dc6043279cc56707bd3cde079810c9e6b1ad43a54f33811e02f2798c6b902193cbe27e86c69e5b003404e4ee981e23ba2793c07f1e4d3cae71186b09e53178c2e682850ad53ba60868ee902393c9e0588f270d611b1e07a816b023a1b1c3694f279c460272351c16b0d9e1a8a792c08501b202ea791c76f0cd53c8631e8631065936063358d8106993c7e22085129e3b093c1084ee79bd23b9a78dc2f705f63c66128820e9c031acc363811c90bb00fc70046538cb2194c41bc85d06d620da78bc08501593c5621b85271d353c4e06480c718353c460ac82ef06893c3e04180b09e1b03540658af89e1710542078cba96c300cc01b803516c13c260ac82fa9e0f29744fd857514e93c1605582c49e070c4409b4f0186223bfe0a983429dfb396c2744efb821200ba77cc0770685361e20d8d869def07b40fe4ef58516083a779c0dd05890d8e13283629de3054409b4eef81b602fa776c605044a1622775c10d1dd31ae43624ee78c0a1732772c37105a2197c2dd83649dc71aa435e4ee180de0b2a76fc3cb0991027e06884a71c4a027a76ec0ff02653b6e132837306bd3b662e183669daf179c32f4ed58c0a19241fc85828b5f10b42d543518b5e0d42337c5fb0cdd3b4e16c82289da303340514ecf84160bea766c36f1b653b061b78ec09d9737a42e64ec99cba0d92763c4a9086e3a863028ea09d8b02140174ec3829e04c23a8c20b0ad515de10d85770ea20c1a760c2d106c13afe2c585849d7b055409b4ebb849608b275cc58b0ad53ade0ae83429d6b0b4417b4e7786e639da759c2970b993ac60a881309d5f082c756c5e30ae13aae1b886649d53179c753c37d0cc90d3e1b5825f069d19b634987790cd93a961328db29d47080c14f4e1f8876387a750c3f909153a7e1e383da9d3b190c301867a9d3717a4055846c9d331c6c3944e9799fe13445e44e9583e60832749c3c307f53a463018643083e3a3e21685829d1b14a432e4e8b833a03b2744c24d044d3a1e07f8db09d0b379427f4e8387a61c5402f4e818bbe197273fc08d017139f612883429cf7054c0984e798962155a73bc26506c91cf612c85a88e5f0dbc1b244d589aa1cbc39e40c1811a030273ac20b05e9156629385589ce7009c05c4e7186ea0e72737c11f0d861a3a736c08d017539ae2dc865c9cd312a421b848a9cc7037c05f4e3f8c0e37e2716c5e50a561972715c43309fd387e28d850a9b9b170433d4dc784ae16926cac43509fd3626303867a891b17042464d8787860ffa6b6c0311c7d1db60258e628ed7006c71546f185721bc23b4c6571ad91d9e12a8d948e1314c43844765871e36223b1c64d1b0d19f632a867c8ec30114716475f84aa387a3adc04d1b8d1d4e2f48dcc8e9f104400041ff806a07fa0fec03503f90f4e01b83d287ab00dc1ea409f8062027a050c0310141026e018809a813b00c404e40a38062028a08fc045023d0476022811c82430114090411b808a046a058c04301610876023821c821f00cc08743d7806e0f5a086c03302190fae02483ea87db01241f643e980920fa21f7c04907dd1c463ad87108dcf1d6c37346a98eb61aa23a6c75b0ea51ad63ad86b48e571d6c395471d8eb61c72387c7630e1d1b1e3b186c68d771d8c35d471b8ec61c6a2d8c7610b611d1e3b0875e8e8b1d9c3b247038e061d3a3a1c7030e891c5638187148e731c0c39c472d8e061cb2390c7030e411ba63a686e8802b1dac00a470d8ed61d0a375c76b0e191b463b586d08d431da43a3469b8ed21baa02fc6a100bd1a6634d805e8d1f1a6402f40158d1e005239dc7730eda1cec2834e538096394a726c55f1c9936d60268db48e0b15743824e0f80a2383a6bec6591af9383632c8e0c9bdf19546f74dfb8caa) (ReplayFast.packedGroup 6 0x199285dcdb3217316ec3324d53840a07e2234c46908da17843e44d4581b639b23b2c2610ec92cee59d8d5308ee35127fcc0f11ff142de09d8f42a0a3412c23a9050a16b054c1888130a1670f6c83e83c5091542c67119078a15f175c2b550ad88c202b2083c3fb20820ffa082c107020942ae22b90a980fe031404e50a7850a1732852c3c120e9428e23a9074a14313f429a509f806e103c6fe509d818e41ca00cc01d0032056c214807aa137107c03d503d810640f27eccfd90139426620e848307f5425e211846107b54256225809ca12737f4848c6dd03bd0a9e22583da853b0a742dd82a6a11f1b640ef4fd189260fb27a4c3c11e923f441ea508d82be40ca7c3c029044e08a416d8f86a117159c2d347378e6e13ca844c42707bd421e21083fea10b08346d58210a107109427c508182c210b427c507f80560efc09984cb07d141f61e1841b07b53cd6065847909fa02c479a8536a0f70344229809ca0f3020404e50618286418283bc645205d414639487270e36388c828907588120fa2839c13d1c620472838c25900f53fe609d8eeb1ff141be062845320db11e4793506b83823b72834c07f20cf0314058506582c20d0a831c41f07f541860788fb0a0bf073481a505d8782134c1f4505b81ee074c099431386260c2c320505984a636723cbc6470cfd1e563cb879500f5415e3038680a0ab134c80e505384b20d12828c00f01393d3e0248f4ea09f006400e807aa09b07cc1704017802e006c03d504b881211d42504f419c463d02824c45901390f761e283dca08f09642d35045822e0b9432050438786361c1fd90418c0a1612045c1431e6d0226044808b0b9940fe23c80b09e73109c79c4fad848e3eb281ec477016140ee019869ea0730f042ba83eaa06f074473f503582aa3b72819c03901c201ea818c481090a1732817c6070d0540062468437091640047a94f238736089a1bcc3871e450cbe1bc832ea05b175c71e4489890e12242e6502b81e63dc279ec4d102391176072845d011602b2050c0a11e7a3bda39ac1df0e6a13ca814c13d01ea38c408d502781e625b60a3896d0219409607f8db48807100420180732047009c05e5021846607b40ff501f84b209442b5501d82763ba280dc06f00e613e2002c71d1bfa00141f44fb19f62077a0c3c0eb030d405e1d883ab140d288e80b8a070772288a80bc3b5076e2812401c08d1bb11ffe2e390168ff71fec40183830ffd1fee1c3838b0ff540660638960a02f0a9478e82a2a02b182c4e7501392e2051c4e850118bce0df4807c5290cc924062c68900a01b156c3e5500b828a0432804c13b1ff303c408d48798ab6157443b858d10f13fde7fb8a57081e29b2720cff91c8227b2803c61f0b4126060a581431301401618a822aa0070364800c08501713ffe0668ffd8102026a78ec55b0ac23c727fdc0d70192258277fc3c11dfd3c2619e8f0906853fe611f823913b53fde20b8413149d386e0f68e1a9feb3fc434c4ff3819a03544a04f418d723d027f8c6b9021d3fbe23283e09fdb03741654feb8c6218ec27285bd0b8a122c4e789cd13a2235c4ea4fe985e23ee27f3c085017928767f38a1d046a28027f3c243047227c27f2c6c902393f8e03b80790689235e23a84cd11ad3f862a685430cb93f7e27e899c8e63047439884f29dff133477f4fdd819a02047edc09b1fb31a940ef4fd78ab6157412c85a700ee0d127dcc55b0ac23ee27eaca29144a114c49b4fd3827a04727e8c7110d913f3e0248045132d3f362ad88f09f9718c431d84e894ef2a0453b864f14653f2621685a69f8f156c2b0825304213f162ad855f07bd3f0e181898a9f83156c4834fbf94620ee450e4fbd82c201ec12a825105413eee114832c9f7309441084fb793b228cc1dc8a1e94e7298453984d1133d05fe124822882f705fc0bd802e9f6b181c2d1475988421d620fac04503ea2bd26e1cdc309e53bfe20a847507d23a642504dc19b7a3eb46d5c5e30ad12cae0aa84dd026925b6360873909e51d6612687588f930f0c1ef47378e221cda0fac049166607d42c0c15509ba0c9620f84f883eb1f245808151167a011c5848049166625b44b5832503ea15f42c08b451ef604c40e48b2b1b563adc3278b2483eb011c5848049166625b44b581f5005600a4080822b09c601e41ff41f582a2011c5848049166625b44b581350262138c0e481f5165608ac6d5c24904962c741d68b24864b1f245808b3d008e2c240248b33009a25b44b58321064a0c7c18a8b2b1b8219042718b25079613241d68b1d0492039c6d58e5f0806107422084910c020b2a6d5c04716120124599857d0c9e2d123e4c04716120124599896d12d6077477f84e30f9236ac190831516560ebc5924dab80922ccc4b58eff12da011c58485810c820f2c7bd84e303ba36ac09a8b2500ee0ee41fd8557163a12bc77044e389c2138c3204eff808e2c247da831f03ea3edc77f8b249f6f0ee46dd8b1c9f6b09241258fb3963a0ee45924fb19e621b626d5c1531eda04d416a81030c811f260238b0900922ccc4b68d871f6236446d5856f0f913ec60268325063e397c20e85569f5f092c1154dc5829e37127d6c1ef04190d7e16e826906bd3a262c48e890b053eae2b882530ad13ea62f083d90ae1378606d8e7e831306246f08fa88a3710ec28d850e9f53))) (q (ReplayFast.packedGroup 6 0x3d360398f4ca37b19146f551bb895610dc23551b98736168a80fd01f1e1146de167811506720bda2c1c6030b050f8e21283e2a36b0aec2f98610a2a300fc01e8570a24344848a851b38732467a8d8c3991c1946be1cd812f03b546b609684c3021146ae1ca81e502ea45a28d4c64d1cb9469e35d8728a34b05d41d251a382a638128d0c7510c3e45aa8cfc1751d814556236915508dd46762e2864083130e540c444c585a6131273ac3771ce9466e3758726a33332c464b5197a31e0272397c2d10e5d465605582c6a327013c0288588a323172c15047eb856e1faa8c1c373230545c60ad8324996345c4658518f9c4a12828c6cd870915462e0f78228a313060428d51878bc615b28c2c51f030205ba8c1c51f0302338a713ce2703bd460609e8e369fb302040668fd8a2ff0eb41dc8c42a2fb03cc7d84db79b6e077a8bdc2d7072e3b647d34f97872e3e5a8bcc149082e38da8bbc7c9091545d6220850ea2e714a434645ed8bda1d728b8c3af183d058e0918162a2df0ce408a812702c545b60bb850ca2d70ddc757875104163b3c73a901f084e0a740548daca2d304bc0eb516785b600ba2c3c64b0b0d430e2f290c2a2cb0ecc1dc8c3ca2c701d42d5511182ee146a75fc58522221622158c6f50e8e0ac430782171d7d38262c0848c9243163449046fb82ee38221a6c335070a098415d86fb0699378e2938de2a20f0b4c88351618c06190c2c2515f9b8a06da8aec42507b50f167d483c4a2b702940dd510784c6441a704c51f1c1144e621b9138878b156c2f18eaf078a454a8acc2bd1f19113e2278610a2a315c48a8856aa2af32ec2a38cb8a2ab12cc1ef51539d5e1d448a8c42707b5453e254843708d94536015818a8fdb20041b587eca29716e431451498c921c128a3c07500de0b128a2c4791965450e07180aca2830654152513f832a0bc414e4ea581fe42d26f9c36d1d4917c62f88df2a27b01c4037834290a70cd4429513b8c6a1a0a89cc4a90921338e286850f0c7e172c1b24c938a520cba614cce319260edc614513783be389c81f43c5878a173289ac5c108cd44ce12a8342a17342e41b24d858bc215a46c2856aa243081c0175119a23244841ed5131878a0f6a897c3a506c144b602f872d094144ae0ad811687ef01441fb802ea253092c1144e8f80f213e2683c4f9064a3a3a67dc15502652f0e6838bc309a633ea893c04d0096076a1e6c3cd099144961ba852921793eae7d585a90ad1448e27c815502c20c9a890d11900f2109c106856aa23f05d41b04f979f2e170c2d1511d8ba609ea6bfc45720a11d563aa856b1afe15c288dc175222d36161038d84a23315c47d5820ca22f0b5c1ca8366a22b0e2c6eb4e858cd214bc7428772a22714948715111884216aa37cc5dd0c550c1e18382b10dea1be2751c2631d45443e05a848ca21b03dc0994de3815607940dd443b8876143a262c63f05aa378c28944478a3e1116036817b05fb143428784c7088e00ba036c4c5088a142a035c03d00da00ec035834305f9442e78482f4a21300bc02890f0a20f080c0fc510583ba1542881c17522030b4473b4d8f896e363a87fc11303713c5621083fa9c3f12a478a44bf897e387a714c4b91c513b9e2ae8ee69d93196476450ef8b9243ba7a3c03f1e8d1cde20887368e6b052c39a505181a24142050c233014141160ac9044800b01240024fb182863ec2794c55b1e51397632c8e5c9cbf014472f4fa986ee3ea27aec40f1eb941b6066906ca13b03d484e507381ea41ca79ac0831e693e1e3a08f869e93102c7a450fd827a077a7b4c13d1ed11bc62f986f0a1e3180c87850dd8816437287dc145021d1f6e02687daa1f3051479b503d819640f281fc0cb207d40e62099038a087106c8214f3d82823cf287bc14302193c9e0628f26a1eb08f40fe4ea78bc23a9a874c0e321d1439e0aa90e6a117094c84550d384a6434a2b1c42b0ac5430e1bd90c2a1770dc485d505b829e416a77bc2331ded1ffe2da87fe9ec705647b14f958bae3e52776c64b1dd93bd61278ef49e27032c7894f0d81ae3c32781c1531e051d8609d87608cfb191c33e41f5808607d23e4c41b0f913f9e06c8fe69f6b0e6c7da50f3884a3f127afc6431ebd3a4e20d8e929ccf07bc7334dbf883636fa6d4c03d1b5143c63218e889aeb35d46f350ef820a02540c550c785aa431a753c52b1d4d43b61be866283c3078c0f0807a9f53082c3a98fa904ce098c01782d502260bea281c5310a0543ae32585889c23095470850e9849e0a2c16650e789be04d2872c42909f1438e2f28664a117109c8454f5d81a2114c1eb8f5d014543860e68e7ea1bf073473650dd899a11d41f450db8c92161a86cc04502821a7286bc569041d435611c8ef69e67037405e8f331cc1017602e805701463d741e950d38ace08427a3c4b509763d1c1ed50d181e6051c08650cf806e1c3c34e800b07a5433606e8e7ea19700841ed426d8b66170c14f41f783ee09b22b1c45f0ac60f8a864c0df017942b607290ac830f095c0c34093812a024c2e650c785a600ba3edc1510fb51cde39b83d29f1b0dac7c650c585a60b546f450c38a561992860c17d02f23762414c55f0aba18ec31884e5104b10741fe4817904a205c2968828a17f1abc36180b1001a046a159c5f305651a5e1ca8ec08bdb17b434b50bd8bbe) (q (ReplayFast.packedGroup 6 0x149c939528f925e270c13989be935726a44d583b913453bee31d85c70c7a16d42b0855f054206b4052819b1df54a3611e824113b94a2e2de85b50c4e15343144e178ab6158401e824f1c2e083a944c55d0abe13741ff52878aba15840bf528588463f12860d0c106c93c862ae856102fe3c82941c5b5034e06a433252818352119a93fc9ef143e09cc4a552458aba157c9224fbf9f7e275a93ec60b143d49ee47a88e30a5a23fa511ca23138e27141d989c2a4f3156c2b0828924ef093c107501593ae40544e1527594660ed44ec52738b8a156c2da855f084649c623683e0921b272c49e89b1019a050c486480381fe200a937c42d0b4949b630283f921d549ae215924ca22f16ec2e18626830b09ac0c29116a4d3039c70a4e138852384a90cc4272165351e25e853b24312cfe6ab8b3f08ee351a933c4a90919499659c847b1a85498e6af8d4f08ee2d0a930c6030c86464a92fc06300ce13e217ec41f0852122a0c1c06d03060bf282cc03d20b1497620f8b2b09ba00ac1fd525b8a3e45d292cc4cd09a22f8292bc45724ab11e47935253876e0ec46874ec381ee3b0a84dc0512135467620e83fe8a27195c8ce8512a4a30894875524f86f61982926c55d0ab6169a925c2b509d516162c4858507923c52784c253041d3ae617a824b1e113ade17d82f704a23ada32dc65b1d72183a281c4350a054926043802ea48f05d4397516b8bc645aa255c4370955386e0238e1aa48b10841fe524388ce06cc2354d4583863512920c81b0a5e206291fc6010915318691f85470a92318291fcd5f0a96314a8b1c5a1085a18148b18d06a443488446343f387e6122a91ec38f07f23a84776812d1bd1156625a85589bf71a246fd523b8b4e18b2775c0f102763baa820c21720813a261fa8e889d7f399c1048ebea4730fcc27752378b861a0a911c4352445360e1cc867e8ce3360c33852358c0e122a919c48b2463107c1ff522f857613aa916c0e7059948ae77190b6a0e310ac83852238bf23a1290fc2bd09d53c7e0bb8f1ea4370e6c3cb52198bb2197270dc2331c35474e212803f009603747084f8d876233c234fc14701e61a7a76dc4db091938be8e98eda9b2b155c0d2854e922314b46ca490d9c5e3ffa421c0f12075165e19a8383061221c448389110b2e3e3442145978ea2162c2cb8577121947ce21985b092230c244888c931225479e2ad91f2a387104c1e9516d8a3e45b28ddc5db237543b634390ec8d1f011c3474911861224448ac8842a2a3472c06e81daa1db147432e85b30b7219ec319850a8bef09842fb4e6b8a5205dc73545e78bce43b22c1c6430b053e9625a846d08e23d4c21c90891f4914862f285210cb912ae255848aa03f12d4293920f0a9e07a49114f8583ca483a74bc49708d93a3625a8527241e153c90f8e209cf312a42aa4e458c06190c73385849bc70dec3a2485d8d0e1dd62948e808e8b14a433046f78bbe4542342c0830d8d19463448e788be305dc0ea44ff8d0a176474644eb8ba217c21c9c4e7083a470a1c7c64924310c261c987730dfa39141c78309243614a485e883c878f17643458662871f0c242f3921b201d0d46131822686131dcc37e8de50eea1d1437b921b071e199c8f383c710de0cd47228309023223cc29783510fa22104410816503ca378c463843309fe14540dc81bb022a02a448287511d5e162c42e907d0ca209642cf868d1d2d0d4637e8de506a10f1e1c787750dee1dcc37e874524360cd47228309023221bc19a82ff0f9e1f44420890504161d447d48eaf0bc6162c8a9907d0ca20f1c27884eb0c6a407c7c251e791fa486c333834705fe0e7c41081e523cd246e2c5875112353b2e3008eca8e630504398435186a2141a914c5c108dd489e2788552a44b12bc2aa4d8383d2147c2208601095e360c24583250a9d488e27c921f8bb612d42168425226a3e928e6d2170a624732338c4af243d16b6380877b0dfe1a4c29786710b5a141a910c49911c1487e28f8554a43b17643458e46a4370da48f8521987f213ba90bc5f90a6219c2735ce6b0a1d48562fc85330ce1484e90881610aa548462a990e50aa90a3613e828d0b99483e293920d896a1552905cdc503a9478628f91e08ecb17ec3b2520982e204ac0eb443d814e10f423652058bc2377c902802ea40f053c09a51e78a3e05dc8f3520587b2119a901c265058944862eb9120a3ff00748ff5201835e0a721fbc3f70b1147fe0318116a3fb09546d651fb87e60f3a8fcc17722e947de0a9813499c70dd46714691849a08b2334c6910cd147d62f78668a3e715742d08a80a3e30e442fd82611b0147be1bd8664a3db0dec32f4d839b06064c6bd51eb8b860a8a8f4c5dd0541479e0dd917523cb3f9c0ec51e39b8a06d28b3c2d922cd47860bb816ea3bf031c0ef51dd9a2e34743278ce88ddb0de437651db8bb21a1432e44318baa10c2890d1512241338e0c0852319c5476601e803b05f510c62fc84311aed3e3615b8f8ca21b053c88651d787f219243028e88a3ab0e348e8513b8bea35d2379d13b06cd17de2fb821b0de5474e8d28e769bab0dd46f8466d8ba63752280c52f0cda14028e8c5fb0cd5473e3258704a39b1a446ca51cb83b6075c8e4c08d01791a5e0ba8696a38f109c7e251c582e204228e1c4e909ce13041fe51c19fce07528dfc6450cfd) (ReplayFast.packedGroup 6 0x1a4085863d0b4a0be478e8a0d144a0ee495f45a580d2289430f89cb257616944d880f300d228940a2810d0d7a1b9c0858f1d13ca15742b08a590c4605fc16392c713e9187e0348a2525821d9c4f285a5136203cc0348a25028a043435e86a9141a1aac49e82730c3d1aae5068069144a069c35547678b4a26c40798069144a051408686bd0d52042c2ad85611e3a084c506826f0c3e24f414a86ab876628da30fc081019e026a2d2c069021618f430f893d0b4a279417c86ab146e1ffc13b88348b4b16944e5861f00d2042c2e3855b0b6a158478e876704260644151476780d218f408582f70d571694486461f8b4a063c4e545a580d228940a285a5019a031c49e895d0072012c4018a55132a4b4477445a580d228940a280330aba15841da83b914b228dc506862324f2066c0bf89e5127a27d40f682c704de1aac70d427188e60fa2034ca5900d2283413889cb01a6050c30f85a5006615746c9854714ae2944121929f1086370c81d899509960ec40778153026a0c4452242a985420dfa138d2810b4901a613882a90d7201a449e8039010e063c4e58143021a03bc0788dd9009a2652034c5a50552388c732806912ba01fc3b3809a80d3399413882a90d72012c96a808d1e32272c0a18f41021a09bc07780691bb13c6631e815d1b323812732c5a501d609c415486b90c6218ec02a80cd018a04344e5895d01de03c40ae81c3011a265405d81330a92120c272490d8322272a3b3c26f0ecd09c648689cb0552388c4d88271127a399450680f30d72043402a8ffd04de49a2732c0cf1e323ff2486c9b104e224f42d282a91c463ffc1378f19141a1d9e12a80eb059a188c52c4271936203cc15486b904e243dc4e5461f808e4b247d789f484e3187c506827101e63cc4154427182ba1694072803905521b8c0a3813b14a226542148da10fb627d412889e5034e28dc1388ef68c3f169401c80f305521ae412a810d028e04ec528899508521f6a2d2c10b0c7618f42b0855f204a27d430f8a0d257a272c1d88a450556257402587670b4a00e406c8085005e4aac05c45a58ece4af481289f50c3e283411a80470b4a00cc49e8f1912191d9e30f8a0d204a27d4019804705521b8c9668235257a272c0a18a4f0b4a0ec452282ab12ba1d9c34e872903a2399406052c388ae028a95ec61f141a0aa4371902513ea4b3435c8e23257a24f40c789b121a24b0a95ec0991e323ff405189b1252e064c5294f198ab6158413782731e32279230fc2a90dc640944fa92cd1c46187c4ae92df127a01fc95e89cb013609bc94c92cf13c94af630f895d25be24f403f82a90dc640944fa92cd008e1694711803302864af44f2823321254b7e2b0855b1dea279481289f505521b8c35c8ef704de4b7c04389b101e604340a1926913954b7e2e285b52286119c0ce81a91362022c4e5461f85521b8c81289f5259a1ae402592d50c3e272c0a192df25c700e40428dd901de0432970c5c50b6a0a3c0d984671e2d4b7e019902513ea0aa437192cd25aa279411985a5008e187c4e58e23127a4adc51b92d904de243476892dda52e4b6e0cf8a52a5b3037470a52d5809609541548e230ab6158401e820f1dea09bc49e8f411ffa04ec4d888031329187e15486e3204a27d44f2861f127a4b3e96792b7146d4b3e49e82a90dc640944fa92cd1c4606440d589b114a64a5c83c461fa58e187a966ca4f0ab6158406b80cb01a20354506895d127a272c77a861f13ca4b1e1378ef6a04b092c3a045a5880a1692154c6c505524b3c7d742a985522654362876125a229522d2c55b0aba4b52154c2a90b4a2832154c2a9148a409406180cf01a6032449e89cb12ba02140e480b8a04b27d411a82a9148a4b344fa80470066156c2ae90250d32101496350258b8e050c0a389cb14a20724812839d0e5e0cf296ad0471fed0aa60a992cd13ea0aa48998a0c8ecf156c2ae86090c16168452b45a594b209540a992cd13ea011c019855d0ece169452b833b20ca08e452881470d32030c96a8a4f25af188c16552d58c7a156c2b080d501a2272c49e8ef51b2d4b369668311148a18c42de8683071a3f02969c0d503bd4b1e963904714ad4b3617f86c525994b46265855d0abe133c2698a5124622932967c31505fe4b368048994a597011c11c8698a593011c02289f5062a26522d2c55b0aba101496385a514ad4b1e202929f081a4b169448a4c9e3b18f493c82f71e394b069608a570c9e4b0e528854b14b14b062ad855d200e296295fc9cb2503153452c461f8b8a16d49408f168b4b095c30f85a4a57b4a64137809aa5770ee4506506780fe15742af903f20ce293c239847b104a293295cc0ef136203cc07a897b132a00ec0268096a56f09dc77b52b582e63762807c5b5201d255e06380d312ad4ace4c780f712e94ac64bb83b912e94abe2ae8561049208aa7e1cfc313894ab601d85610abe023407c802ea557074c08452a98aba1584126822aa54f26344d08575132d3f0e7e189c0a54b4a9452d52a3a5462732952ca6d0aea27e2951c9c10aea275a950c44b07c14a7e209841914a13ebe2ae85611f5d43062e3863d21814a76216929aa4d716f42da86270c563edc12c926aa537095c92652998ab6158493b5297927a115c5275295938609c44e35293927228dc2298a3aa523156c2af8fc507c2)))) (q (q (ReplayFast.packedGroup 6 0x4ac49780d112e2275c20b896f137e08fc01a804b007e16f42e385b5202a18a494782a10f4226c4401898b0276156c2af92a11ad926c63d0892f12e2268c7fe86a70d3a051c4d8412b8096157c2b0803f010a00bc06c863b0c7a3f9c05c812b07ca0422095c5bd0b8a1574095918c936343cc4e8497b938a193c4eb496f93ae25bc4e290f30c9e27424b7c9d7250a273c2ad85610abe09447f4820f12e243cc4e8814712de3fbc019826f082e24bc0688f4125961d044e0496f8b8a3a6c49e41c9815e07244ec495d84b236b2432c5610abe012c042886491bb120c6df4865805e18ec31e81c7038604220e4c00910ca16f42e2855b22ee0722432d2850011128e0f28822891f16f42ad85b50aba168494d862a839325ac0f28f25252102be004855d015e11cc6df8fc5084600ea057c0090ab6072405787c9139902be0049285015d0f960b892b4815f002405785bd0b8a156c3d9848f12b9072600484a312de4a140e481a1034a25ea0e4d1c7250a29b420683e512fe0724523886511ba26c415789f893634abc17f83151ff2266246eca47055a284a432ca470b8a0f942de80af091e28a443283ad1425219631e855b1e3a0be443241c992fe17142de80af091e15742b081c902fe4a942ae88dc839329b402180af14263fec12189b121e6299c0a388432076266407781c9216926c68798a2914da193c53348438276210a4d2c4fd09a61b1a473c55b0aba239a4b7d285139d239e3108dc68d5b0c547d744a380121024473896f13a6471c24b80cb0ab6157c7e283e108961194497807f013a1ab439684a30c123d3480a496f801217141f285bd015e125c247855b12bb157c4ae83e10a4e25ea4aec5c50c7a156c2b081a92506069c0d0893d1d363c6c43348e78b8a0f9424b84090196010c00485b50a2a239c4ae897b031e06844b7893d087a3a6c7e2803f0ab615842af806700f2109c212802f041e26f44db80ef134a051c4cbc23f207525ee2e2855b0b6a157c938495d93462574065892f00fe115c8cb495d8a2a17142de80af092e123c2da819b0cca1f1c4868171102924f62ad855f07c1239e2ad855f2542102406584a10e4a1abc81e480b950249f453747b38ab61f22358c3030f6517d653c8a5f09a6267222ac3911f8100ee01d8a6b08ee2982226ca73089a13342678996889b2974269899a869705448354111809a03fc486403d8a9a29f201dc47908f6296a004c00912f604444d8803b031a272a01dca55022226c401d895d001225ec0638197032a28dc49e803d00fe419c13acf2b01350446088827513ea294c405803b12ba295427e8a250c7617140b28511010600244bd85bd0b6a15745278467092240fc23c8f350d62204445c88e70bea1b440ec81ad08aa11340b68381146e0d2c6ba4a2593ea294c49e803b02ca4ae44ae808314aa13f483389958daa05aa30fc4771e4d00ee52a861f149e00ec06a8a24807700ec4ca92d1009600244bd92ad136241cc512c80b139500ee30f8a4f009600244bd811113ea294c01d80f71bb2295403e8085127a4a5c068809d0d5a1cb48258a4d141b107c944461f822209d62a38a58822300244bd803b0ac2157c40589cb0c3e06b451b8275132a291406980c7141a25740258085005e0ed408881131c0a289213ac00912f6187c01d804d01ee3764042895d1016272c0638d93136229440a581df0dae1abc787847314ae2954414847b04e9187e52b800912f6202c6c989f50376272c49e80cd148a26546e282ef144a294430f8552948b364c4d88a571016272c5288a4520e5364e528880b1396052c004897b0b4a065c0ca895d146e24f4063803d00fe3f6a52bc80b13ea1542405c9f514a600244bd85c50b6a06840d181e508de403c94092971015291626584d104e927d6004897b034a272c4fa814b14a214f452c49f5801225ec0d289cb035e24f40cc89b1036228dc01e8fdc93cb0334839476780963b12355c0f71bb1187e2ad855d0c9e295c30ec61d0b41169602592ac84eb2934034c55d0abe467201ec26f04ee09d44f29299141900260048069144a042c120823d141a3c744f240098b4a293c0348a25028a00244ca80f1021a1af401e86e701ae4b3450689f51e424aba01ec0f1008a293c0348a25028a00cc2ae855f0d6e1af43618dfd080a3fdc2048a4d07fe132c08f82ff06064aa44fa40098b4a293c0348a25028a00cc026861f0d561af43b3800912ba010c34c8e230dc600f44f290f9021a26c4077801103fa243449e90a904ee4a5c96d8a36921b15842af8039249100f62d28a4f0ece00cc30f8069144a0514004895d00861a6471186ab0d7a0134085863d0ac2157c01e890d05ee043407780f3005e26c4043893d25ba42a2486c06902163c74506855b1b7a0aac4fa40098d561af40268069144a051400489e5007a200c79b89b080131aac35e890d141a169452787670c3e01340348a25028a00cc87c810d1362002400888030d3200e4371893d04e607f2486c069144a43e44d881cd21991d9e06180cb01a203544ae893d139602147bb46ab8b4a293c37386ab01ae4b34506928713e91aae2d28a4f0c3e01a45128145006637f402389f50d5601e43a046ab80661694527861f00d228940a28dfd00922934004855d0abe0ffc94484cb12da294230fc405082a10249628a508b4b) (q (ReplayFast.packedGroup 6 0x24b407a80af07da124c7e940af80a624fc269894680af0024029893f07821694494894709a63f443b0403f819a00540858ff30bea25240638927250e24c4029893f0aea015c0258803007d015e2ad855d0fc100fe00a80cd0216031c493928712623fcc2fa894900a624fc2ba855b0aba00fc0e9882a807f18c42de85c70c7a157449d836711521a0c22a401581aa1584085855b1dea00544f4812b250e27e40258039010a37640778055007e291c81086e10dce1af402b89990d5604344bf405780aa0c147b5403f821600fc12a80d50ac2156c77a801513d204ac94389f903da012c01c80851bb203bc02a8057018618ec31e81671de640dc0578999021209bc6d681fd14d6107c3708a670d86133c08e403f802a0354085812b00120f44970803e802b031c00a8513021617d406186cb04aa4b5c4b546cb92c625a432789588a27031c00a851312be042c2fa89690ab600e4061855d08521b2c4a786c912aa15d43f18e111e42256418188968d9710a43658009018e0054289895f0782042c2fa89690ac2156c77a89530072016406186310aba01340aa807b049225542ba88eb0dd21c4c8e1844b097a37ec38f89671f8214cc1f646e98dd24082365c0150a2616f42e284948d93013c9578e111e41144602a80590a21144e063810b002a17d400c89690ab6157425789011205014e2418018802b16d400a819b033a19942ad8904802b02140618015017900662ae855f1049005600c804b007202146ec80ef02164a1c2fa85610ab63bd402a8015134228044f686ab130e043435e86e72041005608580850032120c0618015250e18c42de85c70c7a15744d389891366059c2ba868306ce26bc22a88a8802b1584085855b1dea17d4042804b00723764077801908e6120c364863d0c6218ec28992870186014c0b380150171059e0e980b880a718ec31e855b0aba042495381af1fbe246200ac5610216156c77a85f5010a012c01c8dd901de006423984830d9218f4318863b0a264a1c0ee80550b7a171c34181d706ce3f04355801512fa27dc4f38a650c46014c37386bd0219014e7ad90d4802b012c01c80851bb203bc08592870ac2156c77a805300aa016400483c1002a25cc50181670d6e1c5c1f484cd0a8e27ea0b3c04b25c5005600483c10aba15d481c88a90e3200541c889e2802b002401b855b0aba07b400a816712311b2631e86310c76144c085928700a6002401b85c70ab615744ff89eb1376267c5308a7f03da0f042ba90391056246438c81d3002a0d9c0b388b08beb10ac47340198216021402580391bb218ec31e8119021206b42b0855b1dea03bc0d785f5250e015402c80c3001202f42398483003227fc4fb83c109a61446288811c803318ec31e8119021203bc085805501861b247e9811b089a0c0c00c8255145e134c51346c98216016402b86cb0d8a1b2437486d10e3a21944448a6113ce28e427e81ed02da0dac0fe4889823200241e083e92072134c2268a7f0852239a432c009137641744d9481b87820fa22fac0c3017a046402a8059001211cc24185f514be04741e085118d921c741f4410b81a6035431d863d12ae2194509804b010a00e46ec881b0232042c50c819d035e0422085c51501a6255c43280d51426206c08c800907a218c431d85b502163c9470184831e2e286c50884ef2022134c479410b8a2a04640258039010a37642e2863b0c7a042c50581d1135204242888a1b09fa044c434410ba02e042c0d689748217046431d863d0216471240dc04b007202146ec86310c7618f4959898f022226a42898a1b01161adc36789cb143213f440d816d0252074c44483831415272e2a08a1e8c3b156c2ae861c939303340458ee320f126de2048dfc936310346fe403f94520ed451d4009801243cc01f499b81ba40da4bdd0b10d3125be3d086ad1f9d0f86079903a807f00fc004855b0abe149c1f0490d92da409c077890d13791aae02686aa927b10542508e1909e5235e11989f0807f0024942803e90cb034c06689328f67052c09e899a8f43012402389f68e83008c09480b8807f441401f468f829228aa0e4c2310e823902095c0d5203102be2de85c509163f9a01fc009025602bc0e48fc5007e0684939403f807e16f42e2855b1f8a1f24211927310ca122c79241c9825615140e440af825607240578009127a18c431d854d0a9625843d9896324ce259c27288d712bd04ae05780090ab6157c4a89089250a275c4b789bf047e00d4025803f0aba15844e78417025643cc4e8868f138640544bd80d70f421b9486c898b01ee3764042928f1362092c80249b19dee27023d0c0d70e52156c2af92a1094d1a3e2af89cf0d1e034449790f30ab63fbc2a8468f92de26fc94389c1025643cc4e885a513ae273c20b823f006a012c01f85610abe1e844978085005e03bc07b898b02821a3c17f8303138a056489947a19382011c4d189d7139e105c4df823f006a156c2af80810f421a64711909507c11e864d18081138243cc4e8814d028227144c5893d0896371417780a104ee271a095c9d7139e105c4b8812b125e03443d089b1028a051c4e291d313a126c64b789bf250e270402389d7047e00d401f855b0abe1a6471189b113464a8483c49b1a50e270406e804b0ac2157c0468803005e262c077868f060a40dc4e447a1939e) (ReplayFast.packedGroup 6 0x32c60408168988f2b3417a82d3044d2f5601880cf1bf916c62e88747089e16c25e7c0f502d52cae02781ef08892b3616782f49583093c17a46ed84be17bc15e86ed22392ae63438820848f091c8c54a4d834a07524fbc4c113ed09d6834807f04e9022604480ac8b37088c2cd91ce871f099c05281731c9d089676a926d049a08941fc864b0c0a464c52684e5071e04b40aa89cb14aa12521b6c36d220209941688ecf0bc6082c8a0457b8af63642053c461014e28ea539c031006e2b44560864f159929962198e8494c3039425e433b84a20cea52cc0fb2255295e1818ff887cb3bdc37386bd216d01ae03583e48d5701ac3554a5580d6384a529c06b218129460358efa83c301ac0f04a4f80d6426a0c1c06b03052936035923c948f01ac7464a4580d63b2a1fbc06b07ed28ee0359204946f01ac8b34a2f80d646a20c4c06b031128ae0358d84944f01ac6c743c580d60f12222c06b0889131603584c4944b01ac884444780d6111a50dc06b1c511f6e03587da942301ac8624a0b80d63ea24ffc06b218d27ee0358e1082f701ac0bd418780d6061a4fcc06b1f7927de0358f8093eb01ac77349f180d63b224f6c06b1df927ae0358e5a93d301ac72e49e780d6395204bc06b012d278e0358ddc8ebf01ac3af49cb80d637a24dfc06b1bbd26de0358dd88ed301ac3b449b380d636824d7c06b1b3900be035802e80f701ac03d46e9935e1ba4667845319791ba622c86e8935f2ae455a84511565267e6508c9f08ee2c324cccac704e631ba16fc09508910b76035863905be0b741328eca931f0f3426483cb0915262630182288e1701ac214870a92a301244a8497f819a43f24bec0351c35015e02180568b0b17042c2488d81be223240dc40710351e3e20f878e92f713048fd42db85b646b20e1c1c31bc125d62ed8fa492d7175c8d042798ba609e24b1c377227d25868bf8cb092b31714877495789723d1a4aac6891f091d9e035842d04ae3882003c453219e1a9c04e8007001e1d9a4a9c3151cf5254606a89b690cb114c432494f827603c426986b51fc9250e61f83af19d124c649881b6927719248c9493180c2006c1be80ac925b03c409d8f709257177c8f7492786e242f248bcbcf08ee2f52473c4a91cd212348018f5291ab104486748cb80d641c245fc4d320e522c6018897a8e3b031c8be46b58d6a1c74058800f07d1225e1e0840707a9223624180ba9113033406a8ad8864f0c9c769832a904714cc411487784ee0282432c0cd20f1210e20784171a59209601980311515200e4018c47075a30da401c3b91f191f860e78ea48f9f07046f047cb828204720bfc17f06591eae035804d1c691e3e26e8b2b00560ffa3b3c03708a6103c741406b80d61f3a38fc6471bf51c6629384708e2711ec66246f799522afc13b8c6a8dd3115c65c406b8dee1eac1bd806a8d970e2c15e8d6f2229183e2f7860e8d9317bc6ed45a5808a210a289d1571985124e0228e6e88df175c2b8406b80d60b3c8ec44558f1214cc3c242718f0a14c43c7416781be059a0fec2491fd9059e20e8483097904ae06f841d0906408c1fe410b836e06e414d80ac80af032c84f40558c8e362201cc0150c7618f42ad856100ae00e44c581a1031e0424085894f0192263c029cef51b2e21aa01cc057002a00241e885c50ab616d401c81a1035e06b44e9866500a6273c233845111a9014e00a8057007206840958195134606bc4e9805312a2020c0b3801500aa01a42658f2f13a9059e02b8039034200540d789d3032a268c095805312a2020c02a89cd134a2752029c55b034217d42ae92870216014c951811310ed04ae02b8039002a06840d689c30192035c4a889cf0216014c08985c70b6a04ac14f89bf252a20d2095c6310c7a156c2ae8fe91b7a3f1c1968fc32546223201cc0570072005402a8059001204ac0c7819b12e203c408686b70e2e059c4e180c901ae25444e7804b00a60f944e689d51e4a0f04269827082cf015c31e855b0ac23bd40b3412b8256015c00a863b0c7a042408581fd12a2032c06489cf138610a4061805700721b2400a89710ab61f2c7fc8e111f8507f622a80568257015c09581fd08ab4a0c1f6c1e5104107f600a805513a225c44a880f1019604344e786b71f9601a43618f3d1399059e17d886a8257015c01c80c30c7618f4025810b02120f9473f410b807215842af8766815f03c44b64057815e033c06280d1002a00241e885c50b6a157402b812b02161524034853b1316270c4e689d313aa17d494384d308b24a8c23788ca8217034400a810a8257042c318863b0a92254402984ee8217273c2a58a6e80af18c431d84e9015e033c00a800900ae042c0fe83ed02ce262c2a1844d025626721f6c0090aba274450b85430bea4a1c2268a711e0e116446541fd80120f442e285b508de150c2a089d882cf033c00a855b0aba059c4e189cd0bea4a1c26892a3122d059e004854d0a8611340958a7c8217015c05780c501a200542de85c5139e26644b08a6703ca29ac245810a8257116445f410b80b2030c01f8e6d1369015e05780d100d22664533805714d502be00a892f015e152c4a540af928e24ac318863b128613a402bc4cf1f9900fe26780f50e61005602c8009019a031c08580151fe6249c2fa9287129224c4029893f078215d401f892b00ae))) (q (q (ReplayFast.packedGroup 6 0xec41d68de096fb0dfc5be83af19230eac6484ee786fe214c6144bb19b5e2b9460d8bb1154520ae2c6882a908710244214e8d8052062a5e0c13d02922f02193c647064d302612082351811395608489b6994332841d58cac9c330e6c0ed4c619fce3ed48014be798c231445f38d5989fa1fd2679c0d5008a04f484f9090980330046ae8cf31ab137065ce860b174d307e60f860b18b533ce27e853696fb214c6084b7b96fa2b92577c04515dd265e1dc899719e62dea624c60b22ca3bea617cee719ca0edc64a4809902a12644044c0b97c62be460f8f3518412df66248daf16fa302a54ccc1b153230ba681c607190f1244246843f07fd31c65b08bad19f2077c5eb86d90db63d3c3718c8721aa31c267cc0d503be1b6c36e869d12a2210a5d6c045175931b623d8cf896bb034c06a8cd296af034c7464ae596ba2d5a1adcc6d1d190afe04582bf1d19022e0458ae485c30d6c22382e10736062a660cb6907720ec46144b9b83be1b6435c90b716ce2de61dc83b116f12d260a18b4896a32d448be8b9a86a7195433a83530c81022e0458c4d17462d5c70c8c548117182c0454c6d81ae3952121c243047609046e08c6c95a30ee46814acb95a2182c5654cb9998232e2634cdc118d12f46024804517a1022e0458409189d2ec624b80d11761377e2b086409b8308c46e08c749983103c20b8cc098d308f41228c6899e733cc5e08d030826090c2d24b5d96a6182c5ae4b7d892e022c3058bb0932f2df47698efb01aa3bf40cd89970c16377a4cbcbaf18ce326c022899696fb2d943058b7c9dfb3bec06a8ed31dfa182c8308bc69dfb03545d78c6719362fac022823f082e0f8277dcc110c1630d2773c3b507723282653d165076a329a615c3c907f530360238d6c981731242d28ba2975b01240238bac95df011c0218aee95db01145764249809e092403d4c07892e312420b84092086313a5d0cbb308a62eda576c04315d92e1e0198ff495cb2d4c6038c2304722ec2550c08d03a2062a52bca8f15ca2e1c03f903e80033b4c08786bd174200046068ba314ae30ba000c7110d52103c84f800115412e865d08c2b14ae302a74dc0d51d353b8e20083ce9da705140a1813b173d0f5620783d495fb2bf45b64b6796ca0ed45b34d8f8096363a000c453000241ea765c017015932e66698413197134e66128ca9076a327263dc79700aa34e257ecc95176e295c63d4ab5956a35842068d42956b105c2048d50950f2a1c06680d515692a1e55180d118352a165428af9018a2a8a541ca8715fa03440658a8295fb2aa40628afc950f033406a80c7150d2b8e5718b649d9332541d78cac9d8b13f428b4cb599a626c46624bb19836308c5ce84170b492dc664d83af19692da65d783af17612b8e1d78b68951b2dc45b68a8d16a62b8c5b98ea588ae41b24cbc0f1082e265a5a4c149027a2d2206cc04b01b201ea5a8cb5116e22db45718f3516e53a6e0638b389d1b3c4c7868b149d0707545a781d89cf7093c12a82f89717108c5c54e6f83be2a1606680c715092e6e5f18b5117e62e6c78690609ccb07a40f5807a9cbb0ebc5f54e5b993a30941d78cb69cb3332c5ba8bbd20aa337a701cb1d184a2dd438e8bf8971703947014ac396f62b0c5908b8b17810ad615a8e59076e0ecc61b4c579a0a0ee462b4ba582862e9272ac0c915f9393e2d4926100f52f76028841b00f52d8e0118134969f19547bf86751ef52a7654e92c317b91a960698b93169e2a5c5b184571c521a944bf4bd7971e41845eb4e3582a638d2708c04f1c2138d618a8134970b2d741d88b849c5309cc0514af180862bc2710c0c9019e2a0a70dc1531c25047e078811e9b6f050c6db810e9c3310342d24e138f560cdc09a4b8b80fe2e2a708c9ff005e07bc17d4ba5828e04ec5d24b4d827a052c5a64e03802e42b26f4c5610b6a18f486b82f89bc30ea461349b1809226c254cc3b318752a4e07f813495232a6454885471525377e1db8ce69bbb191c167832881172d742d28ba68017050c04583e10d7a002c38883d29bb3020c0b54dc788a240aa235c5b50b8a11aa640c32321cd0bae175864098fb0a2c8a14c7598fa31d41218235190131d663e8c750472326a63ec237048a090463e4c83990608d464e4aa5862247da550caa1046e2a92527cf51112d28be0aa8a4e85af0b5c517494f88f6253a69cc1cb1ddd2eae11a824117552e2e915809a95bb051481d457988f615e2569cb8b1a722b742288ad29a73114c22b8d38971734d456c84591ab52ab6931847908ea2cca4cccaeb08ee2e2a003c40f000d1bde37b8aad133124461db83b919c91b2e19a86ca89ab13544884dad8aa6153c6d4c15d01d2232a6d0c55b0bc6173252ac04b14a915e6062894e87bb114420780d109421ca4393870f1c460004824428d83de15e402784270ace36a414689bf07b936760788fd2988f399c1268c469b2f2bf460682ab1835364e2da865c9b1f037403d44b1809e093403d44ad896212b403d44958b7216cc02580510929301613b883c98072fe4601860b18093616015802d05c135de1688371217135d62ec868b23d90e5e1cb879697c32f847818d089adf12bc2ab473f8d0e378a23ec47d0e7d18be345862e889f17bc12f82bd070e0dac1bc86ed1aee1d742274d5384a6096417c4ccf85da083265ec2631aa5) (ReplayFast.packedGroup 6 0x2d245bd8c7509122a3c16f411b81160ddc404826702e205cc08d81551efe2a4c6958345193209fc2d1411b84ce05dc0b8809501160dcc404901b0a96151c32a83ff19de46e4339811b0d4a3d7a08dc53d0a8e152c541901b07fe46e46288b7b101209bc108847305fa124491a8aa11b3e046c6348ec8823731d45418b4903be1b6471186d70d861b743748a9d170a03c4679811b19ea0c0469042118a8e152c80d83ff23723144404826f1a4e2d245bd822d18ea31c204ac37724be406c2dc85cb012a062e7f189f8812b099c1bb854b0a8e2a0c0458a8f175e084481a85cb0b72497c29e865516f60254748858322c230ac24389f501de062c7d88a968317152c5a485470a7a399c17f8a8303be3ec436b8a8d0d86182c08d8b4a812b14f42a3854b1506022c133837706e62a3c5d78211206a2dec5a48809012a11045958d2718ea34345d69092812b02540c58029210912260ef8cf90dba2b4465a42df99f22e9c84942118b82202492f854b0a8e46e459b8c511c8a2d240bb85c123722dec0ef86db02e20f342e585b90caa364443986bf042219d401681db05be12246868c5290e717048dc8d9103be1b6c04a8687150e0f246298843174e2f5a415c4252261022e212808b02aa13e2404c079187519ce8dc85470caa19cc2f189010c863d7c6f581050d4b2a8424883fa8ce70a842b6835122c224021ffc6770c0e472a147c2d305f1022e2a585471506099c80d853d084a0f8c83e8e9f07b644c427c850b00ea0584045828f06e63c1a147d235004e160c3a8826f064e0dcc6c2828f050602f43528ac2851f19546d086730c81022e01685831b5e0dcc78383270456022a133cbe701561824133842d09f201d42d785a917ce0a1c32a829b0c06173414a91311d59099e5f380ab17ce0a6c1438295051e152c2a3853d0caa0ddc0d68f6f07c6099c33986750c86191c2e6890118a208fc1ff807702aa2dc443943ff96c213e41928079080a0ffc09a8029045620245ae882b2126050c571482b8092011c644480995ca2e8c6208c3518962fa462781451b8d0ffe5b08b9284cf3dbc1f18b612036152c2a3853d0caa20ac33b8b4f0b9a2f4403b813902c208fc43982670b0630ac2438b570cce265c5a842678d0e199c4808b5d03be1b5c36e86a104ce11cc21f8c0107fe210c4a88e371a5a11446a442679fce099c40448738a96151c29e866710e6160c615848722ea07545ca4873920221cc57f848708012f465b0854b0a8e14f427c83251a0e10147f18901047e2e4e5a4887316ba077c36d8bd10d3921ce5a48ae510e62e8c6758c4a9057152c2a3853d0cce40bc7af8fe71202076457f882b02c22dc2415c4f917263f8c4154c5398ea2eb434e4ab3806e00c455945a9885a16a461dc07509f12f9e5f3853d0cea1a1c2a58377036e37140eb882097cf152c29e865518752e565f38b9515fd31460b08c4d9d1e419261dc37714b206da60fcf4d1dc213e2036c06d1e0d2cde0aa8a9287f73a442c1916107f600b41134291a33225841d88cec84ff07bc4c44243852209fa11fcb370486319c11f8c9a9747307c6284b7782aa2e4a439cc4d18a62e8c269887296cf2d9c1dc83b716ed30be12b8d8e93eb0a5c14181ef13e92a666178a98854b16d42e382a49817329c67383b719352e563058c0a972719540998ebd0c8e3dea488c91115312e3e190822a95d304cc8dc8134952f2a5c5ca8b9315d23a945c74aab9826182c61d431b98be2aac62a8c5b0636313a699c5b323d534ae81a91b9152523462c688d099a73a446154b499692334a693c41f080133be1418eb2969f05545a74aff97d2315462d8aff1e6a317a133c6770caa075405e82671cc120ae30485a110562dc24b4c96914fe26f453d8f3514d933ae2288c4f20562fa2615c65522c2160c615857e99cb17a42364c99a37216dc71d4c979896316c5558c5f15fe3154228925496d32da48308ae297d7413c00b818a85330a648534baf8b724642193c39b064d2c2e64c8beb16163cd464b4b87970e31025d3c413081a34aa5c3ccef19d60eac6724b7998823b241dc83b119d5168e7af8155009a2a4c32385a31f6a0ca451b85c10c7e39347714b079e1a161463a8ae51df6301c0a28b8695c72de457143e182860f822c2c049008e010c5834353804a3a3218dcba708ae2eba0f9c6550cea156c32081f30cee0d4c1bf8283052e41346d08fab063649844fa8584951f00cc01b8031151d1afe84286bf1bbd2a1e0ba817106fe08140174a83950e2a0a686c5911086340e6a084071a6533be1d783b51a192bc60248af099a73b4c5a3813f16a920ae0ea882a96e32dc4634c3b1077233ba576cd270762334a404c80915d9024606e80b9017e009c0488bc787fe48d25e0c9cb09152ebe269905095972b2c5e04b37848631a2565c13d02922ebc3058bc695672b2c5594aed83aa340c4158401166e35746a0847b10292b0e5438b491586077c36c86b921f63bf45b646e98d521cac37480a30942103c5594aa996922bbc0ef86d70db21b7435786b9213e043c52b46a595522a3430586a4955336dc543c0d3150d2a0e54380d7019e2aa2000caed15060002783c02722993c0e3748c1b1546308492a8af89dfb0ee415e8ac29dcf123420f8d029bc34a3c41e4c05853a24cc5038c0513b92df61bf8ee716fa)) (q (ReplayFast.packedGroup 6 0x56c404925f00f610942168e9100020b342a3853d012a03e40cb818b240e3dfc82f85b70ad224040458aed0576329466d8b1b24ae2af2045c08b188a0ea4781418b8126056c04a86090a96406c0b981971012497c03d8425085a3a44202832500020b342a3853d07fe46e462880bd15662a0c108822d18ea062c7818c491221062e5659092812b000480d860910120b3492f809302b601ec212842d0a8e2acc2a586871d221014192853d040a06ec788837f02260bcc174827f0ade240404a920715d23dfc3238329017a00944c4409595060c9c18d822d15962eb463a90928127062c04a8fe70316024c04a81cd0235062e404925f2036024c0aa807b084a1a1c2a585470a7a000481a8133026e45ec0118103031602b40dc81f31f160dfa0c5c093206a046e2a5853d036d0256404925f2036024c0aa807b084a10b42a3853d0002025408d8a931a56021c2db913482370554343854b0a7a08140ec81b91e020dfc6f48e82812b202492f901b0126055403d8425085a3a440008609059a152c2a3853d1506025462885b70ad2240408d8c96812b202492f901b0126055403d84250d0e152c29e8001036e05d40b981bf152634ac141818b06fe0c7c1364093a0360a148e48ab90c12024c2d48f5f0702190c301854b21022d24404842d0b56162c142800120360b3492f85470a7a05c40b98e19012a021c0cd8a3b005a418c2c48217188e1bc441a409582e605d40b886090b561a1c0df837f012a11c451d8567051d025604a82990d720aec36c8e6f1e05024e0498ab8847f240411f411b9b6e2a5a049c2850002406c3048809059a152c2a3853d03b6386433a8c5107f608b4693811b0336024c14b8a9882372d240ed86751506046c0ef86d90d720a6608782bb15190a162a5853d036e152c7f381d51571046e5a48c750236365a141c1cf2069021e04380ac82372a0c412811a84ff075415f81d884db09fc17c42678e262c52102c39922f607640eb80bd02aa2d8a0f9c5b50b8a119a055c3ad1825022e5558c3c8003022c0558000820b18f431d8e5481f727fc17b40018116000432a860924be151c2a5810502b60c940ca82050c0e122c2dc85c503e619d460f8a5901f63a8c4e541f38d0e07cc4104205820a056c27c8e91084a10b404581950a9614f430485470002199c6d58901040a19dc7f38aff04ce31448dc881c84cf056c27c842d0a9620246e88c0a840b20740f9c1d903ae31840bdc0f7240d04162a5853d0c12151c404925f2036022c00082050c0e05ec21685a90b5e49343218f5f037204146e88f4b206e12420bdc08b0c12151c10282830c0e152c29e925f203600040bd82670cea307c0f981b884cf1a1c817863505ee21ba0bdc60702f50816343854b0a8e20240458001040a42043048dd124422a62102c2050d0e241211fcb8716e2312461142059012022c32a86090ea2372c133823f0cee09b47f38204847f022c7f3823e84cf178c2c18cd320fa0a142b642059a4e081429e854b0002178c0dc8547153219d44048267053e073c6d38b07052f0a5c20b8c0a840b349c045855b0caa19dc00085470a962a64404925f040a0a6411484471056395c4218297057f05547bf42978b0a31d454c8f0d16920afc849803316cd08fe40487511b96178c2a5853d0c12151c04580011ebe05ec69385c31ba22e1c14f8f0d04fe31d40dc823f206a2d2415f8b9b19810a0e0b08c51064a31842464105810e195414c8205041604144f182e10c8109b68748281230e20ac6d042678bc6461c14f915d04ca01b2049cc7516922b941ad8d97180e00cc049417b8caa05ec6d5423f810e20240b881db02aa2ba427c84251ba2062c13f826c83e719545118105206e124477385b91e96272c8b08ea31b79062e2d181da82f70f8c4158f2881171824000901b1012022c2a585470a7a05ec0ad832509f210b4748818b01f234ac08b875112020c6c0f98c1f181507ce0ad80f9022e307c4b1418b8a9614f40dd417b8002152c29e81be8237301c049cae51ece3702045c2cb1a65000633386090002157c2ae855b0b8a48c42d4808b0a7a151c91a890103363f9c4b4408b800215742af92310012156c29e8547120229fc4a48a7b14da298c23a83dc8003099c0cb819b24be099c80d854b0a8e14f4304800108e2109427c8155183e11c4672843907be17a48a78f650d0e19541508205137e041433a91cb104100063048c1f04ce182404585a91ebe20242d7853d085a0d5404a901b1c9e055409c86030c86420492f854b0a8e1954000806d1d5a33bc102817b12b1000654186871ebe0d5404a85e30caa180c049826f0c1205c40bb91b903a2046c150826306a228941df800103be1b5c36c86af0d721bac56183d51552295c85b8bab176500065418f031812365c000840f093a126c57d8f27154d00065778a8f0d32388c0008b5b151642ac570411b9d5e195467783cd03e502567af86030c8641f41ed8589005a3c8c036408b8c12307c40483771b960dcc133901b0a96151c29e8a830116025408d818b151e01b414b903516922dec11f8282852f180c2c190631cfe1242141c2830c0e0bf45e34283a06a349c7368d0d212608460228af08317099c08d9035012a022c1bb880924be406c2a585470caa0a5c1418cef04fe180c3038e7f1a4e062c5778a8f1506) (ReplayFast.packedGroup 6 0x32603680e10c1203247ab806d0002057c0d380c90422362402a863508720cf2108c0011d3a349c15d8e588193182460f80c8828b2ab493292628193081400080c91d3a0512064c06d031e15240008e9d0c1216a403682051e4a000474e8d27047e032460180f31cb2084430582411a1508460198211156a0b840648297093e40ea102c06d0c12081416a919505310b560b080012436313214cc00103ca09fc036819b03ca0814000806d03aa3f9c0d98e7881932ad459c8d4317b2357c66a80c9129d0a5e556912d04db032c06b8b1c840b000490d806d0c12079410281b31012307c114d06504fd08160f2800100da195408d82051fce021478b8d8920ae181c31881d10aaa042c0dc848105cd0816000806d03ca18240ea819b183e484c13f411b81ca1552036c06d02aa046c87284f9084a1c62036c2850236149c18282990c12000474e811b0b5213c42aa84a91a4e497c4048555036e06fc24b82050aaa12a425b8e6d242609b411482d50b6617040369154845309b414b83d90bc2484409c92130aaa12a425b8e6d057e112c74e860905aa0c9c33c839d04520b641a9832d16561d52114c2bf1d3a08a47dd82ab146e077c03e86d91c460274244432784223a743cb822d18ea0aac5b8859121250b5674e839706aa08b44018cb705aa0aaa182c11b02be152429f83048533182460f81e50002046c29381b702e6182474e85a9037e11b425b84a9017a0afc693849702e205d490d84f1040a497c4049211242608b409c83d5075a217451583d906fe2a1c14c802e840b00cc0188a90828b181c2a48ee701b602e40138443246502467738f4d0121046e14281450a760d140008d890c8e415c08d8327037e08140db43458c120514214901b097909b633d86810c8e08161aa839c828b0004193814504da3a7480d82051ce648c2102cd890c62181c32a8205091509b61938145203602fa0a2c11b15060c9c0008e9d0c123b9c693814502aa3af4841879706222a3c19085850b52024c11f8c75068905160008e9d0c1216a40a280011d3a3b9c693832707ea2ab42948814828b00042aa811b8c12307c0af8327203613e40008e9d1012152432a811b028a181c77382fd040b16e43b64145800215243048e9d0b520c9c11f815f20360c9440481451a8a02ec63d8c03004a3af483280f304522eb463a8466828b00042a486091d3a16a4193853f02be13e42128325028a06f481a8204828b152400086091d3a16a4193853f047e202408d815f09f210941928191180603cc1028fa31de2040c3cb83111f1605145698aad10bd0816102826d07ea2b4c55683dd1176163469d446784da08fc55a84670937033c0688cd488cf169456e8bc8864f000474e921b101208b430485a9183e0794832849b036a06fc59b853b169209b4541809303be1b6c23380311692000474e8d27064d126e000860920363a742d48c1f03ca11b421484bd0a7606dc82b81d121ca486c404822d08e604e483282bf0556077c36b86af1f6641a4244c2bb157d11b62aa823f1506024c0cf917d1805119e82b81d11dcd10e617b8e7d05f5101629d8ee687ff15240e58ee687ab0afc30485a118ea1614155909303be164436b8b4515be35446b586af07a90fee1cc8d830d0218d476c43f5956a2f6456c8b911a86357c2bc8b3887ab11ec83443cd83a2030215fc2bf15090eb663a82110556424c1d68d3b080e35421d6c413081a34ba0a2cad31a0a2e446a18d35028a3dc21adc47b16690d160a182de864f2ad4629431f818e033454442ab984a2c041558c0e85bf33e484982df1a050c6e61b8ba90606303a182d08308e10c0623885e51d0211b421c83de85cf0a1c2e642e1827605145e442b5856a338216ac3af19390afe0698e20856b31fc2ba8cca853317a413182a0852f16cc914428f96ae0d6a142c609183d09fe15a8d3884db2afc56f860b15b108fe5ba8b990c162e42102cd5b19ba182c6b441f7860a3fe20c5cdff02d5046e304855d0ab649bc40540f998ae3352049cc631849022e1738e9480031a1c41085470236056c04980f9022e05dc0cb808b0a963ed430380010c12062c0e88f5f058e16a4628832509f2122c21285b90ad208fa08dc53d2036024c04586070002046c0fb81d12272021a0fbc0010236024c0e8817702ea05c4343808b0a9606fc1bf85470317181c24684911dce01441e68a111b35046e04981750d0e022c2a58fb50c0e000430486831012406c6288635059a046c0cd82f716f9046e000808b2036182440482cd0a8e152c7da8093166e31447af85a915060aec5b48bb08127151c000808b0236181c0fb8f17086e122c8b8808b0002046c30381f71e2e10dc24585810a7a0004045811b0a9606e430381f71e2e10dc17e848b016e012c3438fb50c12075c33a839906fe2024628809303160be48b185650ace490a049cb4903ae0e6433a8607086e122c30482c708963ed423986550c7e0b4c16a89ff0126089c51d83c307ea369448082bb18462bf465c8e3683ef152c70481d4823714f42a3808b1f6a046c0bd86870a9600048ba81bb0c0e19540ea81d7009602dc33a839906fe044c17489b7131e19020c5c65505f2391472f40958bca11b2049c1d5009602dc082864103ee1732045cab90126152c04581951fce075407b827e811718242a5901b0126))))) (q (q (q (ReplayFast.packedGroup 6 0xaa24c2c2ef23fd26060ea8788909b2134004497b8b8e18f41b28dc5106e1ecc4b4c00907a2271c94989391fb226b24b3c9ef0466280a4a1c6d9122a388c4998a1310ca26a24a0d2411495248e31e82fb0b8e16d414f883684772504946823b13bd1ece3d989228d1f250c34789d092bf002401b909280870124021895e92c7156c2b08fc706ee3c224b0c009081e104453349599302404a4a7c25305e9250e0a6814b138925069468a04807700ec1ec8966924727440a0898a9243011c022898c922b08ec11a89da92230a2c7ce48bba4fe20f2458c8b1138a04fc4c548b1827a05244c8484f8bfe213a43ccf95109d1fae15d87ea8fdf18d41678f7c8dd31ba445546818d02320a198c3350fdd0cae198832a90e710241f5885f9d321292427c62d1ec218aa426c40708222972196c64d0659212e0a3814b16a5210e11c89b0906721e48f348258b76390a34fc47b1e1d0f5611d8241046a319214dc3d50d3d0a1e143829b0b99208e01789eb24712056273805113d9136e06584791e1d135e26d84d6850b011436b86db0d860a1434e4085810a11d423c8b2e8d3f2e9434f8141168d08be0238c78845b08bc1168025101701c405e480388f211d45894801866a21321d8c3b117c91e5e5858c948aef2a7c5f7845317e50e262c68335071215da3b8c38d23a2372471c476d866a213a3b5c4ad1781079e34385d9243a38f4164901b03cd09ee2e982b904ba09ea3aac5d90d16197239dcf910c2202642178e968e3309847c74713859e0be2378c92112451bae0ed8a9303b11ba6184888e875b46ec6c383ac866344a419846d59a2e2f2c2678d1a8d4b10d439d45c99286343a2dfc5b90b821892248c5bf0b92124234fc3d5174a2d62340c237048231fa33cc31f018a2c02121c243058911ae00483d108d519de31e929905f519d61b58ffc83e307c493b467388463a7a334c4232261186e040808315110ec630d83b11cb9186e5f683b917f5041e4d981068c2b16e42e086288c1f176433142e78c6618fc17345e9859e0bda2f1c88d004e42621d3c5bb0b8618a2055c3a7187202ac61345e1a4a632a41d58cb68b6f0a0c36a8f0e8b6703540698ccc8b53358c5ef84d11a95169610082f48b4702a40764391872220022c8c5ef0cd2141a2c2c84106d622aa1d9c6150b090ea66e291c0874f0ecc1d483a718210ece61483b31829161630d857981ca02222b6c0c71c4e3c3a2b4c5b90b8218aa2b2c9ef2042280a139c27310650b5676d82d4852325841488c308a2712ac91d44b7801211642288940891f16f42da848f0c4912ae21684290c59127e0048413080e298a24ec009128e27544c289bb14d6122622989c888db0cd4425446780960144246446193961242161c12f073d0b0616082c300f5113e300914b0915022e127808a8887020c202443f922a367221ccba115350c6e5af8ba906363fe208ec6d70db21b0c7118f2d0239109607a8fd285bb18f416e400781a2001a202c0d5226d0ffe06892c280db3aec03640cf819e38a21fbc0e71f390fd62e8844e87b314c4411411f8276047a1eac14316990eb630084aa873b09446674397887e25ea158c5f305610d6e1058ebe86ab38b46a3435380661a7a1a2c0cd11610c9e32483f6860b123416a849100a22842173c21f06590b861be8f1685bf109485942d99006396a16ac48d09ae0a662e285bd09210a5e20f83fc850b000c7e9428381062f3a11fd1751ca6143a108c2111aae2b6c2298d368453375c3b8860e84230844567845115ad084622b84591a61081606a80d317e503260ec8c8103a9024e5a980f317c501b6733822f05a60bd2000c00101920814036815b09f23a7430382fd08864394773901b017201b40d780010a7e056c27c8425064a43943048e9d0b52202460f8ab31506024a102c001019201b40ad84f91d3a181c17e85b920ae484432e83ff1041046e06f8e7e821706b413f40c9850a01b40ad8001019206840d7921081930004036815b0192484474e86090b524394693880909f210945598a83012614a480d80bf0531024e0498e9d243608b40bd8bad06862b2c63a82de819301b4000853f0346079408540918a1a143c3198dcc810b0d6c69e406d80023a74042809100da362482b863116ee074c202406d8c12307c00086091d3a16a4000806d010a046c06480910a763f9c1478283180608fc8be8092823701b40d4809081931e5c75e8b3723c90246042815521ca00042aa8085009a01b400081e51d7a33ec3cb83110056008c0d380fb00aa000474e8d271e4a05143f94085810a046c10280011d3a1824064853b0121032614b8085819200041088e79000201b408d80e3040a02140cd80871dae2082042c001042203240428554842301b408d8609232a0b5208dc0c900da000408d81b304223624323880904510a5e29d806d040a000474e8d271e4a14a414c411b8192000414b8e7900da0814064829705b20004042819b02171984410408580023624318860700da032408d82050caa0b84042810b0ed90b860008d890c6a032421486470c0e415c036811b040a3a743b580ad1cee0e7214bc00100da032474e84f11a4e0b5416c849708c2112c15d829716e90b66000855485ab000403680c90236182416a842909790b5600080c90aa90a660a28814852f144c665892d1779) (q (ReplayFast.packedGroup 6 0xff4265899d08e604f40ef813d0012103c00a86dd050a1cac2c984a48087001c53c8a7b001229a42de85b514be0f0423a80430c1218a44398575250e27f2021c007053e29ea00bc0070ab6157494e842d1432411c1dc8a2c8017041400586890546056430e84bb096a12bc25c8623003220a400b89d1139a27542668fcc802f3f040218015109a002401b8fcd0552113422c86ab029e03dc6e280171c2608c43478a23212606b4024893e8087213400385c50c76142c00489591f9a0aa42268459008601ac0889241128d010e00381b71fce005400480370aba15840218821212607641188b8f14390aa62ad88c0854b114425342a3820a002c3448fc1000e171431d8159095e142c53c882911c90a7e2ad855d0de1002e2ae855b0b42002c1878a7502b208ec0048411002a09ce03484cb0e6908ee53f863b14ea18c42728a63099a23ca0acc0070aa104160038552813f15742ad85a1000e0c3c53d409b94fa001e8068006812f002401b89d91502280c2b2801512e2104c37192ca807703ac21489fa80170c3c4eb4007812e002c003803b01d617d42a0853b013612e48fe8a76813716d432f855b0aba1bc454040978362002e00385410b6a025c32f853b007617d40058e3d105216f425c80eb0c6219ec2a1863d0136147c0da806b013e3c7417c887a813f294c7e08255047601ec3ff91b707461fec4a0409b800e15042da80970cbe0a7c01d4097807649e400385410bea002c29d85b51c7a006425c80eb0a8629dc3d2884d12b2095494387ab007225da01dc0070a82150c935800b8a82084a003c00b08d616f4003853d0012156c2da855d00764a743128a8114de252c22989de8077002c2de80070a7a14fc2da872113223edc2ae855b05b5002e0d780070a7a16f42da81b30016156c2b08ef50c7a0bec94e86251065002e003853d036614fc4c840078b7a18f42da85290a3e001c2a281ab034a06a40f481eb03ca294c00582130c4a00ec17b87ff137500ee12b91330b7a18c433d8fc10b8a18ec31e855d0ac226bc272848b07460cac3ad803b1019002e2e385b5054626a2003c00b000e06640d881050a522584004809b02b21a3c04f826f250e26fc04b89cf125e270406884531819025e2948105000e06c40cc800b02b2027c3478961012e25a204fc63d25320bd44bd40978ac2157c13787ff054a044c127802f012e01f400483d11fda0ed43048a291faa027c49b41599fd2056470282a502264b6404b409b8ab61574803809b0d1e49d44b4409ba53601cc7f482a51c29002e00381b1020a171c2da82a3033214a44bd8113012e002c04d8fe91445026e2da85bd0c52171c151855b180a37841db89e08017171c2da82a3131a258400486310c7618f42ad855d0ac23c2417a9047084213944b791290016026c4e789d113aa24bc49c89cc8137002401b90930f66052c82d8997142d002e48a88d713b9001e2948527020a001c529800907a218f400582f70ffe20dc9498860801714a4082800714a606d4035800b12b2002411d826f0136273c7ae892e84770024318863b0c7a18dc2ae867723463f8c19e883709d2397c17f8a3d12f228e47a489928137005413790cd0136423a109c30f23cd026e7f8809b125201fc4a6409b9c463fc404d89288017171c2da82a30c7a156c2b0800b05ee084c41b82728017171c2da82a30b7a002c314898f12462782005c63d0ab6158478482fb1fad001e2ae855b001604140cf823b200e49e44ac896100124a1c72082a9139e001c49742a9802a0a84023897322fa269a150c01512bd08ee93c895912cd002e0cf81050a3e14a42de85b505421a0c4c6896112c608ec005863d05f20d4a005c9ab131a258400492b10d7e284c499845300150a8617682a10b7a156c2da8561073a0aa43148de100120c3c5368987129212244de430f8ab615741c842a98ab615742d0904708421a2477c8fc10c6218ec272849d0d5a0c3c0eb82a8893b25bc0048feb131a25644b0803703be250c84942a9a4821272150c5bd0b8e18f42da8e7706ee0a847e382a90d0718a42ad855d1f7e0e4648089da85db16f42ad85b50aba18ac4e482db8b420bb445d41058a5206cc0d78105053f18f42ad85611dea0bec43741058a52147c29381b3035e0674529863d0ab615840828f1712b6248c41b8f09131e0bda082ca530b8e16d4052829f136e041451186310b7a054c1288f0106861a0c09482db1f820e444a0495b938e25e44d6871d12b5259e9438966935316f42ad85b50aba18ac4e485a113512786235800907a2156c2ae9293147e277e46888d293b7156c4814967801229bc4a58967000d25de004803712ee27624e4c5bd0ab616d42ae862b0b4229da4e2c45114dd24e62298efe84e718f417b87ff08d600241e88a0713c224e49498272938718f42ad856100a526fe4df8245047227ca4dfca31046e280243dc5b50cbe156c43d49bb906e29024c8c99113b126a64c788ba93470024203840f14b525de4b3909292e3050c0a489769177171c2da82a10ab622ea3d2d2870f410d4e4e8897113461e941a946bf931a258400483d113560ee44bb8fd500150bb600483d10c6218ec31b855b04a20bb435f49919322287a4cbd017076e28d24c8c3b71481263e00483d10b6a158412890d6931b00544e780d713850aa62e385b51f72) (ReplayFast.packedGroup 6 0xe2a0f8c5dd03e10f868a3927722660bd21e9c6890aad0f463448d6e876320342968818871714a44898529104214a4447838b0a3e23f429388c708660e44374910310820e8e2ea8d78872314a443742ed93960fcc017425ba3c6075a01dc03b1c5d01ae28f85270a520cac035825b072223f41cd8f5f1f6a231c48784330ba222ac48588e104c217b4917425b8a3e14a447e85270a52096c32186031ebe37ac48783810be60aec44788ab22b20cd41308841060e21bc10b858920fa3abc482425b8a4e14a4176890f111e22ac1c1825a85db149c2948175073246c48d983fb03b2075c16388471e2e0cf46e288530a822a0c5b28c1122fa0ec212dc8c7111e22ac48584330ba20aec2fb406b8a3e149c294825b00d6247c457891d119e0fd442283870ba20bb4114891b10e901ae294890f0746096c294852700d50ece10182f480d7231c45584330ba201aa1d1c52912250e7637489128567233491188bc84b7147c294832b0a4e05d41ce891f123a233c2f782b3112a446c1ca8ded04b6099417681b3058e0e3455891d50b621dda159c91d222a1ddc3a386f507161744176922f236a23a424b82b3248e21d2159c25b0b86172c27682b2873b14a4487832b0a52149c28a839d2356244c2f788c714ca23ca1cec5290a4e244c463888f222a1ddc3a385d1236a125c346855687233e5c0cf917a86ab0dbc75a43538c0a3a847cf83f924a2130c4e5432b8a522082189c9e5157d0c3e04690c885db0aec48e42eb87b22042170c0df1cd9001e00387ee85bb001c26b4287800e0a1a121c00704850b6e00382ea8553001c2bc42a5800e3e22151c00707650a860038f7c851b001c1464089800e022214fc00714b10a660038f3e852f001c5224289800e3cca142c007206109d6003831284e7001c8224249800e138a11dc0071ef5084e0038f9883e7001c7c541f1800e368a0f3c0070b990726003864082ff04b440a41598b76170c31241118c0e1182082c72b0949029e44283091139027e77c873c813738448834043881e010a04bc52f0b21022e32881e680d717ec38c40698bf61dc2005c5470015017e04c867880a7031413a403d86d61bb201dc5dd05b900e622d8668803309f40f840178512022a00ac465014d002e2148354801314b426a4007a01a002c00485bd0b6a00ec00a8017002a001c00c803b0016002401c82a88033162c005863d0ab61584941829f00a64a2a003c0150076002c0f28009000e00644a484591009006600a8009000e29d4208800b250606844c38019121a11442658a6d00d208ea003c007001607942ad855d0b421d54410403988b212dc2a6894a803300ec15440158072001c01d800b002a027c945803d00322512021c45301a241ec71284a6807b270c00540158012001c53884110ab615742d080150c1229a401e894508a6034425387290e4e1c3c711874e807b1574004800714e21044005855f0342063c4c189b901e625b4265908714be133453c403b8016001c00483d103e6153425a8212802f152c2a480170c4a271402140398016152c04d4019800e002c00482a908a600f453440178aba156c2d0800b0a961524216848e802b002c2a6809a80174034003855b0aba002c6c987550b42005c2a3830f0012275c53a8015082209cc0048a750822005453f8a63099a1cd200bc00b000e1d540ac8017061e15742ad85a100120f447fb800703e616f42e289d714da005400c84730916283412440198aba157c14b800908a215742ad85a100bd005e003800907a207cc2ae855b0eaa16842da866514d229e453d811108a625141708965053211e42ad855d11d61634476400b8016005c2a389d90072005c005806b095e006424f85470b6a16f431387a50076025c50d82311466052415040978c6218f42ae856102b6055478e817f255e025a035c54700d5010e08891e68073005c2ae855b0b42002c2a3929d24d5005e0058009006e0f442de85b50aba157c00b80431fee0414918841f141a0ff427b803908e60a6414289d7139e262c14f8451094201143148e170e5203740e4869d13f622c2142c00907a20a6423980391fee00dc2de85b504920a7c3148e17250e03740e4892113f622c4849424980120f447fb8a6d134211448c041118aba156c4ef405f8012156c2ae805f11a2298c53f83c12096466c1e941058b8a16f4245863b000e142c2aa8043002e002400586310ab616d42ae8105053e1a243148fc1050a12dc22880e314d6239427b84f509de092408892a5136a13f448c4285800e00241e881f3055104162e285bd0916001c00483d103e629b45318a7f08a211d445b406b853e479a02fc0090ab611444694043802e001c00483d103e6002c01b85bd0b8a18ec2ad85b50aba4a742d0842d0c5626343048689208e49347e08231049a142c02189cf13aa27042078451054a011c394871b0d3a22c4506848b139a0f0423a90a30a5e22e2021c007001615742ad929d085a49341299047002e00241e881f30086283492282991446294478b84b70551010e005842d249a093411880750aba156c94e9047002e1e844d1863b0c6213e42778a23000e00241e881f3008606b425b88c680872634004803712e24ac402f903b07c21c5400989ab07a6044425b4017800e002c2ae855f13a629a400a801714f6010c918841f141a))) (q (q (ReplayFast.packedGroup 6 0x14e0298bf9033a066455f8b75019a36da052d07f0315014e02982e9015e3f7455f87e9015202940fb80b9163907de02982e9015e3f7455f81af0e3a2dd2057c16500a614a401c8bbd009a09bc0578b75036203dc0a78ec3221a37146548db1059e27c43f640af8a4e09bc8be809d819a031c55f8f171639014e01c8bbd00a607345fc809d16ea02bc0d98abf019a45f20c5c3db198502be01c8bbd00a6074c2f0409d80722ef402981d303621782029c1dd00722ef458e809d17f202bc0d8805319aa14ec0ec838b062209fa029c1af157e00e45de8dc50362020c66f840508f2052402981f7193902be04e81dd1c05027601c8bbd033e073c2f0408d8286110a01cc039011a027466a853b19b2337c2678c25031606640d7831317f102760578039011a06bc55f80af0072309406a813d011a077c36c8e23061241ec04e8cc3089641f46658cdf117e095a184c039011a020412bc19917f102be01c8c2501aa164a01cc0390a7e337c66c84cf015e062e80e8b74815f069401cc18b16ea33740578bf901ea00e466a8cdf09fa16d40d08abe8317337409d80af17f203d408686c10e8600e466a8cdf203a3b14269844b08a20c22057c0af031a2dd2057c0af19ba00e466a818b163a04ec078843e815f00e466a853f031a337c66c8b75099e1054057418b807233540c78d45157e11cc0c6849b16ea04ec078818b1996102412b819319b9095e22b84a1234e04320c5c18f1a8a121c0c58cc3083600e40c9846920f9062e0c68b75027600e466a818b08ca063c55f849b07ba337429f8cdf04ae3362232c4731a8a2c7423c8cde887f059c209cf3b2155062e2298166807315242a18cdf19b233740a084cf0072330c208803f17f21cc4009873708b2059e0c78abe8073337c2a48cd9099e00e42328b74807300e42a48cd919be03a40ab8bdd02ce063446e8bf9007e10643e4859919c1059e66f854919b2133c0a0854319ba2c740c68bf909fa1a1201cccdf0a923364665840b02ce2dd40c68cdf0a9233642a18cdd0232139c2678bf909fa00e428784a282cf133c057408d984a04f40228cdd19be154c2aa816703162c7406f843f198600dc0468b7502b606540cb8a55157e08c4066897f08b2424c36c8413080e388c6708ccb1da2144682c86f6811b023409e80f11f623d0c06686b7157e1b0c0cd876109a6178466581d1111910fe0c58b1d0b6e14442af843f16e916de26584d319960f0c84c455f81be25fc55f819b206e1782288c18b163a023409e8cdd02b6065452a8abf046200c4066897f0dba3d1466584d3136204740858ce0831704f466e80c723be1b5c36c86af1c46062c55f807f215241a4824844b08f60c26661907d1995062e06381950b25059e5fc80f5184a337466f84fd02ce2afc4bf80810315059e66e8bf919be13f461281190b7a059c28d920d09524704413800105d5059e66e8c2517f210a466f8167095e13f42de813d0a22077c45f90290dae332c36784010abe05b474e830924f5144661280c71fce2c720b3c4fd14c211cc0b388bf0b6e332c2418b1c82cf03d409e80c7163a059c66584d3134a003c28845bd99be04f42658425213a1b1c3668b1d00fa1c0c29a8473219116d624d80810b63115c351809c88bf3714927814f01ee013451085531b2a07940c68eb10342068c2118db1059e32a47c982a513e21fb422f89f683ef0bc437b417182c210a40b880c3019a031c4d98abf163a31fc0ca81cd03a22dd45de81f7196d05c60b88bbd0fc2073465b8b1d1eda0abc63f417182c205c408b8593a0c22dd2186c2a51b890ba6510814b029204f40a18cd9193a2ef45ba8ec3221a0c6418684d90391095e267893c83db09644d7410b8896095c12c8c9d04a631ac1268c7f03ba0ba46618459157e07b437386bd021643ec5ba41ed9e2e09bc0f690f485d3112c2c9825704b2327403885150dce1af42d082e916ea43e485b8bf921c22ef2174c2571442096403a807903ba45748418e9f0056132c08b827f035a065c1748abf17f207244f284df177916860ee85528b27095c1298c6b049a31fc0f6823103fd16462c88b231a0211dc67e45918b222c7c23a8b208b2311e4636446188c22f0a15cc91715e50ac612e82b9056115e629486871b19159603390ca81c7038c488456197122a545c6861f15cd157e707850c8abb19d4658455b96120c0c57a450b8716154a276c38b0aa113a60268e5089c70e14656427987ea09e226bcfa1073218d41ba911e89ab174c15e81fb8dde1d1c0fd42c383b20b0c0ea447f818e035423f44b782f606da24ec49d224a23021e3c52906ea0f1a24ec49d0a521d54462449d893a21841c68dd70eee1dcc3bd86ef0e8e1bf434a84b70f7a09e41a244b7871a375c3bb874710c21b241a2cc93107109e62f785d306d6097c01e82bd069e09e41dd8611077a08f420b81490689127e2948754893b2154294892b1135123e0bb925a87670b4c1d9448990c60fd443e41fb84f207ec32d446b819611dc35a446582823ba2230c4d1099e33f222dcbe11ff22e5a226c42d0b7e0bf21f9c1550b0213e491f842d0b7d0f66255884e87a71804643400987ce0022175c81705d6205c1ec852f101d0e2e035838b0d123a74035838b07a21a24328851f0a520f4c25c840111fa23cc470890b0a5a37da1e9c06b07a6) (ReplayFast.packedGroup 6 0x101c3538b2d054e028a029c05f009e2c2402c8b2505e22c0c1198035009a2bd409e8051166600840fa80a51672425c02940a58812424a029c0531659017e02c8b2505e22c0c0288b33009e2c240268af500c601840328067063e034c0ca803915ee017c765826f1dee1b84361842509a62d0a02fc06100ca3c1202cc04f009a2bd42ad810f00b2037c5754059823e2a2401880511666018c010806500ce0164580805f014a10342038409168a2cb459c83db1e72112c5818957019d0296087804f009a2c2457a813f014a03d41da8af7032e2c9a02cca89009a2bd409f8051166606340d28af7168201645a1411f834206b458083b5164d043e0268af500a22ccc2688b3d0996497a085d1ff15d5033e0278b0900c2019481086e50d4e033c083c2cb0071037e775811e817708c411a803901d6188416540a5846e0c0c249409d8c2e090a02dc15b221a3b0c07b8dc51b621364152405981022692029c049006e101c849403980722ef402c805b19b2051c5ba80f7029a32740a58c25013a04e402981171ec607940d081a3249e0b9414e90b519520d843f6405b80b200e45de8a2100b630940a48143193a2dd407b80bb00b2016c6128149193a00e45de814316ea03dc5528dc505de178202dc1e500a6337404e8bf919be13f42a48cd500b2016c09c8039177a0294265816f09ba332c23a853510221d24473871b214a41fc8ae8cc2814b02740298cdd17f2337c27e8059027200e45de8133026e03bc081850d020d027604e80a51849027604e8039177a03fc02c8053144205240a185a1193a2dd405dc4df015f136413940a580b2014c66e8039177a06343e7818f16ea2c7455f814719b2152466f925719a9027601c8bbd00b204e4029834b242101660298039177a288402c8cd902aa0294612809d17f2337c2aa80a9163a031c8ef86d70db21abc35c80af039e32dc05d8a9301be11cc23d8ccb1a4e418c32583cb054a05c416c40dfa0d202c41578abf001a31fc0ca831516ea402c64e40bb80722ef404e8bf9015e073c65b80a5184a014c02c8cd919be15540548b1d23be1b5c35084cb1c66332c23d838d0a7102be01c8bbd00b2336404e8bf919be014c0528c250aaa02a458e91df0dae1abc38b86dd018e03fc0aa8edd1eea132c665847b0d6a41a440d840d157e330c670819b1042158c33140a9839a046a04ec053014a309401c8bbd19ba02a466f84fd015e15b458e80bb03a632dc06f809d03be1b5c36786a102da0e1c29b40df80a6337c0578cdd09fa05940a9816f11b1027661280cd157e00e45de81d3144212a42408485013a0a1c2f040bb80b2336401c8bbd02aa02a40528c2500a6337c057856d163a295411880df19ba13f40b28a21017608fc25484830f161e344038ccb021633842069093013a179c41040af80a6337402c8cd90152337c27e8165014a309401c8bbd144211cc05780bb163a020c8ef847b0dae332c3678f7501de05aa05dc15501be3c9405d802319f636d46d881b709b20c32057c47300a6337402c8cd90152337c27e842902ca029401c8bbd02aa013405781d301be043c0a9816f05b2232c4d982b521b623e20a9c039177a014c02c8cd9014a0554908410f89ba418c0138f44815f11cc0298cdd00b2336466f84fd02ca02946128039177a2c740ec808323be11ec36b8ccb0d9e1a6c26e8d2724ba05ac2b982ff06420c440088c7f0d020872054c0530aaa02960f2805919b2152466a8cdf00722ef405484dd199611d4204804909ea014c66e804d014a13f45fc818d021e2dd46a28033163a09b40b384a1225a1c9c1188e23211a42ac55f40a580b2336401c8bbd0152137426580a5015e2fe2087c7cf091902be2a48cd519be332c23a840900722ef40aa80530a6a1d243a5871b08d6429483f8b1d1986036c86f900122b9029602c8cd90a92335466f8039177a02a426e8ccb08ea102427a84cb02aa014c66e816502de4284408874911ce1c6c85280a48153016466c8cdf0a92335401c8bbd02aa014c66e804d06962fe427e80a916ea03cc0578fa3026e00a4222810780722ef40818cd500a6337451085b5157e069c3fa82991f0502be0e38b1d04da020c23c8995016102a601c81071779016601c8bbd00b22dd405480af020f079488640af80a600e45de805916ea02a427884cb020e13cc20880ae820f014c01c8bbd031a33745fc8cdf09fa1ccc386851703422afc22c80af88be330a02cc4f100a6154c02c805309e200e45de804d19be153c6d68ce1083202bc265902717f203fc3f081c112a632dc63f82af02362c72057cce1083203a40298cdd00722ef41a58bf921a203cc27e90270d6e13343678ccb083a041c0e380ae820f054c7d1813700560c64083405980b2043a0b3c45702cd02a6029922680b313c40298553193a016455f864f19c21af43738039177a054407080a908561f6c258825318fe408463540af9bb22c7202cc6c10e72193c35c86d90e861af43738039177a02a40578059019a03142798c25163a132c0e385e319be133466540af99c2014c66e809900722ef40ef8c25015e337c5fc84fd0a3102be215815101d21f6c258825318fe31ac77b81910ded02a6278854f00a7014c61285430a7e064c0d481a50356336455f8b750936051c5fc80f319522afc05486bb1e6d02a635386d30ab9)) (q (ReplayFast.packedGroup 6 0x78200fd1ed003e00846c58e8106fa14ac88c4137809600d4031805100ca019c09b85fd12760d0427c81ab03ee35520f0c0511a86012c01a804f00ca019c2d38d6103c21f8a0d6c1ad0f8d07de028804f009a350c5ec8c8d09a21ac20f0c4770aea32320d6c085034506ae682847719fd068e0258051028904e61bc875d0d9102163e8804b00a21234031806100ca019c294868b0d0e02142a584f91d520b343e987c10272068c3e682bd0f35068e028804b0283022c66441398d16018403285291d520b340258051091a018c02680670bf214c409c912703aa47841c081750fba1e7c3dc8dd7057a0dac12f87770fb213544cf413984e2461425f877d0f221e041fa8782810b14a40258051091a018c030804d00ca019c2a884e703ca021422a8794810b014402684e70f121f340258051091a1e140308051009601340328067010a2cec15c84d11a7e126409c90bd0b56353430582cb199104e60288d3f00962cc40a081a70346158456a80f1082504de028804f0bfa43aa083c60900c2019415d8106810b021459f40dd8c9218143ab8ed52326093421684f7026e12b403d8e49221e037490e8820826f04dc76a8757049a192430291931cd213dc2d784ad091648642dc8e670ae104de76a8757049a192430291931dda089426184f70ed5042676a8757049a13a409384ad06a5022e58c847719a101b608f806d06d21a1c3a2406d823e04e404582c70356047c084818b026e3ed426b88a90436216c1bd806c8117022c08f41ab826e0e0c084833507761c1c37e8e06821306ac084808b0357062c0d4c2b7107d065e07280ac82e3430c42b41379f6a04dc0c5817110a1062e09b80cf0d0e38fc00081370af2033a0b8c1370e7e033a0b3c52323f104e63438e9c826f13fc084411f819e04267da86550d123a746c48def1c7e18d431981091c7e033c74e8607023e07941e8411f895e406c4048513089a169c16285dd1c79042625784670bae40b4723859f0b3a1a440f083d30a1607440e98c2f1de6056c65e8109052e272c140827d247e0eb483e846e819f243c09c89050002047c7da86070caa223c3e881e5019e0e2409b886f12160f148a9864304c63a2209cc1391209054e4478389121504fe4ff81c8827304fc09c8fb50712242c8eb8ec7005a454c437413f9f6a223a09cc11f1f6a223c09bd159108104ce2c5860d243101b60368c76823f22ac09985150c0e46f41cc8fb5236205d40f281d703b205ec0db811f1e2d04ce0f283991f6a46cc19e90570d120e4414891b1058d047e1cc90571ebe181c7da86891cd2033c3c7817503ad043e22081770ed1042e621818f1591037e0ba83fa819f12a405740bb8bde174c15e825f06f200f43ae873a815f01ac2a840a5857a028e163803881431ddc384405f84ba135202ec5ef070e09e46ed405981fe3ac2029c0f7026a439c0574035806a2c9c02c8b2500a626145754053809a2bd402982ff1ff1014e02c8b2500c601941a14035806a2c0402981a115d6013457a805d0352493c0c780511666018c030806500ce017c1378ecb089624b45968b8b01421eec3979203104a211c01c40a186d6017e01a8b0100a60684575804d15ea01740d4924f009e2c241f287a31606082c3f2405d806a2c04029818f03422bac0d4836900b22c940278b09009a2bd4031801f00ca01741f28b03041a392c2f3805f1c3a1eea02fc3631cee0c2c19d405d80a60da4031806100ca019c1378ecb1ba61ec2029c05323fe2a2401a8b0100a606945a0805d165a11640c68af70c360164592804f16120bc443b8b0280bb00d45808053031a2bdc30d8a8900b22c940278b090042019c02e82f116060f6c13b844b014101768ff80539512016459280511666013c584804d15ea018c00f8aeb00ba2c0c029805f21a62d142ba833b0b0e1eb202fc02100ce0f7c575804d15ea42dc35e874d009e2c2402e8b0300b22c94171813b006a2c041b48051166601940fa8ecf0ace2d1411c8575081a2f542ca80390c1248b202ec27707c9014e596804d15ea04ec07880511666293c086403580a22ccc0278b09009a2bd400f8065027a014c01a8b03041a392c137805f15120c7c8ff8aeb01462cb41e080a5047201745a2845301762ce2052c05116662cb4203804d1ed22bd2051c0511666013c58481f50ace2d1411c840d1ada112c2b2405f80a600d45818065003e083414583b7007100d6029804d15ea04f40288b33009e2c240318065006a08cc02f8b2d014647fc57583e5216e09bc35e8b8b12a22ce2051c04f1612014c0268af5151209dc1f2810a80bf013c5848233006a013457a813d00a22ccc0fa840700be2a2418f82771ada1a641f284591c462bac5a08fff03322bda02fc05f15d6014c8ff405f809e2c240268af500a22ccc031806100ca019c1f2826f1d96112c496405380a22ccc0278b09009a2bd4031806100ca019c0298aeb00be0c7c0698e9b0072029458183e504de2e2c0518eca814b0144599804d15ea018c00d8065051631f45c580a3889624b4596405f809a2bd40298aeb216e1af43888033027a0144599804f161200844218b4500be2c0c79c88971659017e0268af500a62bac85b86bd0dce013c8108b0880a7013457a813d00b22c940288b33009e2c24010806705e22c0c02f8053151209dc95b897d0dca) (ReplayFast.packedGroup 6 0x143411f401f8016345c0f2910d1702051c0198ef11f460d2c5ff8d1b1a2a105400f81f5164e020c065847901621acc34e823101ce3c0418a81ed1a1d007e0f28fa301fa3bc2005c1e50a7e346468d800b06962ffc27e8fa302061434106400b8a92345429f81511a36132c27a84dd1a26102423a800b003e00e406b812d01c201444d98259190a34743058575094a3a641f7400b83ca33a426c84df148604c40158023001603fa098cd1b0a7e152468a84cb09ba344c521812d09b234640a88131031e08d45ff816f1ab104b668c8d7f158d03fe29f8d191a3604b407f8bff02de13f43b640fd81b61d02073cce9046e0904122823d01fa32146548d1d18de039c6884189a21a0624761423b877200e207ecce9047a03f463741ed855e32120c4c2351b8905760358552829b3c5c521828105260a147f340fd99d2290c11b8241048a3214654825d1a3903ee11e909281df102c2088d1307863442073ca4301ce062468b80fb170203bc674815d03da344c07e823b1796134480e40fd862e15ea07dc24f148603f47c340ef8312345c0a68333082203bc011802b170203ec7d6828b158e09c468a827708b2150c68c42779eb20f5a138cac71f5a09bc7ae426d882e105468e81891a2d055e0ab801a84c7436c2c3817a84bb3ce4015828c84af0bfc0904243818e1a7a11fc4fd044901660e08058843b020406885b082e30e1c12f8430827f21f4740887e814b07942854097814a04fc11f8175012d04fe31780a4812f02943178097103d029604b83c710d9025e80880970d0e2174052883c812f025c892886a812f0874304813f107a241c0b88433012e23c415e85d30a5242ec1c08dd704521ddc2c589010e8e3b5427588da847f3b941058d76812f17bc04b8e8502ca14546bb4209866e082456642358c9a0a92051c6090576028a0b8c2330a4a08d40b8823f065e3a9c43541718a4a179405d8170847f430c41a4235a24a14942f28eab10d5017e1b4805e846723041198899224a231a119c233046a2322119c2330d0e231a119c8050466486c4418e9d0712230a020c2d10082491a09cc5ef027108d611a88c6846708cc4624235a3e20dac1a288608467231c6ba8860844b23f410ec20d06f621a2106c20d11fa42f447b420d8a5223f20f0c82503c2445a084c3f901ba04242734121827a38c409040dd87f20372105c5410a8a14f4057413f86e2249c8b98d8a814b1824052400b801604fa087c00b021d07de00582ec8077002c01d4111801604420f0c00b1b5107760058822838b002c16040fb801603ea0d6c00b1cc906ae00584ac802b002c00a41a380161c2a0c4c00b0ecd061e005895c8307002c0c141378016291a085c00b1475041e005912081e3002c16b409d801625aa048c00b031102160058a2680ff002c8b5407b80161112036c00b0989019e005844680cb002c50d40638016282a030c00b13fd01460059032809f002c0c3404d801627c2025c00b13d5010600589e8805f002c4f1401f80161d7a00ec00b005d006e03d800b8036002c00e801f03ca1e2200fc04b009a260200ec04b003e002c028804d09ce152400e401b809a002c025801b003b07543c3401b80360074299801f0a921534028804d1aca49646a7401d80160104005801f003a150c2948060803b007c25484af0016018c00e8065009e045c03389310371019e00f84951fc1019600583ed00c3012c02681d50f2501560cb81b680831e14025804d03ca075201ac5e50175002e3e880350a2a0154345804f00160102027c01f00c2019c861804f23dd01063bf81770f51002e3e880350a2a0154345801f0016059400d80410952125424e91ef0866006c03280970f5d0196028804d09ce1e9a020c4fb0fa200d428a80550d16007c2a68051009a002c27381650036018c030806500ce12f4861806d06ea0df45f59127070201fc02087a680ff14bc29887c280db019c00f806121c612f202ac01f0016018403385530322198c3078dd3009d002e2a3800a80831ea42d680410f6a1a9490a4041869e1e6201ac01f00a2013401a81dd031a064c02a806d038a1524273854d00821e22036c051009601340858b831a522f346918b2900fe0314078813b09a611ec70080b080ab0e3400d40358f0e05d43db912702ee059401a85290702006c00f8051009a1f7c29d84e70a021f5a01ad1270702015403686ff0d26006c028804b006a39243ef85030f8d00d6036801b0cce1f7c346803480db1c043bd801b003e0144026806d0a8e1a2c27380850a02375c3ea40859bae1f72036c00b0aa50156893838100aa0d3c3d4879f065e1f7a02ac055006b006c025804d006a31746b38bdf018e14c409e81df0dae1d9485f400b80c2197424a800a80ab006c00f8051009a151c27385010fae0d3c3d3832f0f39006e3e9801b0d0e1f4200dc7d300361f42010c51f0121006e00d85290bce415c02a806d1ce2198200dc01b003e01840338e2d0979006e29490ed10ba498432a801f00c2006c010806500ce12bc25a85ff0bb2183c22481e70b4e027488b404f892a12f2020c051009a16a200fc085003e041c0d184670f89007e23381ad0f8202142ec91ed003e392c033802107be00740318117009600d4028804f0082013409b80cb08ee26645e98c8b1a5e31cc09d80f1081e08cc81d4137826e)))) (q (q (ReplayFast.packedGroup 6 0x3adc0c6811506ca3dcc0428361220216ec0f09117018e253c0d640cd841e442a017c2d103e200bc065c2031d72441a063c0790856108c86b8db905e903163178820816306346cc825105ed021616880eb003a480a038c2d100e20bdc0b082fb04a20192038c15b00ca0b440ad808500e2151c88b808384b2253a038c15b085201c432884f880e3020c16883651b660634038815b010a10a41d2805b0a8e09fa054c05b0659021600e81a28107467c1ca839905a219642a4853b096a491c0ba8e2f037616ec2e182a8803b0954560400d85a20bd41ca83991c5e00340e5827f049e3bca006c175248e09a413585cb0b8616ec75a811505a20e641ca8e2f1f060bd432c8083058e49dc1fb806b0c4a159c0ea801d026a0924006408383ca09fa035c0eb1f39016e19b83390035014e0e286f880a305d40dd404f8a523a04431404b853e06da024c023005219340bf404587f2037427340338d12082a018c1e502b900ae28a82b311e610cc28a85fb1d09007e1bf88370005004608c8460800f18e4003400d80960f3a005c55105ba122a002c42d0961000e00580051796000c80e8b808017002c00286d48017002c61f804f000a2f2c00190611701002e29f8d191a36152468a815f000a2f2c0018b81027600cc022800b0d6e1af436186cf0d421aa43b0900909a6344c20f81e503d606b4118800d031e2b1c06883ff1bfa105c13685111a39003617f8d191a36000c0028bcb17fe06f427e828302da2c9c1a38f2508e60e0c29b8d0f0cce0e82005c0051796000c85b8b808007000c0058005179603d4008800d1a2a000c0028bcb0a92345c36a87ca80231b143688005179603d400181a1158e02040088d1902d613f468d400d8006069468c8005179600345ff80f50006346c27e81a1043a2b1a008c1a5000500360c68002801706345ff40038016000c2658d1b000a2f2c26991711a25000e0028bcb187e04f402781df0db2388c36b86c30016056c83981211fa62ffc001800d002206640ca8d190aaa2b1c8248429023a3444225867309f2112c83e8d1307c6362c8ae802d0db21b8c36d800509de1924485801f1e9e07fc68e908b18dd007e17f8231043208ac642400b800a2f2c61f86d50a16013c12b4005800a345c2c0800b187e013c0028d1702aa00c400f8d130092016c68a8555081201440bd8b37026a014c5c08bff0056077c71b80330ada1b5c36e844b21262c9c38b872b22ba08c42528d110782114c1f58ac70b1e03642168d1c80a3344c2048049001630fc02781550062007c27c9083085a344468e8037078201448498149028633a45c0831501ee32141318527035e3d8c2ba8ac70ade21cc22988d080a3091411c805080b7001468b815500624392028cce9062a3212027c0d500a23452002c031003e002c61f8d1b09e2052c2ab850b0aa601ac02884bb097212bc07080cb0246077c200801b0dba344c118840b099a0012018c00b187e00c45c08143009e155c26e8d131a2a132c204801f001630fc9698e370dae112c38b90a520ea34441df915c8063013c68a800b0aae137468984090092136426f8c3f01aa155452180f700b609cc6e281af025e33a416d8ac700a631bc01880fa809f002c61f8051009e345c285855300d6052c097864d024e156425c84af00ca3e4c1188d11006e104473181f52125013e0058c3f00a2290c29d8d19009e016c042800b187e290c02d8b810286014400f81df01521b5c36c8b270d5e1ae4058800d0219013e0aa84dd1a26132c097804f00a705540058c3f148605240a18ce900a62e02028c0d3019a031c0288ca9158e2c9c254814c809f007c0058c3f1a36077c36b86dd0d4214d427e8bff039e07346878b270d6a10341568d1d009e32a200fcd1b003e031404180e509ba14ec06b8d1308f62c9c0e6808481cb002c61f84730106014406284cb1a2e142c2a9806b0c9a156425c8f931a22104439a40d7803e020c06284731a36137429d8d1308f62c9c79282e103790316239800b1a3603140708cfb01ae00ac68a906308ea344a070c50b0aa601ac28f871f05d5035e00f800b018a40d429d81b8818b002c00f84731a3603140e781cd1a1e2c9c23c847b1a2a344c20e840101962cdc29d81bf055e03946428223145d032e285855300d6048c2cd8064818b002c61f801f170211cc5ff80f300a23ec2042c00b0371020e0058d1b1a2a155c23a85811a25014606680c7158e3f9c593401f803e053c07b800b1b8a0144285800b025e155c2a9806b097612e40328e1b159a094c8ee40519b8a007c0a7800b1a36290c2c08d1308ea11ec68a8b2703a629542e4833700a5007e521910d08e6346c00f8d151cc62c9c23d8d1309c2062200fd10d0016346c24b84751a2613742ab400b9a36014468a800b08e611e459381c71ddd002e00f818d17fe002c68b80511a2a10540d281a11a322b1c22b80d1231e41e200fcb810016345c0288d15082a007c2658083204e2ffa041c00b00a2064c2a74051803e132c0058d1702a2150c68c805117fe07040c68e871702063c0198147158e020c11984591a22108c7c940838896021425484b3046235140fa8b272152031435388d51b86344420c840b01de0f7c68e8d130b320ff2028cd1b003e150c68c816502de13f4106401f9a360d2c5ff81e51f46040c00f85431a32) (q (ReplayFast.packedGroup 6 0x2ac0078cd7199a2fd4663847508121294392872d0d5e1b7c26d81df162e050c0e98b6f195e06c4009c3ab1945003e19581e5007e0e2c04080ab025e016428f86090096052c0ef86d70dba1b3c395800f19a22fdc6648415094a022c0e98cb3002605b41c388fe802714a4293891308e600aa007c32b03ca00fc04080ab0296077c36e872b00b218240078bf317e2105423a84a4801f0cac0a581df0dba1cac36b803f00b218240078415094a11d403981d319560eac64f81b122fa2daa007c6af065600fc0f2838b025e012c662840b0486133458a88f503a632b41c386cf0e2e05b429883e9001e004c0b440ab81aa0a3c049ca8303a606cc6504081865600fc0f2838b025e147c29380590c12012c6108c1d18362f8c20a8081182e41f460c8475099a23d404984a5051e2a0c0e981b3182a37c460983490162227a049d07d1832306c61087290e4a1c6c35786cf21ba136c007801315f205a40e98387182902065f18c1b0156024c0d780811545024e20a8b530126212c112810d12da1af42968104815704bc1478a8303a606cc60a8df118260d2411288a50a5e22b201fc32b03ca0164293809f07160bfc05581d5015e2e7460e8c2117c6306c20a803e815f182405780bf150606bc05c40bfa05204845fb84cf17e902e606a8ff916d902c63009219089d02be5dd8bb71772035420a814b03be1b7439584a7094a11cc23a8fe7176a41f421c40ab8c1206640ce8a83053602ac5ce8ff916a502ae0ef86dd0e5602ac5dd8bb71772105425384a5087211d483e8bb481573fe40908b6f099e2dca040c0810085027e29e8038811f2aec2298cbe80e70504401826680b3082c01c404b802200e2019c0110d1900760dc83a90375004655c8011003a1a243438153121d00463438011115601cc34386890022180c3218f5f070200740198655121e223c04782bb0be60cd413083690b0a0c1c437804b06b6085c0f2805904260c9a039c6870d12004400e8073011f243c447834d115501ce3438689003a00442c283690c86180c06780731d2616242c190f103de08841a88427005a1d4c1ed4073920a3abc437405982e6456a025c2d30195007655c801d0d0e1a24487401d803a05940f2839b0df646e42f586870d123d7c06780110066012c00080af092e242c11288e100b223ca025d1b9073646bc097830f0096454445592210576138a02cc43507ce14b423e8506809731841878f52803b07941cd86fb23721a1c34480cf006607640eb916918c204a40dd81b71b8a07cc17784c91bba009c016880b131100460558ab902ea1a1c03986891572033c008803303b2075c7f391b322bd00460f28010802b4514587401180e6004400a804b066100567608330802301cc0088ec1002a004400e804b86de0634062401d813e004600a801122f606447cb40118096005403980111d623bc402c81010c8a48dc1b34011802a0cf402580730a96153434480330cce004400e8d7d0161007606d80bf0172181c04786f28023070c7af8df502fa05e40c7819106be04440088dbf08e208941198211003a0ec2008c4e700221644407404b83ca005200ec6451029005600e801500e6076455c4015957201cc060917b0d1200cc34380cf03ae3f9c25b86890d0e033c7f38015018201cc7af8645237a170c1b3863f009602bc09584e48097191401986550095030603980c720ee05d406040c78d0e1a240198175023615440008830802300445e18bc5099a2efa055d17b003b05d455c401581a2005416880731d9a0dbc2dd8f97003a15ac40e409f86de3e5a00ac0731ebe1a2403980c701a200cc6f98ecd0b76170c1ac82691f4e005417882c70fd602ac6488c28802b05e41688355037e44f404f8251010e435c00a80cc81a305d4063c0731d8103161688eb681630b1c3f5879680e70e6455c407185a61692026c10907f203748eb848d09ce3de4276402f8c2618640f3401d85ea0964885401980e2006425582d1001a20941b28db30c5a15a432c801d05ee420416e8555247e354c832805b079a3a2a00ec1990aa9006600c82d1003a01c4039819922020d9401792032036194402680f109be07548974073801a1552017c2d1003a3bca00cc2d105ee007400680190bfe19f403983431df2451c1b685dd005e18946cd85a680e70b4417b801d2202451c1a1401985a20bec00c80e30369006616882fb05ee007400680b11be636cc8a382c5003201cc7ca8343048e03c48918556816300342ab91a505a20bdc05891ab0cb2007404284c1098600344cd82d505ba0034168801d02fa04dc0838145102502c616882f713360d74199801d001a19640388161010a15542848343064a0bfc6e7848d05d6116a042c27520c901c62ab800d85a201c40628085001a03ac00e80c705ee12e405840c7822a0192006c085001a031406380d1222e36cc13f84bb0972016c1d240d1818a021413f8071085612ec058c05b0a15021606282d1097206b400e80b106ca445c0f0894e801b03141688697248e021488b842b001a03a40f08eb701a20bd2006d247010a031488b842b04ca170c2dd869704fe44f40c3800d096a279a006c42b0cb205d48cf800d227a061c0da8463011103160628541096a153432c817522020a8c0dd40d184a6055a063c6891bf6031c03886470a15031e6fd864705a2) (ReplayFast.packedGroup 6 0x234592400583ca0e2c293853b0a7a005c00c81751fce074c01884cb000a02f4061833d100202ce5fe8c3720e62f22002c1e5071605d4293853d0a76005c7f3803109ea074c00c833d0c12009c012802300fa02cc1ed912b003608c405c80070c5a0014021c31b01f20ee402140b987b62a3c19e8dbb185e45241fe8bad16920c6c55a8889212500c600c8809203613e405e84ab00460b1489583730369005e0f2817503b2075c0aa801720360fcc01880bc802f079400c81751c1a076478b825b03ae055406f84df09b2196400b81c8814f180405b81f6802f13d419e82d9002e30bc85780a680872b140218cf6814f0cf440080a7071a33c204ac385071a0252057c39b0011012e0bc90fe808b0424022403783a63822018c023030a04d2004c011237e012c33f8def2436382c057803103ca057401b84f10a76349c48480b90012221a05cc9090436237c0a2822d0171002628a86330022486c448800922da23ea05ccc8f191611d4646403782ba155405c80370dd502e618790c903ae008c873404b802237bc0258031802246fc0008031007d02c641282c902b100661b78018815f004482b40ab86ee480417d407b80f60094287843b036e11748a1861481370094014809a801f003c1ce40a7801e249204fc00f114502660078866812f003c4894095801e22d2049c00f06fd023e007883a8117003c4774081801e223a03cc00f120901ce007890e80d3003c485405f801e23ca02ec00f1081016600788aa80af003c470404f83ca00fa025c00f1061011e007886e808b011406e87571daa0494276824d035500fe0078820804300440bb80208027003c009403d801e161200fc00f003d00e6007811e806f05540ed402f8bf600ba019c1550541005630180111bf1004e3048032801f005424f800f002600e480881a88057056c8724013802614a48ed9011058d005600790110145004e294800f0cc214a4009800f0aaa14a480880130056005400781a7006e25d41808079245a00e401f886c806f069c2948013002a003c2a783e315a600ac0254013802613ec04b9011005614a4007813f002a229c01b84af096a005441e823302e2236a01bc02b002a00dc483886d10ae00542f28529017620f201bc233120e21b442b83f51079004e1128037007a4044007851d249e1f9c28e800f249e338c3f88015001e147492780472022338c0258013009e19c40b887f28027004c41e404f801e147492787f88097003c0274047801e148201fc2bd107900f601b8015105d00de0078e6b044900ae0078de2802b1dd4007c00f0d16082c00888711256241a007d0110d16082c00a90bd001e20f200ac37b202220d4007c00f06ea1a2c10590bd0056240a007c00f0d1600540158881066a082c45990bd06d235ca015c00f0d16082c01b86cb06d242f401588a6806f003c00a868b0416222c2ef912523de2122007c0150d16082c0088597070e097c01b85ef057a375c3bb888b001e42f201bc38704be00442cb8347002a1a2c10587fd0bf619ac3bb885123de430c2e780a702e247cc4438167112500562fd838d002a00d6130802f86d6360200ac02f0d160054105885b125622ca017c0150d163754892882c802b1a2c1058015217a17bc1c68dd700be1dda00ac02b002a174c15e85ef0d16082c01780351bae08a43bb87730ef6163437787470dfa1a543368497006e00f412f833f00ba026421780950f7d00de37785d30d16082c44d88a92226192c1b482b104f602647a94035870e430c44d402f871a0fd42e982bd1bae08a43bb858b0b1a1d1c454921f0c9601a482088a08057338c04b40158d16082c00880131baa1fda009c859006a1222007c5d306d207ea003c0070a8200e2003c09f007e0cac0f2851f0a52149c02c860900960e2c09780070332067c0ce81cf039a2a0c009800f20fa123403988e3002a2394610401591ca3292009cca11835003e0078c2115462be48378c16801f3c2c007872d0dbe077c0a5814316dd003e25284a7002a023c23c83ab1619001e195803f03ca0e2c02c85270c120204007907d0026052c0038bf3040a4b4c20a86dd00561cac2bb84a6800f147c195803f03ca0e2c0978129001e3b7c0408123000e285401782a5022e2db438e917d01262c52017c32306322de2003c51f065600fc0f2838b025e04a40078edf01020164304852720fa004c0a581230aae14a406a841503be1b6436e8e230e561294239802b006e074c0238057000e192c201400788e604bc0948edf054a096c0458f151eaa0f242be802f06520d5c003408b825e04a476f82a504b60e9c30a911b000e0dfc2ee91e90afe091a02bc31506320a947f190530e0a1002023ca0f10ca24d2003c123025e0ca4003825b06fe09bc7ee8ab1075e2aba01bc0d50c12077c36e872b094a11cc091812f01da07641888321006e3d542cd89ae806f03545398c75212600dc117402b81aa18240ef86dd0e561294239907d024604bc0d981af1fce07641888323063a0c842f4802b18ea00dc5888479197d00de06a81df0dba00dc8498057008e2c12015c4211e2a3d541e5859b003607242d186531411004e66b8ccd0b6632ec5fa8f0b00561294253847908a62c5c55b81d30366004c657402b8e4e1cb471186df10ca077c55b8143035e2dba007c0810656079401f80590c12))) (q (q (ReplayFast.packedGroup 6 0x5841aa8009004a016400e805c801300240098046801f011c00481e9022a0ce40b1803e8013011c00781e9000e0024285400f808e056c0b08355001d006600080c0802b000400c400b808e002611280150012002c016805904c2017401780248043079401540158012002c006802100020dbc16880a9014a145421e802d007e0794923804b04d2042c1f080cd0106033a006c02d004a08cc21983a300b9002e1c68024801300fc006919f00120054005801700ad002e00081e52412132c23980b9011a00a45248d251886009c2a880d5014e0b4c00582dd086e20ac6918d1f078200ca014c001011a0794904853d00721d8c8b78f9b025e0fc401481da801b00fc0f28381002a0034293853d0a8200e4119876322de012434b812f0866139c00b8057009a0fc4014802b02ca141401286930ef2379c0344029800204bc05a80a70036016c1734017a39a0092006c03f0702005426581e5004a005c2fd800d005200c417f812f0a6210d40508c5917b61c8c23f8120801b00040f2836f0d2e05d4025800d00a23f9c02080c909d900c6000838100520b3c01a809d0115005e00081e5017202340268551006e13d427b801702ea0744014864d0061005e0ea8017016a02dc1b7801b00521934037805b048e087c389811303b9005e00081b90376044c06c80a7040201c4125825505a6096406781f8802b00fc0f280250076005400b81b902ca140402f4017804a0ddc1b7805d002e016201ac0250bf6023c01a809e802b00fc08a800103ca009402f80150bf602e40468e850aa210bc17e84f880770094293823300be17ec53240398a7a15141c54033800241d4204885e805b000401680a3001e0b3c04e8078805b013c28a800101460ddc00791b7041201942aa400980120252007c009001d00ae00482c2805300241cf4027804e076a011c1e50189005602180572446017a000c001007d004e1bb91b68003011c000805700460e3c1bb8013044a05dc8ba8f1f021e35ec03684c70406441c1d980150156035c71a8a4c8027008c00980590002015c0c58097070e0794014875d0ede47d46f3805f008a01a2014ce1f046610cc0c580970052004c1308058805308cc2e885ef227601a403c86051d5e04cc3a840238026016400080570316025c1c385ef00ba00f415e85d306f20fd409c8d710eba0eec1de91790c210006000805d0046004c02c825f0ba610d47c880258012025a000c0010012020404b91150eee1d1c012806300f1000601182cf002601640008097070e485c3bb874700f2018c03f924b0465009691782328047001c1124013a206004a00cc0730031008634b803e803b0e1c00bc25f005d00260008008802b00b404d4003807a000a003c04f000d004673d8d5300e9001e00391e1007d001e003801500ce009400890c90be200fa008c067004a147c00380150aa200fc0bb801d03a9001e008803f002a019c28f80250aa2001c00b801da03602f2003c03f22da18cc32b80110a3e1544019809100ce00b400a906302ee143c2e092510b9616e431f911103a60c840fc8007003a06ec80d8088803b147c0498201040e004c1798fc900f5001e101801d052a001a008c51f002205548724011807e00540c18553004a432400b803f039e143c2e5850d0c7e146c0c18029154a004401280210642048c0fc80231b8a0bcc03883b300260192011c1b703720a540cb4021873e05ec03380250a3e460c0c0918900a90056247803e80030054000803b007d005601f8015015e01a41c48080801302cc32a80090022030c01f80c7073600e431a86330c8600ec69380210a76406c404808501a60b14058807705123f2473a88010b220262010c0c3007e004401d81e50aaa00ac01f8011018607949098021007e0044061800903ca06dc0e88555037e011c1bb80c70c6a0be403582bf0736399c0e78643007200ec693802304760aaa011cb49004630cc5cf8c2d20aa2d52011c1df0db21ae45e490b716fd008601f8011018607942aa807d018e00e401d8635017e008405986551fce484c011808703360bdc0234087819206e472b82868047021c056802301910086010803e8147011c881803e80e70dbc00640138026028a00cc01900e5029e0538072800b0014039407b80f601ca06bc60903f90036006807280a7014c03940d387b201ca068cd6f00e5033e1d380728197166c03940c79bf601ca062d22500e5030e32880728183407c03940bf92aa01ca05dd20f00e5027604e807280cb019403940b98c0201ca059c5ff00e502c62ee80728153176c03940a5896a01ca046c4af00e501f625d807280ef189403940758c5a01ca00cd103248e00640f180b080df0b3c054401783ca005a025c36f0095010e0088096807700241cd8011014900c62488304804f38242a8401782ee0762003d20b036d00160ba81e50716149c29d853d0032037c00b80050076180401b82df03aa3c5c1c5853b0c0214f4226833d000e13e42658801186e22240594007871614ec300853d089a0cf403a815b228e15a4003862d10f248fc10a875907aa0c6c4008bc91a0a33cc67b400583ca0e2c293853b0a7a005c00c833d02ea18240188fe703a6001403b807500de056c05e81b5004e009403e837307b6089c7798043000d00c619e81d51b8a16040a2846d17fa342461b8b7f1a0a) (ReplayFast.packedGroup 2 0x440014005800246ac0024015844a00fc0f2800b0aaa14540128057071a005a009c00103ca142c326812f01960e4a008c001011a079406884f500460054004819f0362008405a80b700360184008400f844a00fc005801904660094023805f002a14bc02c83870cde1dcc6f2800d1c550026023800f02b6)) (q (ReplayFast.packedGroup 1 0x2340048065002614ec0f280bb004a0e341128057001a14c46b340038002003c01f81e50016155400280bb002a155c27a80090172014c16f8397003e) (ReplayFast.packedGroup 0 0x380470002000c007803f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24859 : (runProg 6 (evenMask 217) (s24859,get4 s24859 0) p24859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h58 h60 h64 h78 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have good : Claims4 f s24859 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4977 u15 15) u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z892,Z6442,Z892,Z892⟩,⟨Z1816,Z7386,Z1816,Z1816⟩,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z180 1),Z5427,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1105,(R Z6710 u64 64),Z1105,Z1105⟩,⟨Z2007,Z7586,Z2007,Z2007⟩,(R Z3261 u111 111)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5774 u42 42) u50 50) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R Z6945 u64 64),Z1347,Z1347⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z7720 u111 111),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,Z3596⟩,⟨⟨(R u78 Z635 78),Z6150,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z7136 u64 64),Z1553,Z1553⟩,Z2659,(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5019 u15 15) u42 42) u62 62) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R Z6492 u64 64),Z947,Z947⟩,⟨(R u68 Z1854 68),(R Z7431 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2904⟩,⟨⟨(R Z253 u14 14),(R Z5536 u50 50),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1125,Z6780,Z1125,Z1125⟩,⟨(R Z2052 u48 48),Z7646,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3359⟩,⟨⟨(R Z518 u15 15),(R (R Z5855 u50 50) u62 62),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1384,Z6986,Z1384,Z1384⟩,⟨Z2382,Z7774,Z2382,Z2382⟩,Z3651⟩,⟨⟨(R u78 Z689 78),Z6226,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1602 u96 96),Z7194,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R Z2713 u124 124),Z4175⟩⟩,⟨⟨⟨Z88,(R (R (R Z5155 u42 42) u62 62) u106 106),Z88,Z88⟩,⟨(R u4 Z987 4),(R Z6566 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z7455,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z333 u87 87),(R (R (R Z5666 u42 42) u50 50) u106 106),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1221,Z6831,Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z7665,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3420⟩,⟨⟨(R u4 Z555 4),Z6006,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u124 124),(R Z7033 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2494 112),Z7821,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3739⟩,⟨⟨Z732,Z6298,Z732,Z732⟩,⟨(R u1 Z1663 1),Z7242,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2744 117),(R (R Z4516 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5353 u26 26) u42 42) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z6642 u111 111),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1963,(R (R Z7487 u64 64) u111 111),Z1963,Z1963⟩,(R Z3207 u122 122)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5715 u42 42) u62 62) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1282,Z6886,Z1282,Z1282⟩,⟨Z2230,(R Z7687 u64 64),Z2230,Z2230⟩,Z3488⟩,⟨⟨(R u68 Z592 68),Z6078,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z7087,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3830⟩,⟨⟨(R u78 Z785 78),Z6362,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1763 u106 106),(R (R Z7291 u64 64) u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2785 117),(R Z4674 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4996 u15 15) u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z6456,Z901,Z901⟩,⟨(R u4 Z1825 4),Z7412,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2859⟩,⟨⟨(R u65 Z207 65),(R (R Z5465 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,(R Z6730 u64 64),Z1113,Z1113⟩,⟨Z2022,Z7616,Z2022,Z2022⟩,(R u112 Z3298 112)⟩,⟨⟨Z436,(R (R Z5779 u42 42) u106 106),Z436,Z436⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z6970 u64 64),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z2328,(R (R Z7731 u64 64) u111 111),Z2328,Z2328⟩,Z3619⟩,⟨⟨Z641,Z6170,Z641,Z641⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z7155 u111 111),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,Z2665,(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5035 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),Z6510,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1862 68),Z7435,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2908⟩,⟨⟨(R u78 Z268 78),(R (R Z5546 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u23 Z1134 23),Z6787,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R u112 Z2058 112),(R Z7651 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3376⟩,⟨⟨Z531,Z5958,Z531,Z531⟩,⟨Z1389,Z7005,Z1389,Z1389⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7791 u111 111),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3691⟩,⟨⟨(R u78 Z693 78),Z6246,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1608 32),(R Z7201 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R Z2717 u124 124),(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5313 u26 26),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z6588,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z7462,Z1919,Z1919⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z340 4),(R (R Z5671 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1232 u87 87) u96 96),Z6852,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2131 u106 106),(R Z7670 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3427⟩,⟨⟨(R u4 Z563 4),Z6022,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1450,Z7042,Z1450,Z1450⟩,⟨(R u112 Z2498 112),Z7828,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3753⟩,⟨⟨Z737,Z6314,Z737,Z737⟩,⟨(R u65 Z1698 65),(R Z7247 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2749 117),(R (R (R Z4567 u42 42) u50 50) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5374 u26 26) u42 42) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z6658,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z7510,Z1972,Z1972⟩,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u68 Z378 68),(R Z5730 u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,Z6899,Z1320,Z1320⟩,⟨(R Z2238 u111 111),(R Z7696 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3495⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z6094,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1500,Z7109,Z1500,Z1500⟩,⟨(R Z2607 u122 122),(R Z7851 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3866⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6378,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1787,Z7305,Z1787,Z1787⟩,(R u117 Z2789 117),(R (R (R Z4911 u15 15) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5004 u15 15),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z6466,Z914,Z914⟩,⟨(R u4 Z1833 4),Z7423,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z214 65),Z5477,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1117,Z6742,Z1117,Z1117⟩,⟨(R Z2027 u111 111),Z7633,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3331⟩,⟨⟨(R u78 Z467 78),(R (R Z5785 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1373,Z6974,Z1373,Z1373⟩,⟨Z2346,(R Z7747 u64 64),Z2346,Z2346⟩,Z3637⟩,⟨⟨(R u78 Z681 78),Z6190,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u23 Z1568 23),(R Z7162 u64 64),(R u23 Z1568 23),(R u23 Z1568 23)⟩,(R u60 Z2683 60),(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5052 u15 15) u62 62),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z6526,Z970,Z970⟩,⟨(R u53 Z1874 53),Z7440,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z303 u15 15),(R Z5572 u50 50),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1151 23),Z6820,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u112 Z2065 112),Z7656,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3384⟩,⟨⟨Z540,Z5978,Z540,Z540⟩,⟨Z1393,(R Z7019 u111 111),Z1393,Z1393⟩,⟨Z2415,(R Z7805 u111 111),Z2415,Z2415⟩,Z3725⟩,⟨⟨(R u78 Z697 78),Z6262,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1614 32),Z7229,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R Z4308 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5323 u26 26),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z6610,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1935,Z7475,Z1935,Z1935⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z5693 u50 50),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),Z6861,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,(R Z7675 u111 111),Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u68 Z577 68),Z6042,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1473 u25 25) u61 61),Z7056,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7832 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3789⟩,⟨⟨Z745,Z6330,Z745,Z745⟩,⟨Z1712,Z7276,Z1712,Z1712⟩,(R u53 Z2756 53),(R (R (R Z4584 u42 42) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5381 u26 26) u42 42) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,Z6674,Z1087,Z1087⟩,⟨Z1976,Z7546,Z1976,Z1976⟩,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5755 u42 42) u50 50) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z6910,Z1328,Z1328⟩,⟨Z2242,(R Z7704 u64 64),Z2242,Z2242⟩,Z3536⟩,⟨⟨(R u78 Z626 78),Z6110,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1533,Z7114,Z1533,Z1533⟩,(R Z2611 u122 122),Z3881⟩,⟨⟨(R u65 Z843 65),Z6402,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,Z7336,Z1796,Z1796⟩,(R u53 Z2809 53),(R (R Z4938 u15 15) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z6478,Z926,Z926⟩,⟨(R u4 Z1838 4),Z7427,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2896⟩,⟨⟨Z228,(R (R Z5522 u42 42) u106 106),Z228,Z228⟩,⟨Z1121,(R Z6747 u64 64),Z1121,Z1121⟩,⟨Z2033,(R Z7640 u111 111),Z2033,Z2033⟩,Z3351⟩,⟨⟨Z493,(R Z5823 u50 50),Z493,Z493⟩,⟨Z1377,(R Z6979 u111 111),Z1377,Z1377⟩,⟨(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62),(R Z7765 u64 64),(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62),(R (R (R (R Z2371 u14 14) u42 42) u48 48) u62 62)⟩,Z3644⟩,⟨⟨(R u78 Z685 78),Z6210,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1595,(R Z7172 u64 64),Z1595,Z1595⟩,Z2696,(R Z4128 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5128 u42 42) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z6542,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z7444,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z328 u87 87),Z5655,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u23 Z1186 23),Z6825,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u112 Z2073 112),Z7661,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3413⟩,⟨⟨Z546,Z5990,Z546,Z546⟩,⟨Z1423,(R Z7026 u64 64),Z1423,Z1423⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7814 u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3732⟩,⟨⟨(R u78 Z701 78),Z6278,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1623 32),Z7233,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2740 117),Z4392⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5334 u26 26) u50 50),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z6626 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1942,(R Z7483 u111 111),Z1942,Z1942⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z5709 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),(R Z6873 u64 64),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R Z7681 u64 64),Z2219,Z2219⟩,Z3470⟩,⟨⟨(R u68 Z586 68),Z6058,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,Z7077,Z1481,Z1481⟩,⟨(R u112 Z2506 112),Z7838,(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3806⟩,⟨⟨(R Z755 u111 111),(R Z6346 u64 64),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1744,(R Z7282 u64 64),Z1744,Z1744⟩,(R u117 Z2781 117),(R Z4626 u50 50)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5404 u26 26) u50 50),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,(R Z6690 u111 111),Z1098,Z1098⟩,⟨Z1986,Z7570,Z1986,Z1986⟩,Z3255⟩,⟨⟨(R u65 Z418 65),(R (R Z5763 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1338 u122 122),Z6934,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7712,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3577⟩,⟨⟨(R u78 Z631 78),Z6130,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1544,Z7119,Z1544,Z1544⟩,Z2646,Z3885⟩,⟨⟨Z859,Z6426,Z859,Z859⟩,⟨Z1808,(R Z7342 u64 64),Z1808,Z1808⟩,(R u53 Z2820 53),(R (R Z4948 u15 15) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4978 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z6446 u64 64),Z895,Z895⟩,⟨Z1817,(R Z7387 u64 64),Z1817,Z1817⟩,(R u117 Z2843 117)⟩,⟨⟨(R u1 Z186 1),(R (R Z5444 u42 42) u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1107,Z6716,Z1107,Z1107⟩,⟨Z2010,(R Z7587 u64 64),Z2010,Z2010⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5775 u42 42) u50 50) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,(R Z6958 u64 64),Z1349,Z1349⟩,⟨(R Z2319 u61 61),Z7721,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3613⟩,⟨⟨Z638,Z6154,Z638,Z638⟩,⟨(R u32 Z1554 32),Z7141,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2660,(R Z4076 u15 15)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5021 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,Z6494,Z952,Z952⟩,⟨(R u68 Z1857 68),Z7432,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2905⟩,⟨⟨(R Z254 u14 14),(R Z5540 u62 62),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,Z6781,Z1126,Z1126⟩,⟨Z2053,Z7647,Z2053,Z2053⟩,Z3372⟩,⟨⟨Z525,(R (R Z5858 u50 50) u62 62),Z525,Z525⟩,⟨Z1386,(R Z6989 u111 111),Z1386,Z1386⟩,⟨(R u78 Z2384 78),Z7778,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3684⟩,⟨⟨(R u78 Z690 78),Z6234,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1603 u87 87) u96 96),Z7196,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,(R Z2714 u124 124),(R Z4184 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5156 u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R Z6568 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z7457,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z3036 121)⟩,⟨⟨Z334,(R (R Z5667 u42 42) u106 106),Z334,Z334⟩,⟨Z1224,Z6833,Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R Z7666 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3422⟩,⟨⟨(R u4 Z557 4),Z6010,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7035 u64 64) u111 111),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2495 112),(R Z7822 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3743⟩,⟨⟨Z733,Z6302,Z733,Z733⟩,⟨(R u65 Z1689 65),Z7243,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2745 117),Z4520⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5357 u26 26) u50 50),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z6646,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R Z7488 u64 64),Z1965,Z1965⟩,Z3208⟩,⟨⟨(R u68 Z372 68),(R (R Z5716 u42 42) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,Z6889,Z1316,Z1316⟩,⟨Z2235,Z7688,Z2235,Z2235⟩,Z3489⟩,⟨⟨Z595,Z6082,Z595,Z595⟩,⟨Z1497,Z7093,Z1497,Z1497⟩,⟨Z2598,(R Z7845 u64 64),Z2598,Z2598⟩,Z3854⟩,⟨⟨(R u78 Z786 78),Z6366,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1764 u106 106),Z7295,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2786 117),(R Z4676 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5000 u15 15) u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z6458,Z908,Z908⟩,⟨(R u4 Z1827 4),Z7415,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5467 u42 42) u50 50) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z6733,Z1114,Z1114⟩,⟨(R Z2024 u111 111),(R Z7617 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u112 Z3304 112)⟩,⟨⟨Z440,(R (R (R Z5781 u42 42) u62 62) u106 106),Z440,Z440⟩,⟨Z1368,Z6971,Z1368,Z1368⟩,⟨(R Z2342 u111 111),(R Z7732 u64 64),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3620⟩,⟨⟨Z651,Z6174,Z651,Z651⟩,⟨(R u32 Z1560 32),(R Z7157 u64 64),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2666,(R Z4089 u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5042 u15 15) u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z6514,Z967,Z967⟩,⟨(R u68 Z1863 68),Z7436,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2909⟩,⟨⟨(R u78 Z274 78),(R (R (R Z5549 u42 42) u62 62) u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u23 Z1135 23),Z6791,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2059,Z7653,Z2059,Z2059⟩,Z3378⟩,⟨⟨Z532,Z5962,Z532,Z532⟩,⟨Z1390,(R Z7008 u64 64),Z1390,Z1390⟩,⟨(R u78 Z2394 78),Z7797,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3692⟩,⟨⟨(R u78 Z694 78),Z6250,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1609 32),Z7216,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R Z2718 u124 124),(R (R Z4290 u26 26) u50 50)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5316 u26 26),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z6590 u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z7466,Z1924,Z1924⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z341 4),Z5675,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6857,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2189,(R Z7672 u64 64),Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u4 Z564 4),(R Z6026 u64 64),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1455,Z7047,Z1455,Z1455⟩,⟨(R u112 Z2499 112),(R Z7829 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3754⟩,⟨⟨Z739,Z6318,Z739,Z739⟩,⟨(R u65 Z1700 65),(R Z7256 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2751 117),(R (R (R Z4568 u42 42) u50 50) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z5376 u26 26) u42 42) u50 50) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z6662 u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R Z7511 u64 64),Z1973,Z1973⟩,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z5738 u50 50),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,(R Z6900 u64 64),Z1322,Z1322⟩,⟨Z2239,Z7699,Z2239,Z2239⟩,Z3498⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z6098 u64 64),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),Z7111,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2608 u122 122),(R (R Z7852 u64 64) u111 111),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3868⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6390 u111 111),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1788,Z7332,Z1788,Z1788⟩,Z2806,(R Z4917 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5006 u15 15) u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,Z6470,Z915,Z915⟩,⟨(R u4 Z1834 4),Z7424,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2890⟩,⟨⟨(R u65 Z218 65),Z5484,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,Z6743,Z1118,Z1118⟩,⟨(R Z2028 u111 111),Z7634,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3337⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5788 u42 42) u62 62) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1374,Z6975,Z1374,Z1374⟩,⟨(R Z2347 u111 111),(R Z7753 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3639⟩,⟨⟨(R u78 Z682 78),Z6194,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u23 Z1571 23),Z7168,(R u23 Z1571 23),(R u23 Z1571 23)⟩,(R u60 Z2684 60),(R (R Z4116 u15 15) u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5076 u26 26),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z6530 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z7441 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2937 121)⟩,⟨⟨Z309,(R Z5573 u50 50),Z309,Z309⟩,⟨(R u23 Z1153 23),Z6821,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u112 Z2067 112),(R Z7657 u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3385⟩,⟨⟨Z541,Z5982,Z541,Z541⟩,⟨Z1394,(R Z7021 u64 64),Z1394,Z1394⟩,⟨Z2418,Z7806,Z2418,Z2418⟩,Z3726⟩,⟨⟨(R u78 Z698 78),Z6266,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1617 32),Z7230,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u117 Z2737 117),Z4336⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5325 u26 26) u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z6614,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1937,(R Z7476 u111 111),Z1937,Z1937⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z351 4),(R Z5694 u50 50),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R Z6862 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z7676,Z2207,Z2207⟩,Z3445⟩,⟨⟨(R u68 Z580 68),Z6046,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,Z7070,Z1474,Z1474⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7834 u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3797⟩,⟨⟨Z748,Z6334,Z748,Z748⟩,⟨(R Z1734 u42 42),(R Z7277 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2757 53),(R (R Z4588 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5384 u26 26) u50 50),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z6678 u111 111),Z1088,Z1088⟩,⟨Z1977,(R Z7551 u64 64),Z1977,Z1977⟩,Z3242⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5759 u42 42) u62 62) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1331,(R Z6914 u111 111),Z1331,Z1331⟩,⟨(R (R Z2264 u42 42) u48 48),Z7706,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3538⟩,⟨⟨(R u78 Z627 78),Z6118,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u78 Z1534 78),(R Z7115 u111 111),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2613,Z3882⟩,⟨⟨(R u65 Z845 65),Z6406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z7337,Z1802,Z1802⟩,(R u53 (R u23 Z2810 23) 53),(R (R Z4941 u15 15) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z935 23),(R Z6482 u111 111),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1848 68),Z7428,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2899⟩,⟨⟨(R Z249 u14 14),(R Z5526 u50 50),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1122,Z6752,Z1122,Z1122⟩,⟨Z2036,Z7641,Z2036,Z2036⟩,Z3352⟩,⟨⟨(R Z514 u15 15),(R (R Z5826 u50 50) u62 62),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1378,Z6980,Z1378,Z1378⟩,⟨(R u112 Z2376 112),(R (R Z7767 u64 64) u111 111),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3645⟩,⟨⟨(R u78 Z686 78),Z6214,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1598,Z7176,Z1598,Z1598⟩,Z2699,(R (R Z4152 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5146 u62 62),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z6546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z7447,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2942 121)⟩,⟨⟨Z329,Z5658,Z329,Z329⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z6826 u111 111),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u112 Z2076 112),Z7662,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),Z5994,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1441 u96 96),(R Z7028 u111 111),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2491 112),(R Z7817 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3735⟩,⟨⟨(R u78 Z702 78),(R Z6282 u111 111),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7235 u111 111),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u117 Z2741 117),(R Z4416 u62 62)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5336 u26 26),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z6630,Z1023,Z1023⟩,⟨Z1951,Z7484,Z1951,Z1951⟩,Z3199⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5711 u42 42) u50 50) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1277 121),(R Z6878 u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z7683,Z2223,Z2223⟩,Z3471⟩,⟨⟨(R u68 Z587 68),Z6062,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z7078,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7839 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3823⟩,⟨⟨(R Z756 u111 111),Z6350,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1760 u106 106),(R Z7287 u111 111),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2782 117),(R Z4628 u50 50)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5406 u26 26) u50 50) u62 62),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,Z6694,Z1100,Z1100⟩,⟨Z1995,Z7572,Z1995,Z1995⟩,(R Z3258 u111 111)⟩,⟨⟨(R u65 Z421 65),(R (R Z5764 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1339 u122 122),Z6938,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2295,Z7713,Z2295,Z2295⟩,Z3589⟩,⟨⟨(R u78 Z632 78),Z6138,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1545 78),Z7122,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2648,Z3886⟩,⟨⟨Z864,Z6430,Z864,Z864⟩,⟨Z1813,Z7344,Z1813,Z1813⟩,(R u53 (R u23 Z2821 23) 53),(R Z4952 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z6450,Z897,Z897⟩,⟨Z1818,(R Z7397 u64 64),Z1818,Z1818⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z202 65),Z5450,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z6719,Z1108,Z1108⟩,⟨Z2013,(R Z7596 u64 64),Z2013,Z2013⟩,Z3292⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5777 u42 42) u50 50) u62 62) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,Z6959,Z1358,Z1358⟩,⟨(R (R Z2320 u41 41) u61 61),(R Z7722 u64 64),(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,Z3614⟩,⟨⟨Z639,(R Z6158 u111 111),Z639,Z639⟩,⟨(R u32 (R u23 Z1555 23) 32),Z7143,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,Z2661,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5028 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z6502,Z958,Z958⟩,⟨(R u68 Z1859 68),(R Z7433 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2906⟩,⟨⟨(R u78 Z262 78),(R (R Z5542 u42 42) u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1127,Z6782,Z1127,Z1127⟩,⟨(R Z2055 u48 48),(R Z7649 u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3373⟩,⟨⟨Z526,(R (R Z5862 u50 50) u62 62),Z526,Z526⟩,⟨Z1387,(R Z6991 u64 64),Z1387,Z1387⟩,⟨(R u112 Z2388 112),Z7783,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3689⟩,⟨⟨(R u78 Z691 78),Z6238,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z7197,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,Z2715,(R (R (R Z4275 u26 26) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5170 u62 62),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z6570,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z7459,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z5668 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z6838 u64 64),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2126 121),Z7667,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3424⟩,⟨⟨(R u4 Z560 4),Z6014,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7036 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2496 112),(R Z7824 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3749⟩,⟨⟨Z734,Z6306,Z734,Z734⟩,⟨(R u65 Z1692 65),(R Z7245 u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2747 117),Z4540⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5367 u26 26) u50 50),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R Z6650 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1968,Z7490,Z1968,Z1968⟩,(R Z3209 u122 122)⟩,⟨⟨(R u68 Z373 68),(R Z5723 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,Z6893,Z1317,Z1317⟩,⟨(R Z2236 u111 111),Z7691,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3491⟩,⟨⟨Z599,Z6086,Z599,Z599⟩,⟨Z1498,Z7107,Z1498,Z1498⟩,⟨Z2599,(R (R Z7847 u64 64) u111 111),Z2599,Z2599⟩,Z3860⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z6370,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1765,Z7296,Z1765,Z1765⟩,(R u117 Z2787 117),(R (R Z4688 u50 50) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5002 u15 15) u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z911,Z6462,Z911,Z911⟩,⟨(R u4 Z1828 4),Z7417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z5468 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1115,Z6736,Z1115,Z1115⟩,⟨(R Z2025 u111 111),(R Z7622 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5782 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1370,Z6972,Z1370,Z1370⟩,⟨(R Z2344 u111 111),Z7735,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3633⟩,⟨⟨(R u78 Z679 78),Z6182,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z7160 u111 111),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,(R u60 Z2671 60),(R Z4091 u15 15)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5043 u15 15) u50 50),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u87 87),Z6518,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1864 68),Z7437,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2910⟩,⟨⟨Z277,(R (R Z5550 u42 42) u106 106),Z277,Z277⟩,⟨(R u23 Z1137 23),(R Z6805 u64 64),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u112 Z2061 112),Z7654,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3380⟩,⟨⟨Z535,Z5966,Z535,Z535⟩,⟨Z1391,(R Z7015 u64 64),Z1391,Z1391⟩,⟨Z2412,Z7801,Z2412,Z2412⟩,Z3696⟩,⟨⟨(R u78 Z695 78),Z6254,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1611 32),Z7220,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u53 Z2728 53),(R Z4296 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5317 u26 26) u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z6602,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1926,Z7468,Z1926,Z1926⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z345 4),(R Z5678 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1234 u96 96),Z6858,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2194,Z7673,Z2194,Z2194⟩,Z3430⟩,⟨⟨(R u4 Z566 4),Z6030,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1469 u25 25) u61 61),Z7048,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u112 Z2500 112),(R Z7830 u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3756⟩,⟨⟨Z742,Z6322,Z742,Z742⟩,⟨(R u65 Z1703 65),Z7261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2752 117),(R (R Z4576 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5378 u26 26) u42 42) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),Z6666,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1974,Z7520,Z1974,Z1974⟩,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z384,(R Z5739 u50 50),Z384,Z384⟩,⟨Z1325,Z6902,Z1325,Z1325⟩,⟨(R Z2240 u111 111),Z7701,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3527⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z6100 u64 64),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1531,Z7112,Z1531,Z1531⟩,Z2609,Z3875⟩,⟨⟨(R u1 Z814 1),Z6394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z7334,Z1789,Z1789⟩,(R u53 Z2807 53),(R (R Z4919 u15 15) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5010 u15 15) u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z916,Z6472,Z916,Z916⟩,⟨(R u4 Z1836 4),Z7425,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2893⟩,⟨⟨(R u65 Z219 65),(R Z5486 u62 62),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R Z6745 u111 111),Z1119,Z1119⟩,⟨(R Z2029 u111 111),Z7637,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3339⟩,⟨⟨(R u78 Z478 78),(R Z5794 u62 62),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1375,Z6976,Z1375,Z1375⟩,⟨Z2348,(R Z7758 u64 64),Z2348,Z2348⟩,Z3641⟩,⟨⟨(R u78 Z683 78),Z6202,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1591,(R Z7170 u111 111),Z1591,Z1591⟩,(R Z2689 u50 50),(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5078 u26 26) u42 42) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z6534,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z7442,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2938 121)⟩,⟨⟨Z316,(R Z5586 u62 62),Z316,Z316⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,⟨(R u112 Z2070 112),Z7658,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3386⟩,⟨⟨Z543,Z5984,Z543,Z543⟩,⟨(R u60 (R u32 Z1401 32) 60),Z7023,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7807 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3727⟩,⟨⟨(R u78 Z699 78),Z6270,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1618 32),Z7231,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u117 Z2738 117),Z4380⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5328 u26 26),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z6618 u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1938,Z7477,Z1938,Z1938⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z5696 u50 50) u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R Z6866 u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7677 u64 64),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3446⟩,⟨⟨(R u68 Z581 68),Z6050,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1476,Z7071,Z1476,Z1476⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7836 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3801⟩,⟨⟨(R Z753 u111 111),(R Z6338 u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z7280 u111 111),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R u53 Z2763 53),Z4608⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5395 u26 26) u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,Z6682,Z1090,Z1090⟩,⟨Z1982,Z7567,Z1982,Z1982⟩,Z3244⟩,⟨⟨(R u1 Z398 1),(R (R Z5760 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u122 122),(R Z6916 u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u112 Z2273 112),Z7710,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3540⟩,⟨⟨(R u78 Z628 78),Z6122,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u78 Z1536 78),(R Z7117 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2623,Z3883⟩,⟨⟨(R u65 Z851 65),Z6418,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z7338,Z1803,Z1803⟩,(R u53 Z2817 53),(R (R Z4944 u15 15) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5015 u15 15) u42 42) u50 50) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z6486,Z941,Z941⟩,⟨(R u68 Z1851 68),Z7429,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2902⟩,⟨⟨(R Z250 u14 14),Z5528,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1123,Z6762,Z1123,Z1123⟩,⟨Z2042,(R Z7642 u64 64),Z2042,Z2042⟩,Z3353⟩,⟨⟨(R Z515 u15 15),(R Z5833 u62 62),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1379,(R Z6981 u64 64),Z1379,Z1379⟩,⟨(R u112 Z2377 112),(R Z7768 u64 64),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3647⟩,⟨⟨(R u78 Z687 78),Z6218,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z7190,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,Z2704,Z4156⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5151 u42 42) u50 50) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z6550,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z7451,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z330 u87 87),(R Z5661 u62 62),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u32 Z1197 32),Z6827,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2079,Z7663,Z2079,Z2079⟩,Z3417⟩,⟨⟨(R u4 Z551 4),Z5998,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7030 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2492 112),Z7819,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3737⟩,⟨⟨(R u78 Z703 78),Z6286,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7237 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u117 Z2742 117),(R (R Z4475 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5338 u26 26) u62 62),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z6634,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1954,(R Z7485 u64 64),Z1954,Z1954⟩,(R Z3205 u122 122)⟩,⟨⟨(R u68 Z366 68),(R (R Z5712 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z6880 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z7684 u64 64),Z2224,Z2224⟩,Z3472⟩,⟨⟨(R u68 Z589 68),Z6070,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z7080,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7840 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3826⟩,⟨⟨Z758,Z6354,Z758,Z758⟩,⟨Z1761,Z7288,Z1761,Z1761⟩,(R u117 Z2783 117),Z4636⟩⟩,⟨⟨⟨Z175,(R (R Z5407 u26 26) u50 50),Z175,Z175⟩,⟨Z1103,(R Z6698 u64 64),Z1103,Z1103⟩,⟨Z1998,Z7576,Z1998,Z1998⟩,Z3259⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5766 u42 42) u62 62) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1340 u122 122),Z6940,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2299,(R Z7715 u111 111),Z2299,Z2299⟩,Z3591⟩,⟨⟨(R u78 Z633 78),Z6142,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1546 78),Z7126,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2649,(R Z4052 u15 15)⟩,⟨⟨(R Z885 u26 26),Z6434,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1814,(R Z7352 u64 64),Z1814,Z1814⟩,(R u117 Z2833 117),(R Z4962 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4994 u15 15),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z899,Z6454,Z899,Z899⟩,⟨(R u4 Z1822 4),Z7411,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u65 Z206 65),Z5460,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1110,Z6725,Z1110,Z1110⟩,⟨Z2016,Z7612,Z2016,Z2016⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5778 u42 42) u50 50) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1363 u25 25) u59 59),Z6964,(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z7724 u111 111),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,Z3615⟩,⟨⟨Z640,Z6162,Z640,Z640⟩,⟨(R u32 Z1557 32),(R Z7149 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2663,(R (R (R Z4084 u15 15) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5032 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u87 87),Z6506,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1860 68),Z7434,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2907⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5545 u42 42) u50 50) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1128,Z6785,Z1128,Z1128⟩,⟨(R Z2056 u48 48),Z7650,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3375⟩,⟨⟨Z529,Z5954,Z529,Z529⟩,⟨Z1388,(R Z7000 u64 64),Z1388,Z1388⟩,⟨(R u112 (R u78 Z2389 78) 112),Z7785,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3690⟩,⟨⟨(R u78 Z692 78),Z6242,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1607 32),Z7200,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R Z2716 u124 124),(R Z4280 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5188 u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z6578,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z7460 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5670 u42 42) u62 62) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z6847 u64 64),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z7668,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨(R u4 Z561 4),(R Z6018 u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z7038,Z1447,Z1447⟩,⟨(R u112 Z2497 112),(R Z7827 u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3750⟩,⟨⟨Z736,Z6310,Z736,Z736⟩,⟨(R u65 Z1694 65),Z7246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2748 117),(R Z4548 u62 62)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5371 u26 26) u62 62),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z6654,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1971,Z7501,Z1971,Z1971⟩,Z3211⟩,⟨⟨(R u68 Z377 68),Z5727,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z6898 u111 111),Z1319,Z1319⟩,⟨(R Z2237 u111 111),Z7695,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3493⟩,⟨⟨Z619,(R Z6090 u111 111),Z619,Z619⟩,⟨Z1499,Z7108,Z1499,Z1499⟩,⟨Z2602,(R (R Z7850 u64 64) u111 111),Z2602,Z2602⟩,Z3861⟩,⟨⟨(R u112 Z793 112),Z6374,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1782,Z7301,Z1782,Z1782⟩,(R u117 Z2788 117),(R (R Z4905 u15 15) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5003 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,Z6464,Z913,Z913⟩,⟨(R u4 Z1831 4),(R Z7422 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5471 u42 42) u62 62) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1116,Z6740,Z1116,Z1116⟩,⟨Z2026,(R (R Z7631 u64 64) u111 111),Z2026,Z2026⟩,Z3319⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z5784 u42 42) u62 62) u106 106),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1372,Z6973,Z1372,Z1372⟩,⟨(R Z2345 u111 111),(R Z7740 u64 64),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3635⟩,⟨⟨(R u78 Z680 78),Z6186,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,Z7161,Z1566,Z1566⟩,Z2673,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5046 u15 15) u50 50),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z6522 u111 111),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1871,Z7438,Z1871,Z1871⟩,Z2911⟩,⟨⟨Z281,(R Z5564 u62 62),Z281,Z281⟩,⟨(R u23 Z1146 23),Z6818,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u112 Z2064 112),Z7655,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3382⟩,⟨⟨Z538,Z5970,Z538,Z538⟩,⟨Z1392,Z7018,Z1392,Z1392⟩,⟨Z2413,(R Z7802 u64 64),Z2413,Z2413⟩,Z3719⟩,⟨⟨(R u78 Z696 78),Z6258,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1612 32),Z7227,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2735 53),(R Z4300 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5319 u26 26),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z6606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z7472,Z1928,Z1928⟩,(R u60 Z3072 60)⟩,⟨⟨(R u4 Z346 4),(R Z5685 u62 62),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),(R Z6860 u111 111),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z7674,Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u68 Z574 68),Z6034,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u61 61),Z7051,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z7831 u64 64) u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3757⟩,⟨⟨Z743,Z6326,Z743,Z743⟩,⟨Z1706,(R Z7275 u111 111),Z1706,Z1706⟩,Z2753,(R (R (R Z4582 u42 42) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R (R Z5380 u26 26) u42 42) u62 62) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R Z6670 u64 64),Z1076,Z1076⟩,⟨Z1975,(R Z7530 u64 64),Z1975,Z1975⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z387,(R (R Z5741 u50 50) u62 62),Z387,Z387⟩,⟨Z1326,Z6904,Z1326,Z1326⟩,⟨(R Z2241 u111 111),Z7703,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3531⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z6106,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u78 Z1532 78),Z7113,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2610 u122 122),Z3880⟩,⟨⟨(R u65 Z840 65),(R Z6398 u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z7335,Z1790,Z1790⟩,(R u53 Z2808 53),(R (R Z4937 u15 15) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5011 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,Z6474,Z917,Z917⟩,⟨(R u4 Z1837 4),Z7426,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2895⟩,⟨⟨Z225,(R Z5494 u50 50),Z225,Z225⟩,⟨Z1120,Z6746,Z1120,Z1120⟩,⟨Z2030,Z7639,Z2030,Z2030⟩,Z3341⟩,⟨⟨(R Z490 u106 106),(R Z5802 u50 50),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1376,Z6977,Z1376,Z1376⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7762 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3642⟩,⟨⟨(R u78 Z684 78),Z6206,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1592,(R (R Z7171 u64 64) u111 111),Z1592,Z1592⟩,Z2693,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5086 u26 26) u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z6538,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R Z7443 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2939 121)⟩,⟨⟨Z322,(R (R Z5653 u42 42) u106 106),Z322,Z322⟩,⟨(R u32 (R u23 Z1184 23) 32),Z6824,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u112 Z2071 112),(R Z7659 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3412⟩,⟨⟨Z544,Z5986,Z544,Z544⟩,⟨Z1422,Z7025,Z1422,Z1422⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7812 u111 111),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3729⟩,⟨⟨(R u78 Z700 78),Z6274,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1620 32),Z7232,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u117 Z2739 117),(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5330 u26 26) u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),Z6622,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1939,(R Z7478 u64 64),Z1939,Z1939⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z353 4),(R (R Z5708 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),(R Z6871 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,(R Z7679 u111 111),Z2217,Z2217⟩,Z3469⟩,⟨⟨(R u68 Z583 68),Z6054,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1478,Z7076,Z1478,Z1478⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7837 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3803⟩,⟨⟨(R Z754 u111 111),Z6342,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1738 u42 42) u50 50),Z7281,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,(R u117 Z2780 117),(R Z4616 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5403 u26 26) u50 50),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,(R Z6686 u64 64),Z1093,Z1093⟩,⟨Z1984,Z7568,Z1984,Z1984⟩,Z3246⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5762 u42 42) u50 50) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1337 u122 122),(R Z6931 u64 64),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u112 Z2275 112),(R Z7711 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3575⟩,⟨⟨(R u78 Z629 78),Z6126,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u78 Z1543 78),Z7118,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R (R Z2635 u49 49) u59 59),Z3884⟩,⟨⟨(R u65 Z854 65),Z6422,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z7340 u111 111),Z1805,Z1805⟩,(R u53 (R u23 Z2819 23) 53),(R (R (R Z4946 u15 15) u26 26) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R Z6490 u64 64),Z945,Z945⟩,⟨(R u68 Z1853 68),Z7430,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2903⟩,⟨⟨Z251,Z5533,Z251,Z251⟩,⟨Z1124,Z6767,Z1124,Z1124⟩,⟨Z2046,Z7645,Z2046,Z2046⟩,Z3355⟩,⟨⟨Z517,(R Z5837 u62 62),Z517,Z517⟩,⟨Z1381,Z6985,Z1381,Z1381⟩,⟨(R u112 (R u78 Z2378 78) 112),Z7772,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3649⟩,⟨⟨(R u78 Z688 78),(R Z6222 u111 111),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z7191,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2705,Z4160⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5153 u42 42) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z6562,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z7452 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z332 u87 87),(R (R Z5663 u42 42) u106 106),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u32 Z1202 32),(R Z6828 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z7664 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3418⟩,⟨⟨(R u4 Z554 4),Z6002,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7031 u111 111),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2493 112),(R Z7820 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3738⟩,⟨⟨(R u78 Z704 78),Z6294,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1659,Z7241,Z1659,Z1659⟩,(R u117 Z2743 117),(R Z4491 u50 50)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5352 u26 26),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z6638,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1962,(R Z7486 u111 111),Z1962,Z1962⟩,(R Z3206 u122 122)⟩,⟨⟨(R u68 Z367 68),(R (R Z5713 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z6883 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,(R (R Z7686 u64 64) u111 111),Z2225,Z2225⟩,Z3475⟩,⟨⟨(R u68 Z590 68),Z6074,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,(R Z7081 u64 64),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7841 u64 64) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3829⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z6358,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1762 u106 106),(R Z7289 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2784 117),(R Z4644 u62 62)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5417 u26 26) u62 62),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1104,(R Z6702 u111 111),Z1104,Z1104⟩,⟨Z2001,(R Z7577 u64 64),Z2001,Z2001⟩,(R Z3260 u111 111)⟩,⟨⟨(R u65 Z424 65),(R (R Z5767 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,Z6944,Z1341,Z1341⟩,⟨(R (R Z2316 u41 41) u61 61),(R Z7717 u64 64),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,Z3595⟩,⟨⟨(R u78 Z634 78),Z6146,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1548 u96 96),(R Z7127 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2658,(R (R Z4060 u15 15) u26 26)⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R Z6438 u111 111),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1815,(R Z7361 u64 64),Z1815,Z1815⟩,(R u117 Z2834 117),(R Z4965 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24859 ok24859)
