import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s34473 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 7305703374689027883040) (lf 90117)) (node (lf 810740302977712260) (lf 1026940570734198874) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125357748953220) (lf 963883575726948428) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941731) (lf 124806381764656) (lf 1941731) (lf 1941731))) (node (node (lf 1646761) (lf 3539315) (lf 7674701309857208188966) (lf 1646761)) (node (lf 11476983951) (lf 1026922976333217836) (lf 11476983951) (lf 11476983951)) (node (lf 52232238784527) (lf 8855464089352839921742) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 6124994649384040972300) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 1153030368875036732) (lf 14161191059)) (node (lf 34638441930791) (lf 1026919677798481972) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 8855464099248444571744) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056315) (lf 7674566188674247294990) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 138546787221509) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 8486484158687564480566) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018385) (lf 1022407285433204758) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178773) (lf 1153035863748902932) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3211601) (lf 1153025968949411872) (lf 1204359)) (node (lf 127005875298467) (lf 1135030259721961477) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486430125394151096454) (lf 981902372551442508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 1022431477239513148) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 3506559) (lf 846773493948710960) (lf 1155085)) (node (lf 16174686377) (lf 1026933971449659436) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 1080983764853276756) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 720652913172807692) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1026920779524898870) (lf 7674737355146901635140) (lf 1237015)) (node (lf 135802505339063) (lf 8855419039062914973748) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 9372081028500401651824) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153060609606910140) (lf 1153022669206519822) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364831690892) (lf 1026933973664432206) (lf 103364831690892) (lf 103364831690892)) (node (lf 8523341883) (lf 9372080996614564446262) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 1022424877887946778) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 7674638250666331865110) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3162463) (lf 7674593222366639472676) (lf 1351813)) (node (lf 12416524455) (lf 1135033558256893959) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 1144037459110920268) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 124807723860036) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 117656670355500) (lf 936845485825196080) (lf 13892706443)) (node (lf 12282388627) (lf 1026940568519524396) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 1144052852273938516) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980549813) (lf 828739303558807564) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214797333) (lf 981886979388424197) (lf 140751447769168) (lf 2214797333)) (node (lf 3825655849) (lf 8043618185729653817398) (lf 3825655849) (lf 3825655849)) (node (lf 137453651968154) (lf 124803965845516) (lf 137453651968154) (lf 137453651968154)) (node (lf 141304358904033) (lf 5903633724897170210836) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 104464343318670) (lf 125351037140999) (lf 104464343318670) (lf 104464343318670)) (node (lf 4228325409) (lf 963872580610719802) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 140752723378208) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 855766399552307222) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3309929) (lf 936838889426518052) (lf 598033)) (node (lf 33538124849165) (lf 981883680853491756) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 8043744299713359953998) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992464) (lf 15234564190) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456911) (lf 138547525812268) (lf 882806688343162936) (lf 11879456911)) (node (lf 103916265447603) (lf 1144052852273938476) (lf 103916265447603) (lf 103916265447603)) (node (lf 981902380672499858) (lf 9372081014206750490710) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 936825695286984716) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 8926167116) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8412643139197063512118) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 124804099981326) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211529) (lf 6789194534027151147028) (lf 3211529) (lf 3211529))) (node (node (lf 12013838499) (lf 1008923973335646294) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 8486484160886587736122) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 1130506871703568422) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424567) (lf 1153018271965249562) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 1153018272367902752) (lf 548871)) (node (lf 1026919682362613892) (lf 1080983766262743130) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217785703672605851654) (lf 1035941170838618188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 140754334122032) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 3219847) (lf 1153029267886997542) (lf 1812045835)) (node (lf 1071961176731369638) (lf 5637767212) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 9371981930616901648462) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1135006071070359604) (lf 140750105591868) (lf 12013756563)) (node (lf 30239992635415) (lf 8265069185507607035956) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 9371981940512506298464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007675) (lf 1153011674090078222) (lf 1007675) (lf 1007675))) (node (node (lf 10805797005) (lf 139646433067013) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860077) (lf 8412724203990356328502) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 1022424877619511318) (lf 6510288929) (lf 6510288929)) (node (lf 3293461) (lf 7674539171474529533974) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3424599) (lf 882793494874718240) (lf 1335435)) (node (lf 2751782949) (lf 1144037459580928096) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1080981565829988428) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 138001326604348) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797121270329483268) (lf 98965106622508) (lf 855780693203468336) (lf 9887797121270329483268)) (node (lf 3691421747) (lf 123151745450028) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434513) (lf 1035951066443415636) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056518695862450) (lf 1153011673955860492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 1135007169977434117) (lf 936856481612562500) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 1022401787203895308) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529086) (lf 1153029266276384782) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797007) (lf 1080977169327194190) (lf 10805797007) (lf 10805797007)) (node (lf 12819325111) (lf 981886979388571706) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 1022407286104293408) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 7305739397988488773654) (lf 3326241) (lf 3326241)))) (node (node (node (lf 188423) (lf 3342687) (lf 7969786163542802956324) (lf 188423)) (node (lf 828759099802173604) (lf 1144040758250029158) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14564335817) (lf 1080990361923141708) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 1022431477910601798) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973581) (lf 123154228576300) (lf 96764003336240) (lf 1140973581)) (node (lf 1482805) (lf 1026943867054456876) (lf 1482805) (lf 1482805)) (node (lf 1080987069898670224) (lf 9371927891819419615318) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800663) (lf 1153024868095590412) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1026922978548154426) (lf 5972959257) (lf 5972959257)) (node (lf 101717107974313) (lf 9371783759039157452854) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510305357) (lf 1022399588314824718) (lf 6510305357) (lf 6510305357)) (node (lf 1157564759124345056) (lf 6789122476433113088020) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 6509830169) (lf 131950321729620) (lf 6509830169) (lf 6509830169)) (node (lf 4094042145) (lf 1035930175722389562) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798886) (lf 1022420480512458788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 891795195900248086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253511) (lf 3441003) (lf 792724800862027814) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 1144013269854748716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448843) (lf 9371909873022863589454) (lf 5436448843) (lf 5436448843)) (node (lf 141303419363505) (lf 5903597691702104670220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940557) (lf 837768495663366196) (lf 7969930289725995352120) (lf 14026940557)) (node (lf 103916265447589) (lf 837768491838160948) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385285) (lf 9298167939321234718810) (lf 5973385285) (lf 5973385285)) (node (lf 17249001657) (lf 1153002877996924942) (lf 17249001657) (lf 17249001657))) (node (node (lf 1270064574753816586) (lf 117656804573260) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178115550791936065562) (lf 1008906378532257846) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701903) (lf 1022399588717477908) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326217) (lf 7674674278363839266836) (lf 3326217) (lf 3326217))) (node (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8486511182484352008250) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 1022435873809694758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359035) (lf 1153024869035114522) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 828750299346173984) (lf 286739)) (node (lf 10847144904496058220550) (lf 1135026961187028999) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393167559) (lf 117653516222540) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 1022425979412856888) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 3441021) (lf 7010591507102250238000) (lf 10403029131)) (node (lf 1071961176328683662) (lf 125351037075500) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1071971074416656582) (lf 981902372551442516) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007267) (lf 6493947545257412608012) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 837769595174993974) (lf 891817186132803646) (lf 46732801122323)) (node (lf 93696104730989123407855654) (lf 1008905279020630068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068102) (lf 9298194966416557129828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 6789194530728616263694) (lf 2056379) (lf 2056379))) (node (node (lf 12684845197) (lf 113258623828046) (lf 12684845197) (lf 12684845197)) (node (lf 68723570810925) (lf 8486529194683838267446) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 124804636852246) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 720658410059857942) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3211609) (lf 891800694129475616) (lf 1597603)) (node (lf 3288670245) (lf 1080989263820882020) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 1026940568519524428) (lf 7047028807) (lf 7047028807)) (node (lf 7315497005) (lf 1022431477373730878) (lf 7315497005) (lf 7315497005))) (node (node (lf 1215980696489771014) (lf 102263641554988) (lf 882802290296651824) (lf 1215980696489771014)) (node (lf 3959840803) (lf 138546787287084) (lf 3959840803) (lf 3959840803)) (node (lf 101553310987325458780586000) (lf 1080989262411497556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566517) (lf 7674638245168773726220) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159251) (lf 1144014369970962486) (lf 936857580453101638) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 9371972909123995729972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 1022413881831981068) (lf 15101272217) (lf 15101272217)) (node (lf 1153061709118619886) (lf 936826794127523854) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12819112079) (lf 1144027564110495822) (lf 12819112079) (lf 12819112079)) (node (lf 1564855) (lf 1080966172667117626) (lf 1564855) (lf 1564855)) (node (lf 57731139018789) (lf 1022420480244023328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 7305757412386998288406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1237127) (lf 3424613) (lf 828752498369429540) (lf 1237127)) (node (lf 1400995) (lf 1144046255808168048) (lf 1400995) (lf 1400995)) (node (lf 5167996995) (lf 1144046255204073548) (lf 5167996995) (lf 5167996995)) (node (lf 17114718439) (lf 140752723689542) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 125353251864620) (lf 1153024871048380472) (lf 2214731789)) (node (lf 31339638464533) (lf 1144037459110920236) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 9298167937122211463254) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7674728317161321299980) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1135009369000722437) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 981884780365316150) (lf 12416639129) (lf 12416639129)) (node (lf 8389353549) (lf 1022408384407977998) (lf 8389353549) (lf 8389353549)) (node (lf 3260675) (lf 720657311219318804) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 138546787287047) (lf 1319057) (lf 1319057)) (node (lf 1441185969645944864) (lf 8043744288718243676218) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1108016365720846534) (lf 1022435873675477028) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244337) (lf 140747555454998) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1253509) (lf 3408241) (lf 7674674288259443916838) (lf 1253509)) (node (lf 11879669903) (lf 1026920777309929516) (lf 11879669903) (lf 11879669903)) (node (lf 7315529805) (lf 9298140911126400680014) (lf 7315529805) (lf 7315529805)) (node (lf 132507057660081) (lf 7674485122781442850828) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 927840488210939956) (lf 140749837156408) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 8412553066105004310580) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9371972930014716657754) (lf 1761367) (lf 1761367)) (node (lf 16443449529) (lf 7305586271203111387150) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269899) (lf 119855827861580) (lf 1269899) (lf 1269899)) (node (lf 105015911211163) (lf 1135007169977679926) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 1022418280415428628) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 7231979442191768993812) (lf 3260685) (lf 3260685))) (node (node (lf 88255274378863047984037892) (lf 1135024762163740679) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 8855464078357723643962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971)) (node (lf 3506491) (lf 936833391868379162) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 846764697184600096) (lf 1138821)) (node (lf 12282306727) (lf 1026943869269082208) (lf 12282306727) (lf 12282306727)) (node (lf 127007486173379) (lf 126450682986572) (lf 127007486173379) (lf 127007486173379)) (node (lf 1663147) (lf 140752723574840) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 3383707) (lf 1153022671488221232) (lf 13624270987)) (node (lf 7583703085) (lf 139646433067052) (lf 7583703085) (lf 7583703085)) (node (lf 1071971074416623758) (lf 1144031961552699476) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 6493974566855176880140) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840614172431630340) (lf 100064484294710) (lf 1153040264614051902) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 1144013269855010868) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108004270018969750) (lf 9372081021903331885156) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224653501) (lf 1153018271159943182) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684796045) (lf 981897977390645326) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 9298194941127789690934) (lf 16980091061) (lf 16980091061)) (node (lf 140752589619360) (lf 1022407285701640218) (lf 140752589619360) (lf 140752589619360)) (node (lf 3162395) (lf 7010510428015306260502) (lf 3162395) (lf 3162395)))) (node (node (node (lf 303109) (lf 3391835) (lf 1153035864554209312) (lf 303109)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 1026943867054456908) (lf 5973352521) (lf 5973352521)) (node (lf 138554573168868) (lf 140754334236734) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1187983) (lf 113258757996588) (lf 891809489551409200) (lf 1187983)) (node (lf 12148170915) (lf 1026938369496236076) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353743) (lf 1135033558256894036) (lf 132506252353743) (lf 132506252353743)) (node (lf 2072821) (lf 1153018271025725452) (lf 2072821) (lf 2072821))) (node (node (lf 1677910037) (lf 102260219002885) (lf 108858631241798) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 9372080995515052818484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825607806998102042) (lf 1022425976460066828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443678910) (lf 1153040261392826382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12819030159) (lf 119855827861588) (lf 12819030159) (lf 12819030159)) (node (lf 4228358201) (lf 8043708259921224646714) (lf 4228358201) (lf 4228358201)) (node (lf 1099008066820260036) (lf 1022431475360464928) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326245) (lf 1153024868766679062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 204807) (lf 3178857) (lf 1153025969217847332) (lf 204807)) (node (lf 12550758539) (lf 1144052852877934716) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1008919572671791182) (lf 6107553867) (lf 6107553867)) (node (lf 2089199) (lf 124808529248336) (lf 2089199) (lf 2089199))) (node (node (lf 5436088337) (lf 131950321729580) (lf 855785090578890808) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 1144039658134208556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 8855473100950141190230) (lf 14430134467) (lf 14430134467)) (node (lf 2023607) (lf 7674737324360576057356) (lf 2023607) (lf 2023607))) (node (node (lf 14563877013) (lf 1144016568860000314) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1080963973643862070) (lf 1531963) (lf 1531963)) (node (lf 8389304397) (lf 1022424877082640398) (lf 8389304397) (lf 8389304397)) (node (lf 3514795) (lf 7674584206371291693076) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 139646433132551) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 9298122885732774887482) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 140754334023716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424565) (lf 747682207518474266) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384593) (lf 3359091) (lf 7010609516003201613862) (lf 1384593)) (node (lf 12819243151) (lf 102259682132012) (lf 12819243151) (lf 12819243151)) (node (lf 52232238784587) (lf 8855446074954330406990) (lf 52232238784587) (lf 52232238784587)) (node (lf 1085498367919390896) (lf 5903624713299868942348) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 963869285229969460) (lf 1153025970828460092) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 98961684267060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9298239996915272777818) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153056760913395896) (lf 1153003977508569102) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12550627467) (lf 123154362794060) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 9298122883533751631926) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 1022435872601735188) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 882786897804951572) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 1008926169741606917) (lf 99517145063587) (lf 99517145063587)) (node (lf 109964384813188) (lf 9298239979323086733370) (lf 109964384813188) (lf 109964384813188)) (node (lf 811051) (lf 1022425978875985968) (lf 811051) (lf 811051)) (node (lf 3408193) (lf 6789194540624220913696) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 7674638256163890004000) (lf 155653)) (node (lf 1026913085091496068) (lf 1026940570868416602) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1630279) (lf 981897974504865868) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 140749300326448) (lf 2056429) (lf 2056429))) (node (node (lf 7379454317793767374980) (lf 3252619) (lf 855775194974240806) (lf 7379454317793767374980)) (node (lf 12819161231) (lf 1135009369000722476) (lf 12819161231) (lf 12819161231)) (node (lf 52232104501263) (lf 9371972923417646891086) (lf 52232104501263) (lf 52232104501263)) (node (lf 974947) (lf 6493929530858903093260) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1035926879268028468) (lf 1153035866433257532) (lf 10403111059)) (node (lf 34638441930775) (lf 1080962874132234292) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441748167) (lf 9371972933313251541088) (lf 119311441748167) (lf 119311441748167)) (node (lf 1024123) (lf 720654012013346830) (lf 1024123) (lf 1024123))) (node (node (lf 14698111115) (lf 138547391594572) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 8855419040162426601526) (lf 8389107771) (lf 8389107771)) (node (lf 53332690018337) (lf 1022413882503069718) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 81370840547348) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3244369) (lf 7305793446681575456800) (lf 1335431)) (node (lf 15503646887) (lf 1135030260326170720) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 1008923970718318668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 1022435875286089788) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 1153024870511509552) (lf 9887652990688889487364)) (node (lf 16174686353) (lf 1135020364117164076) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 1135026961187029076) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 1153009474932572172) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 1035927978779656246) (lf 891820485338775620) (lf 47832447000599)) (node (lf 101717107859607) (lf 9298140896832749518900) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691760790363645214744) (lf 1022395190134030348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1139548161054703804) (lf 1153024868229808142) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364428988556) (lf 1035941172919189582) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341879) (lf 927843783054819386) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 1022431474957811738) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 792716004097916950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1613957) (lf 3244383) (lf 6789194542823244169252) (lf 1613957)) (node (lf 11879653541) (lf 1135033558995271782) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 1080989262411497548) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 124807723941956) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706443) (lf 117656804573228) (lf 936845486496284720) (lf 13892706443)) (node (lf 12550824099) (lf 1080983764853276716) (lf 12550824099) (lf 12550824099)) (node (lf 1080987069898670280) (lf 8265123247394833252438) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443547829) (lf 828739304229896204) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 981886982274367546) (lf 118754235891800) (lf 3825410069)) (node (lf 3825655833) (lf 8264979114614571089974) (lf 3825655833) (lf 3825655833)) (node (lf 1126020317460381850) (lf 140752723214348) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050865) (lf 6789077440436839301140) (lf 17249050865) (lf 17249050865))) (node (node (lf 104464343285902) (lf 125353386082388) (lf 104464343285902) (lf 104464343285902)) (node (lf 4228259873) (lf 981886979388637242) (lf 4228259873) (lf 4228259873)) (node (lf 65427989127207) (lf 1022408385884373028) (lf 65427989127207) (lf 65427989127207)) (node (lf 3309863) (lf 1153025968278323222) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3342697) (lf 1153035864822644772) (lf 598041)) (node (lf 90671650296583557193433100) (lf 1008905279020367916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698504387) (lf 8265105228598277226574) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992432) (lf 17181728872) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14026940559) (lf 139646903238700) (lf 882806689014251576) (lf 14026940559)) (node (lf 101716973740181) (lf 8486322028001467220020) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933445) (lf 8412724223781565628506) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 1153035863212032012) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738707987) (lf 5637767175) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124558541550665770) (lf 9298086854736732602422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 124804100063246) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 7674638249566820237332) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 1026938371710943318) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 8855419042361449857082) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 1022424878693253158) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178809) (lf 828747000140202010) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 6936804522011184791584) (lf 155659)) (node (lf 1368103) (lf 1080983766396960858) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1080977167783411788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 1022420481854636088) (lf 2056431) (lf 2056431))) (node (node (lf 5033271307) (lf 3375485) (lf 936839988267057190) (lf 5033271307)) (node (lf 1071953479747289230) (lf 117653516156972) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858300615) (lf 9298239990318203011150) (lf 114912858300615) (lf 114912858300615)) (node (lf 111830139851395718072385586) (lf 675616916227932172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161240211) (lf 1135006071204577332) (lf 140750105673788) (lf 14161240211)) (node (lf 34638307581975) (lf 8855364995867386429492) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 9298240000213807661152) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 7305658328797149446158) (lf 2072827) (lf 2072827))) (node (node (lf 12684894363) (lf 139646903238732) (lf 12684894363) (lf 12684894363)) (node (lf 4094074925) (lf 8486511180285328752694) (lf 4094074925) (lf 4094074925)) (node (lf 6510223393) (lf 1022425977131155478) (lf 6510223393) (lf 6510223393)) (node (lf 3326229) (lf 6493974572352735019030) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3473751) (lf 1153029267484344352) (lf 1597579)) (node (lf 3288670247) (lf 1144037459715145824) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1135024762163740748) (lf 4899528773) (lf 4899528773)) (node (lf 7315693613) (lf 140752723607612) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731940491) (lf 100064484048940) (lf 1153025970023153712) (lf 9731940491)) (node (lf 3959857203) (lf 125351037141036) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1080987063388209236) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 7674593209172499939340) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238889312262) (lf 1135007170581987382) (lf 1153035866970128452) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 9371954894725486215220) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1022405085738827788) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 7674737325460087685134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12819112091) (lf 1135020364721520718) (lf 12819112091) (lf 12819112091)) (node (lf 1564859) (lf 1008908577555447866) (lf 1564859) (lf 1564859)) (node (lf 1859747) (lf 1022408385615937568) (lf 1859747) (lf 1859747)) (node (lf 3359011) (lf 7674674279463350894614) (lf 3359011) (lf 3359011)))) (node (node (node (lf 319495) (lf 3514795) (lf 792723701350400036) (lf 319495)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 972891882211819716) (lf 1135033558256894028) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114734831) (lf 1022435875957178438) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731791) (lf 123151745122311) (lf 140749300285488) (lf 2214731791)) (node (lf 31339638579237) (lf 1035951066443415596) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855446076609906933904) (lf 8412724221582542372950) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800631) (lf 7231979437793722482700) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1035930177802911802) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 927841584031563830) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389402715) (lf 1022401787338113038) (lf 8389402715) (lf 8389402715)) (node (lf 3162371) (lf 7305631310497920057364) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 131950455947348) (lf 6509830161) (lf 6509830161)) (node (lf 3825606689) (lf 1080966172667183162) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563297027211302) (lf 1022424878559035428) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 936831192174034966) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3457387) (lf 1153018272770555942) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 100060658843692) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388921869) (lf 8265123242996786741326) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 6124958620587021942796) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 837768495797583924) (lf 936849883871707192) (lf 11879587985)) (node (lf 103916265447573) (lf 837768492375031860) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385237) (lf 9371954915616207143002) (lf 5973385237) (lf 5973385237)) (node (lf 16577667257) (lf 6124994650483552600078) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270064576834265106) (lf 119852807847941) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 1026920777310175286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909938767) (lf 1022405086275698708) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 828743701605318676) (lf 3178765) (lf 3178765))) (node (node (lf 29140078370853) (lf 1080981567239487574) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021443) (lf 8855446063959214129210) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960348811304) (lf 124805710676006) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3391803) (lf 1153025968546758682) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3293511) (lf 1153022670414479392) (lf 548883)) (node (lf 88859811120682653817520134) (lf 1135026961925505114) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 119852807913548) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859755) (lf 1022431476971077688) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 3473789) (lf 7674674293757002055728) (lf 11476770955)) (node (lf 1450033) (lf 126450682921004) (lf 1450033) (lf 1450033)) (node (lf 936862535504150670) (lf 1008923970718318676) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007251) (lf 6789095450437302304780) (lf 2007251) (lf 2007251))) (node (node (lf 46732801155093) (lf 837769595309211702) (lf 1153030369009254462) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 1026919677798547508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972895731106496662) (lf 9371981942711529554020) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 7674638246268285353998) (lf 2072701) (lf 2072701))) (node (node (lf 10805747853) (lf 113258758045774) (lf 10805747853) (lf 10805747853)) (node (lf 12685107381) (lf 8855464076158700388406) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 124804636934166) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277079) (lf 720658410730946582) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 7969930276531855818784) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1080983764853276748) (lf 5436416069) (lf 5436416069)) (node (lf 16175177957) (lf 124807321206846) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593089371192508422) (lf 8926101548) (lf 882802290967740464) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 139646433132588) (lf 3959840787) (lf 3959840787)) (node (lf 101553901283135817486237712) (lf 1135032458745249876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852564565) (lf 7969786150348663422988) (lf 7852564565) (lf 7852564565))) (node (node (lf 14429642899) (lf 102263507484730) (lf 936857581124190278) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 9371981916323250487348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445881521099734106302) (lf 936826794798612494) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403111055) (lf 117656670355540) (lf 10403111055) (lf 10403111055)) (node (lf 17114325175) (lf 1135009369000869946) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280644) (lf 1022421579755667488) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 7969840199041750106134) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1368199) (lf 3457381) (lf 7969840206738331500580) (lf 1368199)) (node (lf 1532075) (lf 1144052852273938437) (lf 1532075) (lf 1532075)) (node (lf 6107537483) (lf 1144052852273938508) (lf 6107537483) (lf 6107537483)) (node (lf 16040911055) (lf 140754334302278) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 125351036813319) (lf 7231979461982978293816) (lf 3288473613)) (node (lf 33538661720085) (lf 1035953265466703916) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107603027) (lf 9371954913417183887446) (lf 6107603027) (lf 6107603027)) (node (lf 2089207) (lf 882782499087351820) (lf 2089207) (lf 2089207))) (node (node (lf 14563877015) (lf 1135009369605242938) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 1008906378532192310) (lf 12416622761) (lf 12416622761)) (node (lf 6510256205) (lf 1022413881966198798) (lf 6510256205) (lf 6510256205)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443))) (node (node (lf 1843361) (lf 138547525812308) (lf 1843361) (lf 1843361)) (node (lf 1441185969377509408) (lf 8265105217603160948794) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1108016365720846502) (lf 124805576376356) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3457393) (lf 828753597209968678) (lf 1384581)) (node (lf 12819243175) (lf 1035927976698888236) (lf 12819243175) (lf 12819243175)) (node (lf 5436448781) (lf 9371927887421373104206) (lf 5436448781) (lf 5436448781)) (node (lf 141303419117745) (lf 639588119208902668) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1204243) (lf 98964972666932) (lf 7231979464182001549372) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9297996781644673400884) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 8855473103149164445786) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248755897) (lf 7674521152677973508110) (lf 17248755897) (lf 17248755897))) (node (node (lf 1532059) (lf 123151745384453) (lf 1532059) (lf 1532059)) (node (lf 9224227824150620029098) (lf 1144014369366638646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913153249393756520526) (lf 1022420479438716948) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293453) (lf 855765300040679444) (lf 3293453) (lf 3293453))) (node (node (lf 88255274414891845003001860) (lf 1135024762902249558) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 9298185936127558189114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 1022420481317765168) (lf 909411) (lf 909411)) (node (lf 3522875) (lf 1153035864151556122) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 1153024869437767712) (lf 1204357)) (node (lf 15503532199) (lf 1026943869403299936) (lf 15503532199) (lf 15503532199)) (node (lf 127008023044291) (lf 131948912214092) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 1022421581634715708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 3408255) (lf 7010609521500759752752) (lf 11476885643)) (node (lf 7583703081) (lf 113255335444524) (lf 7583703081) (lf 7583703081)) (node (lf 1071970524325265550) (lf 1008926169741606996) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 7231844329804901122060) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645284720644) (lf 963870384741597238) (lf 104460584730686) (lf 10182981059645284720644)) (node (lf 101717107957911) (lf 9371909858729212428340) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108003719927611542) (lf 9298240003512342544486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606975724) (lf 7305739393590442262542) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701211852940) (lf 981897977524863054) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 138551150198964) (lf 9371981917422762115126) (lf 138551150198964) (lf 138551150198964)) (node (lf 140752589553824) (lf 1022413882771505178) (lf 140752589553824) (lf 140752589553824)) (node (lf 3195163) (lf 7305658333195195957270) (lf 3195163) (lf 3195163)))) (node (node (node (lf 565253) (lf 3490139) (lf 1153040262600785952) (lf 565253)) (node (lf 7046897705) (lf 1080990363332509798) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 1035951066443415628) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 1022425980218163268) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 5637505029) (lf 891809490222497840) (lf 13892722831)) (node (lf 12148170899) (lf 1135024762163740716) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 1144040757645852756) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007269) (lf 7231952416195958210572) (lf 2007269) (lf 2007269))) (node (node (lf 2214797335) (lf 102263507550266) (lf 140750776680518) (lf 2214797335)) (node (lf 9076653868811560468630) (lf 837769591349788726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1022431474018287628) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067261) (lf 78072305664014) (lf 17249067261) (lf 17249067261))) (node (node (lf 855771900466610318) (lf 123154228576340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228358193) (lf 8265069188806141919290) (lf 4228358193) (lf 4228358193)) (node (lf 1099008066820260004) (lf 1022435873407041568) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162407) (lf 7305766419586253045782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598023) (lf 3211625) (lf 7969876235535350530084) (lf 598023)) (node (lf 33538393350181) (lf 837768490630152236) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 1080977167783460942) (lf 5302214667) (lf 5302214667)) (node (lf 1958095) (lf 140752723771472) (lf 1958095) (lf 1958095))) (node (node (lf 5436219409) (lf 138546786959365) (lf 855785091249979448) (lf 5436219409)) (node (lf 93091568007182266614972436) (lf 1135033558256893996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 9298194958719975735382) (lf 14430134419) (lf 14430134419)) (node (lf 17114783975) (lf 891789698342109196) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 1135007169977614390) (lf 34638710399003) (lf 34638710399003)) (node (lf 1567320846489043028) (lf 1022425976594284558) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 3547567) (lf 7969732111551181389844) (lf 3547567) (lf 3547567))) (node (node (lf 87650737709102135901454371) (lf 139647037456468) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 9371909862027747311674) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1022413883576811558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 7010555466210603302938) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646737) (lf 3391859) (lf 846767996390572070) (lf 1646737)) (node (lf 16040583345) (lf 102260219002924) (lf 16040583345) (lf 16040583345)) (node (lf 52232238784583) (lf 9298167932724164952142) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153054011731607728) (lf 6051198665889813790732) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10134659219) (lf 1008905281503756340) (lf 1153029269363392572) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 963869282075770932) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9372026973210245202010) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306548920) (lf 1153006176531857422) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14698373275) (lf 125353251864652) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9371909859828724056118) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338137) (lf 124804502716436) (lf 6510338137) (lf 6510338137)) (node (lf 3244303) (lf 1153029266679037972) (lf 3244303) (lf 3244303))) (node (node (lf 125905424130211) (lf 1008926172224684122) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026930679425286276) (lf 9372026955618059157562) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443)) (node (lf 3440961) (lf 6936768493214165762080) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 792721501656055840) (lf 548869)) (node (lf 8412526037914533249156) (lf 1035947769988956250) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 1008919572671742028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 140752723509296) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 3449251) (lf 1153025969352065062) (lf 1138699)) (node (lf 16040386703) (lf 1144016568389681196) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 8855473096552094679118) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 7231799293808627335180) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 1035926879402246196) (lf 972880879913992252) (lf 12013723795)) (node (lf 65425170178103) (lf 1135006070465986612) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441748119) (lf 8855473106447699329120) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 720654012684435470) (lf 1040507) (lf 1040507))) (node (node (lf 14698373275) (lf 138546787221511) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 9298140897932261146678) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 1022418280549646358) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227925) (lf 140747421237268) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3260753) (lf 7674728328156437577760) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1135030259721961479) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 1026938369496236108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 124807186989116) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 8926167047) (lf 7674701315354766327856) (lf 9887797105876965343236)) (node (lf 131953274978448) (lf 117653516222508) (lf 131953274978448) (lf 131953274978448)) (node (lf 44535523155985) (lf 1144034160575987796) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859763) (lf 7674584201973245181964) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 1035927978913873974) (lf 1153030369411907652) (lf 10256632912558071889926)) (node (lf 135802102669463) (lf 9371927873127721943092) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 1022398488668962828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089087) (lf 1153025967741452302) (lf 2089087) (lf 2089087))) (node (node (lf 103364831641740) (lf 1035941173053407310) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216705591) (lf 102260219150394) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 1022435873004388378) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 1153018271696814102) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3277151) (lf 7010555471708161441828) (lf 1105927)) (node (lf 12416524453) (lf 1144040758115811430) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1135032458745249868) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 140752723673156) (lf 7449927759) (lf 7449927759))) (node (node (lf 1695887) (lf 119855693643820) (lf 1153035865627951152) (lf 1695887)) (node (lf 12550824083) (lf 1135026961187029036) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 8412697199984778100822) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023543) (lf 7010609501709550452748) (lf 2023543) (lf 2023543))) (node (node (lf 5972893717) (lf 981886982408585274) (lf 140751984640088) (lf 5972893717)) (node (lf 3825639449) (lf 8412553067204515938358) (lf 3825639449) (lf 3825639449)) (node (lf 1126020317460381850) (lf 140754333827084) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249050849) (lf 7674521155976508391444) (lf 17249050849) (lf 17249050849))) (node (node (lf 104463940632718) (lf 126452763508820) (lf 104463940632718) (lf 104463940632718)) (node (lf 4094107697) (lf 1008908577555513402) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 1022413883442593828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 7674728322658879438870) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014184452) (lf 3359083) (lf 972867685774458916) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1026919677798285356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 8855401038958056620110) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510795824) (lf 17181925480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 139647037456428) (lf 7674737348549831868472) (lf 10805715085)) (node (lf 103915996995733) (lf 9297978767246163886132) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704933397) (lf 8486511200076538052698) (lf 5704933397) (lf 5704933397)) (node (lf 16577650871) (lf 76972794036236) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738707979) (lf 9060384844) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124558541550665754) (lf 9371873831031705026614) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 140752723230734) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260681) (lf 792714904586289172) (lf 3260681) (lf 3260681))) (node (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 9298140900131284402234) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 1022425978204897318) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227961) (lf 7305757414586021543962) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 7010591498306157215776) (lf 286731)) (node (lf 56628540153895) (lf 1135026961187028997) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 1135020364117164108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 1022421581366280248) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 3391869) (lf 140748629196838) (lf 1812062219)) (node (lf 1071961176731369614) (lf 119852807847980) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405666967751) (lf 9372026966613175435342) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023669) (lf 675616916899020812) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 1144013270325116980) (lf 1153029269497610302) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 9371873829932193398836) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 9372026976508780085344) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 747675609777618958) (lf 2089211) (lf 2089211))) (node (node (lf 10403094669) (lf 139646433067015) (lf 10403094669) (lf 10403094669)) (node (lf 8389107765) (lf 9298167919530025418806) (lf 8389107765) (lf 8389107765)) (node (lf 53332287299617) (lf 1022431474689376278) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 6789122477532624715798) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3490135) (lf 7674737335355692335136) (lf 1335443)) (node (lf 3825541159) (lf 1035953267547095140) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1144031961552699468) (lf 5436416071) (lf 5436416071)) (node (lf 8389501005) (lf 140754334220348) (lf 8389501005) (lf 8389501005))) (node (node (lf 79174300680324) (lf 100064618266668) (lf 7305793455477668479024) (lf 79174300680324)) (node (lf 3557187603) (lf 126450682986540) (lf 3557187603) (lf 3557187603)) (node (lf 62127843418129) (lf 1135030259721961556) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 6789194529629104635916) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282175639) (lf 1135007170716205110) (lf 972885277960503364) (lf 12282175639)) (node (lf 135802505322647) (lf 8486529193584326639668) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 1022407284762116108) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 891790798524825614) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805764239) (lf 1135020364855738446) (lf 10805764239) (lf 10805764239)) (node (lf 17114325179) (lf 1026922976333365306) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069)) (node (lf 3424547) (lf 828744801116946454) (lf 3424547) (lf 3424547)))) (node (node (node (lf 581639) (lf 3375461) (lf 1153018272636338212) (lf 581639)) (node (lf 3959791659) (lf 1135039056553410672) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 1144040757645852748) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 124807858077766) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473615) (lf 123154362794028) (lf 140749300367408) (lf 3288473615)) (node (lf 33538930286629) (lf 1080987063388209196) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080987069898621072) (lf 8486511197877514797142) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7986798679) (lf 855760901323079692) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1035930177937129530) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 100061195894838) (lf 12416639157) (lf 12416639157)) (node (lf 6107603021) (lf 1022405085873045518) (lf 6107603021) (lf 6107603021)) (node (lf 3187075) (lf 7674566191972782178324) (lf 3187075) (lf 3187075))) (node (node (lf 1297089471455625232) (lf 138546787287045) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441185969646010416) (lf 1135009369000935482) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407143297191) (lf 1022425978070679588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457325) (lf 1153035863883120662) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3285391) (lf 6936804525309719674918) (lf 1646727)) (node (lf 11879669927) (lf 100061195714604) (lf 11879669927) (lf 11879669927)) (node (lf 5436448837) (lf 8486484171881704013902) (lf 5436448837) (lf 5436448837)) (node (lf 141303419347153) (lf 6493893502061884063756) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14027071633) (lf 98964972601396) (lf 936849884542795832) (lf 14027071633)) (node (lf 101716973625493) (lf 8043618184630142189620) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8855464095949909688410) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248985305) (lf 6493929531958414721038) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270064576834265098) (lf 119855693643852) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105016045559987) (lf 1035927976699134006) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451415) (lf 1022407285298987028) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 828743702276407316) (lf 3195149) (lf 3195149))) (node (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 9298167921729048674362) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960214593576) (lf 140752723427366) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3440955) (lf 7674728324857902694426) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3342663) (lf 7010609512704666730528) (lf 548899)) (node (lf 10847144912192706764806) (lf 1144034161046044762) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127008023060679) (lf 123151745450060) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056395) (lf 124806918553656) (lf 2056395) (lf 2056395))) (node (node (lf 13624254603) (lf 3539325) (lf 828759094768107568) (lf 13624254603)) (node (lf 3288703017) (lf 131948912148524) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 1080981565829988436) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 693631314737446924) (lf 2007219) (lf 2007219))) (node (node (lf 10182836929063844724740) (lf 100064484229174) (lf 936853182406590526) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 1080962874132299828) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270019068054) (lf 9298240002412830916708) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020088513050675347516) (lf 792711606051405838) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894357) (lf 963883578881130574) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021045) (lf 9298185933928534933558) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 140752723296278) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293463) (lf 7674584207470803320854) (lf 3293463) (lf 3293463)))) (node (node (node (lf 106501) (lf 3277145) (lf 936836689732173856) (lf 106501)) (node (lf 7046766629) (lf 1144039658604183652) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 1135026961187029068) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 124807321288766) (lf 16980517101) (lf 16980517101))) (node (node (lf 1216014781417381894) (lf 9060319276) (lf 1153029268558086192) (lf 1216014781417381894)) (node (lf 12282405043) (lf 981902372551442476) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 1144039658134208596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 792710506539778060) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429905047) (lf 102263641702458) (lf 1153035867104346182) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9298239976024551850036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1022421578413490188) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619838) (lf 1153035863346249742) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12819062935) (lf 117656804573268) (lf 12819062935) (lf 12819062935)) (node (lf 17114325175) (lf 1144016568389828666) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280612) (lf 1022424878290599968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260709) (lf 846759199626461206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1630343) (lf 3424615) (lf 1153024869706203172) (lf 1630343)) (node (lf 1400971) (lf 1144052852743716988) (lf 1400971) (lf 1400971)) (node (lf 5167996939) (lf 963883575726997582) (lf 5167996939) (lf 5167996939)) (node (lf 1958119) (lf 1022435876628267088) (lf 1958119) (lf 1958119))) (node (node (lf 5435957261) (lf 125353386082348) (lf 7305766438277950718008) (lf 5435957261)) (node (lf 93089501971846011145191444) (lf 1080989262411497516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 2023655) (lf 882782499758440460) (lf 2023655) (lf 2023655))) (node (node (lf 10805780629) (lf 1135009369000722439) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1026920777310109750) (lf 12416622745) (lf 12416622745)) (node (lf 8389402709) (lf 1022418280012775438) (lf 8389402709) (lf 8389402709)) (node (lf 3326211) (lf 6789140490831622602772) (lf 3326211) (lf 3326211))) (node (node (lf 15100813457) (lf 139646433132549) (lf 15100813457) (lf 15100813457)) (node (lf 1441184869865881632) (lf 8412679170193105797178) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1071983720075411622) (lf 124805576458276) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375413) (lf 7674566195271317061658) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3482023) (lf 828753597881057318) (lf 1646725)) (node (lf 11879637135) (lf 1135007169977434156) (lf 11879637135) (lf 11879637135)) (node (lf 5167947789) (lf 8412724217184495861838) (lf 5167947789) (lf 5167947789)) (node (lf 1153054011731837136) (lf 639588119879991308) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1543675923) (lf 98961684070407) (lf 7674701321951836094524) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9371783757939645825076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 9298194960918998990938) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753999134936) (lf 675618015739559950) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1794203) (lf 123154228576332) (lf 1794203) (lf 1794203)) (node (lf 9224227824150620029082) (lf 8412679167994082541622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357932669026382) (lf 1022424877485293588) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326221) (lf 1153025968144105492) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044026257412) (lf 1144031962022789206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 9371972912422530613306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 1022421580829409328) (lf 909387) (lf 909387)) (node (lf 3350935) (lf 6493992592248802672672) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 7674701306558673305632) (lf 1597573)) (node (lf 12282290339) (lf 1035951068658057312) (lf 12282290339) (lf 12282290339)) (node (lf 127008023109831) (lf 138546787287116) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1022424880169648188) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3441023) (lf 7231970450385677025328) (lf 13624369291)) (node (lf 7583703057) (lf 981897974504865836) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1026940568519524436) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7674566187574735667212) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 981884783251111990) (lf 140750239809598) (lf 12147925139)) (node (lf 105015777091751) (lf 8265123228703135580212) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 9372026979807314968678) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345131196) (lf 7674674275065304383502) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971266199692) (lf 1008919575154917454) (lf 87971266199692) (lf 87971266199692)) (node (lf 1564735) (lf 9298239977124063477814) (lf 1564735) (lf 1564735)) (node (lf 1153045214162190496) (lf 1022418280818081818) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244315) (lf 7674593214670058078230) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155205) (lf 3539291) (lf 87967910314016) (lf 1155205)) (node (lf 11342766245) (lf 1080990363466727526) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 1080987063388209228) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 1022431477776384068) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 8926167084) (lf 1153030368069730352) (lf 13892722831)) (node (lf 12550856883) (lf 1144031961552699436) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595473) (lf 1135039055815114836) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007221) (lf 7305739392490930634764) (lf 2007221) (lf 2007221))) (node (node (lf 3825410071) (lf 102260219002887) (lf 972891875030270032) (lf 3825410071)) (node (lf 1515577) (lf 837769591886659638) (lf 1515577) (lf 1515577)) (node (lf 137453652033738) (lf 1022435872064864268) (lf 137453652033738) (lf 137453652033738)) (node (lf 17249067249) (lf 140747018584078) (lf 17249067249) (lf 17249067249))) (node (node (lf 87971266216078) (lf 123154362794068) (lf 87971266216078) (lf 87971266216078)) (node (lf 4228358177) (lf 8855364999165921312826) (lf 4228358177) (lf 4228358177)) (node (lf 1099004218327990436) (lf 124805307940896) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211559) (lf 7674701301061115166742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 204817) (lf 3228009) (lf 1153029267752779812) (lf 204817)) (node (lf 26941055082509) (lf 98961147199532) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1135020364117213262) (lf 13893198019) (lf 13893198019)) (node (lf 1974385) (lf 124809066037336) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 138547391594540) (lf 1153025970560024632) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 1144040757645852716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 9371981935014948159574) (lf 14698569923) (lf 14698569923)) (node (lf 17114783959) (lf 1153030365653811212) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 113258623778892) (lf 14563942553) (lf 14563942553)) (node (lf 33539064422427) (lf 1144014369366573110) (lf 33539064422427) (lf 33539064422427)) (node (lf 1567320846489043020) (lf 1022431474152505358) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 3383707) (lf 738671709728833556) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 981902375437156438) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 8265123232001670463546) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1022418281623388198) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522869) (lf 7674638252865355120666) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384601) (lf 3424627) (lf 1153024869840420902) (lf 1384601)) (node (lf 16040468623) (lf 981886979388424236) (lf 16040468623) (lf 16040468623)) (node (lf 44535523106831) (lf 9371954909019137376334) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153054011597390000) (lf 7231790286609372577804) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10403094675) (lf 1008905281637974068) (lf 7969885255928744820796) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 981883680853688372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9372081016405773746266) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753998905528) (lf 6493974567954688507918) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12550627475) (lf 126452763508812) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8265123229802647207990) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 140752723279892) (lf 6510338129) (lf 6510338129)) (node (lf 3260687) (lf 936830092662407188) (lf 3260687) (lf 3260687))) (node (node (lf 125906229436579) (lf 1008926169741606919) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 9372080998813587701818) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473729) (lf 7010555469509138186272) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 792721502327144480) (lf 155655)) (node (lf 1026919682161262724) (lf 1035947770123173978) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98530627489893313900199942) (lf 1026933971449659468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 140749300523056) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 3187075) (lf 7674728331454972461094) (lf 1006739467)) (node (lf 855780697633505422) (lf 113254932774956) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 9298194954321929224270) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811059) (lf 7305586270103599759372) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1080962875541815348) (lf 1153040264479834172) (lf 14161207443)) (node (lf 31339772698647) (lf 1144013269854945332) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 9298194964217533874272) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 1153009475066789902) (lf 1007707) (lf 1007707))) (node (node (lf 10805797013) (lf 138547525812300) (lf 10805797013) (lf 10805797013)) (node (lf 68723570860085) (lf 9371927874227233570870) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510288977) (lf 1022420479572934678) (lf 6510288977) (lf 6510288977)) (node (lf 3277077) (lf 140747421319188) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342673) (lf 882793494203629600) (lf 1204363)) (node (lf 1384489) (lf 1135030260460388448) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1035945568885194828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 124807187071036) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270128132100) (lf 98964972404780) (lf 855780692532379696) (lf 9887797121270128132100)) (node (lf 1466419) (lf 119852807913516) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1026943867054456916) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7969732107153134878732) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 1080963975053443126) (lf 936856480941473860) (lf 10256777027746147745798)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210304249880) (lf 1022399588180606988) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 14093884496544902529118) (lf 7674728318260832927758) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797015) (lf 1080977169192976462) (lf 10805797015) (lf 10805797015)) (node (lf 12819325111) (lf 963872580610654266) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 124804905369626) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 6936804516513626652694) (lf 3277089) (lf 3277089)))) (node (node (node (lf 122887) (lf 3318163) (lf 7231916400593078714404) (lf 122887)) (node (lf 12416589993) (lf 1144040757645852679) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 1144039658134208588) (lf 14564270277) (lf 14564270277)) (node (lf 8523735119) (lf 140754334285892) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 119855827861548) (lf 1153040263674527792) (lf 1187857)) (node (lf 6863008549520194945170) (lf 1144034160575987756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080978823360086160) (lf 8855419057754612645974) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800679) (lf 7969840193544191967244) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 1008908580172857402) (lf 17180721246) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 9297996782744185028662) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305365) (lf 1022398488803180558) (lf 6510305365) (lf 6510305365)) (node (lf 17248952545) (lf 6493974571253223391252) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 126452897726548) (lf 1318945) (lf 1318945)) (node (lf 4094107681) (lf 1026922976333430842) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798918) (lf 1022418281489170468) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 7674737329858134196246) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187975) (lf 3391851) (lf 6789194543922755797030) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1135006070465789996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 981897982089117834) (lf 9298122896727891165262) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 141303419363537) (lf 5534662810227242549260) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456909) (lf 819754097153851444) (lf 891813887597920312) (lf 11879456909)) (node (lf 99517816152213) (lf 9371765743541136310324) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 8855446081551400173658) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001689) (lf 5903624714399380570126) (lf 17249001689) (lf 17249001689))) (node (node (lf 1270046982567772170) (lf 117656670355532) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550600218) (lf 981884780365381686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 140754333843470) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293449) (lf 1153018271562596372) (lf 3293449) (lf 3293449))) (node (node (lf 8338730055520019054755) (lf 1035945570965700694) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 9371927876426256826426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807456308923179341512744) (lf 1022431475763118118) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309881) (lf 846761398649716762) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 7674674284960909033504) (lf 548875)) (node (lf 10846928731713944436742) (lf 1135026961791287386) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 127007083520195) (lf 1144027563506122828) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958059) (lf 1022424879901212728) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 3416479) (lf 6936804530807277813808) (lf 9597722763)) (node (lf 1071961176731336846) (lf 123151745384492) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 114912858267791) (lf 9372081009808703979598) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056437) (lf 6125012663782550487052) (lf 2056437) (lf 2056437))) (node (node (lf 1220629) (lf 1144013270459334708) (lf 7674737351848366751806) (lf 1220629)) (node (lf 65424633159703) (lf 981883680853753908) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 9372081019704308629600) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 1153012773601722382) (lf 2056411) (lf 2056411))) (node (node (lf 12684845205) (lf 139647037456460) (lf 12684845205) (lf 12684845205)) (node (lf 8389107757) (lf 9371954895824997842998) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 1022435872735952918) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211543) (lf 7674566193072293806102) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3178841) (lf 891800693458386976) (lf 1597587)) (node (lf 7046766631) (lf 1035953267681312868) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 1008926169741606988) (lf 5973286983) (lf 5973286983)) (node (lf 8389500973) (lf 1022424880303865918) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 102263507337260) (lf 7674728336952530599984) (lf 1171471)) (node (lf 3959873587) (lf 131948912214060) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192721) (lf 1144037459110920276) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566549) (lf 7231916387398939181068) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429659287) (lf 1144014369836744758) (lf 140750642544708) (lf 14429659287)) (node (lf 135801968320663) (lf 9298185932829023305780) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 1022408384273760268) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 1153030365788028942) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819112087) (lf 1144027563976278094) (lf 12819112087) (lf 12819112087)) (node (lf 17114325179) (lf 1035930175722324026) (lf 17114325179) (lf 17114325179)) (node (lf 64328477483045) (lf 1022418281220735008) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178789) (lf 7010609507207108591638) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171591) (lf 3391845) (lf 7231952429390097743908) (lf 1171591)) (node (lf 3959775243) (lf 1144046255673950320) (lf 3959775243) (lf 3959775243)) (node (lf 5302231115) (lf 1135039055815114828) (lf 5302231115) (lf 5302231115)) (node (lf 1974511) (lf 124807858159686) (lf 1974511) (lf 1974511))) (node (node (lf 5435957263) (lf 125351036813317) (lf 7010609525898806263864) (lf 5435957263)) (node (lf 33538930286613) (lf 1135030259721961516) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1153025967607234572) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1080966174076698682) (lf 10805780631) (lf 10805780631)) (node (lf 12416639145) (lf 963870381587398710) (lf 12416639145) (lf 12416639145)) (node (lf 8389353557) (lf 1022407284896333838) (lf 8389353557) (lf 8389353557)) (node (lf 3227907) (lf 720657310548230164) (lf 3227907) (lf 3227907))) (node (node (lf 1319065) (lf 138547391594580) (lf 1319065) (lf 1319065)) (node (lf 1441185969646010400) (lf 1144016568389894202) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 135805189808295) (lf 1022431475628900388) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 82470352175126) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3375473) (lf 7305739406784581795878) (lf 1187973)) (node (lf 12819243179) (lf 981884780365135916) (lf 12819243179) (lf 12819243179)) (node (lf 44535388872717) (lf 8855419053356566134862) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347121) (lf 7305550241306580729868) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14027202705) (lf 98961147199495) (lf 101162049847352) (lf 14027202705)) (node (lf 134702591025301) (lf 8264979113515059462196) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704818709) (lf 9298185953719744233562) (lf 5704818709) (lf 5704818709)) (node (lf 17248985273) (lf 7231799294908138962958) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269907) (lf 119852807847943) (lf 1269907) (lf 1269907)) (node (lf 105016045559963) (lf 1080963973643927606) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451407) (lf 1022413882368851988) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 1153024868632461332) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 1135024762768031830) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 9371954898024021098554) (lf 55531042086981) (lf 55531042086981)) (node (lf 909421) (lf 140754334040102) (lf 909421) (lf 909421)) (node (lf 3473723) (lf 936833391197290522) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 7969840204539308245024) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 1144034161180262490) (lf 11342766243) (lf 11342766243)) (node (lf 118211393151171) (lf 125351037141068) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056363) (lf 124806918635576) (lf 2056363) (lf 2056363))) (node (node (lf 10403045515) (lf 3359103) (lf 828759095439196208) (lf 10403045515)) (node (lf 3288702993) (lf 138546787221548) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656526) (lf 1135024762163740756) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056439) (lf 693631315408535564) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 927841587722567734) (lf 1153035866567475262) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 1135006070466052148) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076770979996205891734) (lf 9372026978707803340900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304224719037) (lf 792711606722494478) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894349) (lf 963883579015348302) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 9371972910223507357750) (lf 16980091067) (lf 16980091067)) (node (lf 123709555343520) (lf 1022405086678351898) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326231) (lf 6936723451720333836310) (lf 3326231) (lf 3326231)))) (node (node (node (lf 172037) (lf 3342681) (lf 936836690403262496) (lf 172037)) (node (lf 3825606697) (lf 1144039658134208519) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 1144034160575987788) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 140750239850558) (lf 16980484325) (lf 16980484325))) (node (node (lf 1216014781350232070) (lf 113258623778860) (lf 7674737344151785357360) (lf 1216014781350232070)) (node (lf 12550840499) (lf 1008923970718318636) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573321) (lf 1080990361923141716) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852433461) (lf 792710507210866700) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 927843786880041018) (lf 972886377472131142) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 9372026952319524274228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087579) (lf 1022424876948422668) (lf 6376087579) (lf 6376087579)) (node (lf 1153061709118554302) (lf 972855591146553358) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12819062927) (lf 119855693643860) (lf 12819062927) (lf 12819062927)) (node (lf 2089151) (lf 927843783457488954) (lf 2089151) (lf 2089151)) (node (lf 107598678076771388835266596) (lf 1022425977802244128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 846759200297549846) (lf 3309861) (lf 3309861)))) (node (node (node (lf 139271) (lf 3457383) (lf 855774096133701668) (lf 139271)) (node (lf 12550758563) (lf 1144052852273938439) (lf 12550758563) (lf 12550758563)) (node (lf 5302214723) (lf 981897974504915022) (lf 5302214723) (lf 5302214723)) (node (lf 17114718415) (lf 124808529166416) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 126452763508780) (lf 7674701319752812838968) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 1135032458745249836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 9371972927815693402198) (lf 14698602707) (lf 14698602707)) (node (lf 2023639) (lf 1153029266142167052) (lf 2023639) (lf 2023639))) (node (node (lf 12416393365) (lf 1135009369739460666) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 1035927976699068470) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402701) (lf 1022420479036063758) (lf 8389402701) (lf 8389402701)) (node (lf 3416479) (lf 7231862348601457147924) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 139646903238740) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8855401027962940342330) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 140752723410980) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391797) (lf 720660609754202138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253521) (lf 3539313) (lf 1153022670817132582) (lf 1253521)) (node (lf 16040468647) (lf 1144014369366392876) (lf 16040468647) (lf 16040468647)) (node (lf 1695823) (lf 8486511193479468286030) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 1152999579327774732) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812111379) (lf 98965106884660) (lf 7969849227131725791292) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 927840484519936052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 9371981937213971415130) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753999134904) (lf 675618016410648590) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12550627475) (lf 123151745384455) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 8486466144289054965814) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357932668993614) (lf 1022431474555158548) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414894044227608580) (lf 1144031962157006934) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97926681115943860034904068) (lf 9298194943326812946490) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 1022424879364341808) (lf 909355) (lf 909355)) (node (lf 3375425) (lf 1153011675298037792) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 855771897110446112) (lf 1138823)) (node (lf 15503515811) (lf 1080987064931844192) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 139646433132620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 1130512370738184252) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7969840213335401267248) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1008919572671741996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523156041) (lf 1035947767908483156) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056419) (lf 720652912501719052) (lf 2056419) (lf 2056419))) (node (node (lf 810731505810817156) (lf 1008906381149601846) (lf 140750239891518) (lf 810731505810817156)) (node (lf 105015777091735) (lf 8412697181293080428596) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 9372081023002843512934) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 828740403070435342) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831690900) (lf 1008919575289135182) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228341815) (lf 9372026953419035902006) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 1022420479841370138) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 7231916392896497319958) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1220741) (lf 3342685) (lf 140748226543648) (lf 1220741)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 1135030259721961548) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 1022435875822960708) (lf 8523751535) (lf 8523751535))) (node (node (lf 1171595) (lf 9060384812) (lf 7969930285327948841008) (lf 1171595)) (node (lf 12282388643) (lf 1008926169741606956) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353737) (lf 1144046255204073556) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980549861) (lf 7674674273965792755724) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 963872583764852794) (lf 114356189380688) (lf 5972893719)) (node (lf 3825655861) (lf 7896044233139708969014) (lf 3825655861) (lf 3825655861)) (node (lf 137453652033690) (lf 124803965763596) (lf 137453652033690) (lf 137453652033690)) (node (lf 17249067233) (lf 140747018665998) (lf 17249067233) (lf 17249067233))) (node (node (lf 104464343318678) (lf 125353251864660) (lf 104464343318678) (lf 104464343318678)) (node (lf 4228325425) (lf 9371873833230728282170) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 124805308022816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 855766398881218582) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3260777) (lf 936838888755429412) (lf 335889)) (node (lf 33538393350157) (lf 98961684070444) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698537163) (lf 1144027563506171982) (lf 14698537163) (lf 14698537163)) (node (lf 62129454063665) (lf 124809066119256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715087) (lf 138546786959367) (lf 7674728341350577111096) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 1144046255204073516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569875) (lf 9298239994716249522262) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 936825694615896076) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139161) (lf 113258757996620) (lf 14564139161) (lf 14564139161)) (node (lf 34638576050203) (lf 8265069186607118663734) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1022435872199081998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 7674593213570546450452) (lf 3178761) (lf 3178761))) (node (node (lf 11476967587) (lf 981902375571374166) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 8412697184591615311930) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 1022420480646676518) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408183) (lf 792718203121172506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646745) (lf 3473779) (lf 7305766428382346068006) (lf 1646745)) (node (lf 12819194023) (lf 1008908577555300396) (lf 12819194023) (lf 12819194023)) (node (lf 61029271347279) (lf 8486529207877977800782) (lf 61029271347279) (lf 61029271347279)) (node (lf 974965) (lf 5903633720499123699724) (lf 974965) (lf 974965))) (node (node (lf 12013707411) (lf 1026919680013271092) (lf 891816086621175868) (lf 12013707411)) (node (lf 1499191) (lf 1008905279020564532) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 8486529217773582450784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140753864687800) (lf 7231844330904412749838) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 14698111123) (lf 126452897726540) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 8412697182392592056374) (lf 4094124085) (lf 4094124085)) (node (lf 6510338081) (lf 1022405086409916438) (lf 6510338081) (lf 6510338081)) (node (lf 3326223) (lf 936830093333495828) (lf 3326223) (lf 3326223))) (node (node (lf 125906229469349) (lf 1008926172358901850) (lf 125906229469349) (lf 125906229469349)) (node (lf 125357547602052) (lf 113255335444556) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958125) (lf 124806381682736) (lf 1958125) (lf 1958125)) (node (lf 3522881) (lf 7231916398394055458848) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p34473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a463051a5a34a498c61f854d1959498e2a38549183946966748c350aa6328a3b6d1a50ed94986211849aa4bf14c42608082a4bb013c029828aa4b7038c1465259873e2e8292bc6c70d9e2e8292ac2ab055e2b92929c313113a1f8644287e0a49b1ad443ec88510fa1a2a3ebc88f0fad20ce44188329ccb1e843bbc8870eed394e4198e4791061e92714c3a107462d1a70fccfd1bdf15346294de191121db2622c15d17e703ac041494d8a8e274a380cbf324a61a7c34b860b0d1e19dc33a86f7249a091c0778701129a020c8c780550ba6311452147018e02253602080431cca37642d88e468e0303bc34786970dee091c149924d0106463c305869f0d2e174c02a86ad0c4e1a3c37b833d0e1a1c043888c45129a29241c183a1079a47e438a4c459cca37bc2e28e5297e7494c34f86970c161a3c622924d17e619dc33a85b90dee091c07780430106463c6f087111c5a0e3c1c188b09bc3182c34f86970ba601543888a4312ae37841c088e09bc338a46f085c51c3d494e34b860b0d1e19d4928c4490de9493e076808297e731143888bf31c5a0e3c1c18a8097e731143888bf315ae0e047164af1871a0e0c578524d8d2e1a3c37a815f0ded492e3b688890f1d33162b18cc49407280c5008082a47f286450d8082988b48fc622870f2496153c2ac8c308803010c20047658eca045c4368786a35f149c03291af1069492e3878c9d0aa2305a924c7631106208a923c04f05211ece44187b2a48b28d451c8082a47f1c4491f839a99df038c0414c458e1e33bc659854d1889490e8ab83cca483057c041523f8d3e1a5c35e86f705d216ea91ec24d07120d9a91dc64f051948e626b83e3083d48de11881eea43f1c3c2a0853f0c1a487a8f2c70d0cb2479291ac709074a47da919c8851051205e32084a30bfa205c242523190ea18f4435522f82be091c916c0ef010548ae40087f290af21d442b51bb8e120e948dd5229883a1742913c8970fd2489638287290d0a0d8a911c7050d920e843945221a2fe222a90fc69b0e714876384839f2375486e07784cd01020a928dec5a12379486636386430e4d485e30886a30a85485620285c6a3bf1c44433837922a60b0c16291dea4271e843ccc8870f3148468d7806490cf1c4430c825704b245423f2c8830fc9205e433888f102d1f9e42387e6a41f135427e520d825a020a3aec75d0f8d482e31f872690d721ac2fe52098c961cc2903c64f0511477636e87308a8b1c4435382c3058a47742a2488d8e2205ec2a0853f0c321a9c1bd47578eae2232902c4a30cc9480e3ae888b0e294806129861aa3ff031424b51fd82e647ca396c7050e5947ee323872c8e6f192c39b51f9911a223c3fc51f78d961caa8fac51f09f947ce38882bd07520dd28f8c71107560dea8f7c711030a457a28cc6e5026a0cea289c5190d36144a8f6c46108ba00ca8f5d1c123d31c1436386430e51172e2d085caa3cf169c329841d0dc217628f2c3ad0e65478e1d9873290cb1d7443285fc907717f4445889910c91d663ac883a8e471c4439151e1911e20e28efc46523bb118c01944c9899220e204ec09d07ca042c01951db8532198a42ac855113947662d485ab0065475e36485710e4d4756446888f10e11d363a687770165474e8aa886e8e470e5c39151d18c7e473e3828728a39b0a6433251cb8e220eac12991b4a393169435f86370b75471e38891b4a38b031412983ab0519470e3728135066947068d98896a37f1a9c28d4855910a21528add15b0bf946f620285caa3770abc1b151b989a213ea8dbc4d70dca04d428d47278e0a1c9a8dac17306f546ce44c888aa36303ec08f51af90da1d928d6c2c10d52041c19a51ab87b610828d4c041047a077410242fd863e0d5a179c2f30d2a0bf28d3c783234b22243d1416d89ae14fa0b5c16d001605aa07fc10101fe1aa28d1c2b706e5468615a8334a29f1b8c8a7519f88821234263519d8d3a1a9c288519ba3363fe411d9006a33708dc11c9010a33300fc0ab8082a32f169c2e6861aa32b077410151938d7a0bda1fdc5a50b520fea818d193205210cc81b5023a04640c42159028a04710c421b9022a32710ec21b9024a32300f40564ff5847208d47fa518f80a60904041518d8d7a0bea8c5c193032e0bea3d8c8890f61462611e805303ba0892405c8871015461e38586370d7e1c728c2c87d110a1fb28c1c0770a654606268851f09f5060e32d849a82ff05fc0c18032a2c3135c38791610a8a118c210517f91321fa2264c7571135130e261807b099143d609a81c4a1e7105c0194ec5a1e63b1423790f4a2cb167c35a862b22c945f619f83cea2f704d428a5179856e0bea8bbc70b0e4545d62d285b8a2e71e44441877a996f1b943544c499892154c65b47ff91460f443adc75b0ffd45c622386f4a2df1c3c26b845f0a7945b63879160a2cf1ac431783910e29458e382916c8fd71c148b3875d1116458c3f58757113645b6395872d0cfe17bc38a516386ca1a048b1516b913645a644787eaa2cf1c143f4889706ca1a14395516583da16da8b1c3670be21c528b0c45f22bf135c2a2515d8bfa226c8adc88f10cd45661ed843f0d760ff28abc7f722ab226444b51538a861a9c1bc51518a86137426f8032a29f169c32a82230bb1453636f8738a297159422784050909452603b807d0549) (ReplayFast.packedGroup 6 0x1c2c38f41e78b56079a1f3c5a907cd17662d385d8826f014409b411f807e047a2ddc5a50b7516f62d285bc8baf169c2eb45d58b4e17522e9c5a70ba517462d385d084030104100420980820822102c0410409081e020820687f3010c1fc43ff80860ffa1fec04307f90dce388837286eb1c441ba43778e220dda1bcc71106f1459e38191668b7f16942df47218e161c8238ec70b0e391c6e385871aa5371c0c94d51978082465a960c6332505485e387921687f7010c1fd515980864562754c25f04b63aa23a5c74b002d4afe21185a907c61aa295dc6a9021a4aba958c61304b2095c35484db89b2136c01952af8c264aba939c145007649ca957c611013e4762956d01b21a20f2c85140ad834a067c04880ac8b93190c2e443e187c21082955c6910d321bd2511c5a70446288a954c6bb0de94a7e31581ed04c94a6e383870519f948a636b864d236b169c9145171a53e01542894cdb8d8e1b2466d512f86a246d2633d12f0ad2159c633512f98f615c46685089a11244ba2dcc6bb22e216e237fd29b0dfd4986015846124c14a7e36b85130a2a0f8c210529b8ad2158c63846ff98f615bc67446fd8dfa1a3437f529788c2030404f52778a5e49da901c69d0d2a479637a86f702be0d5a8dac34f010546ce36c834f0ded465e03580230409240e0288053067504b636c8351025a0cd2474c24d074a46ec3f9c7f310024a7a3f4c70323651d763ae87e891cf1f5416b8897867a1bda414c4ef05b9206635686270e2b1c0c38a47298b4e288a136d2970c9e2064381804325061c0448192031052225c4a488ff11a209341d0929112421b2c8dd87f31002228c8f48729145a191c2d386d50ba6489c4d086750ba209b42459196912f2064414890324061c0c31386ad0e2a222c44c88972522239c474894b87460e8448848e98082010c954905891cf480c3818715111622643f4804325060e748f588e70b4e1b5496048e7a4064abc46b92951295225e44b87e9103220a44819203252e23a4453839b049a46ec1d090f911ce1b6495548299032240c94b804325061c048f29291105246d2901c38f070622ba8dac70300864a0c4ac8a3511c624bc1c186270d5a46d28f2c64f0e0623fc47488a7121a189c35683830da6478c47391b5a4064a52481d2b710324a5c8f2929b2576010c94188ff0c4e1ab48da86d50db2240c95888e6a36b2064380929723ca4a6c12992bb0e06010c94188ff0d5a189c38a888b1132225c95591b500e201cc34a82bd06ae1bda955c39d23d2240c2d392c0a3cb1b4c8f25297859220641c692ab252e0e6c71552ab90320e34164807100e61c0494b839b25560d5c95f52ab871a193c02192830db2478c95692ab146a25241d090f8a5570e3402092ab20aa43e40f683a1115d4b1616b826525871f6c3e6c8750f994ab61c686b100864a0c1ce92c1255a0e3435880410c4e4aac8f5905503da235a955c0412556238a94bc70104a64a5c1d592c30d3a46d2961c071059201cc1ab82530e021bdc34a91b4a55b28d495688d0a583193c2e98273244d4afe01f8041257b41547b782d121a14a5e1298701252d4aee1be838f256a229a95cc03f008235cc6e482d11c154ade1c992b5807e010435e9178a55f248435692aea53700fc020890d0d7a4a6a959c64d097212628abd157079d4ac61d191eaa55f2484491862723d5288e36a8a22a55b18bc8f58a2ca55707b482a52278c9219da8d9c7152366489a954d11f0b62443240dc87510354a9e2b68726a54b1fe41e85203a4061fa2951c8950eb60f328f5c70323d61c52939c4ed24e5449628186a8a11342242e29124a5430b1c35452918d7a4a4294fc8a323d14a763e38264a5370adc1c982faa5330b5c429c85310ea1f6a94bc2bd074e46d294ac24d07024872949c851110a1f2a869c2a9067e0c427b8cf7105a2434a8c2d1850d154a4601f8041056a0d3417c528f83da372240cc8190082375c40c8043250628cc72285b11cc54a361148deaa51709c413c837aa4d7019493580a8a513193425c8674a50b193c12983a70521206602192831466206435e89cf00824a144c1928787de4172942c90903da2372511c6490ba52066380881914aa20a63699208903b45fc3fb4819903226ac32686750972260c5118553139d206640c85690ae2288c4f786d70a521bd240cc64f250a288c32387050cea12744c1844f250e121440c881d110a212c41488a125121bd436286d90e5e0e8c49552898a3a14a44f789cf0d9246e2943c40325121bd42e88529250d4a2636a86d7250f28fc20289eea50b11dc2bc864f0cea01bc03a84c4a507169435d85b89bb321d44294d459c12376412e8d448e9b011c3a640b5808e02d22e3c6430b8d1d8e441876300c91ea641381cd0fea1ea2924d24900c94a0635686270b3e0be417b81e906fa16d438a8851110a224293fc151010549f628481c29ca7394c292527b86a2020a93cc82f0f1b221c3c652778a62020a5f9c15b17e521ee447887b0d151d963b28064a4eb0734723ce470f2149ce936811724e320c43c1c8890f0549be2a88c40a4db10d4293526b9bc21d82934c54b24c9499e64d8559185d49962a8854f182931a607a812698c7318c2af85610ac631a2631cc6318fa15ac6694c638ada15bc631526398d615c46614cc9999215946394c618ace)) (q (ReplayFast.packedGroup 6 0x1b9409a91bf0a314dfe37186550446174a9bec8510ff90ce6360917686630ce434e8330a6f726442b789b6a6f300941fc53778f5a084299fc0dd267d042608486a8a6eb03d408b47d18f0a1f429b9c1e104090c9635d85ba86370c9418d86a88f6f1edc3b9537181ee045a422c77d10894dbe3c7936d8f06045a9b5c53726c54da600580a4a6cf03d408b87810f1a21b23c4c7b70f114d860439360a6cb37843bc5329822a4ca4093536181664d843bc536381f205a409387910f394d866f080a4a6bf0224051935d82d21e643b55225a2aa45fc912535b8ff21fdc8b4915524494d663528699066d4d5e384935510c21fbc44f9224a6ab1a0c3439353a39e4d468b58362a69f117c2a150f389b64cbc288813321e54d361218204a6970914101534985524d1e19f82d6a68b1b64199534382764ce407c877b0f22049a579caf30702299a9a0c38b06fe2a0a99fc08f23214cf62b3856d19c51a163428362a67703340659002a6730234059533781b2033c77e4f57806e00ec01c8f569bd3392c6f485c51cbd4cd62758116a6671d8442085eca66318bc35787148feb1fd43cb532f89b614522e3c6c723d221542e3532d821a00ca5f9c43f17e5332e0ec81ee998b335c6628cca94b70e3c1c1838d14b54c8e15e9322a6570454994c7830f1d4c1e1299306a64f08d490853098c524c22992c2ab06fe0d92991c3a704a60dea990c6b90de94c3e36c930ea63f088c19d531d867e0aa41894875869a21d298dcbbd09422ec298cc2bd0d514c3e35e930ea36b194c37091b4a62f07b435a85b4a62b17ec1b553138d0a1cba43ac2b523251b7e36f865910e94c4635c86f8a61f0d3437c530d856a0d3417a530b81a202a297ec1ed05ad18b631692fca6130fbc2db52ef87260adc97753078726468a585cb0309422c2a982c39325f545f61c6917ca6071b8435453018d8645d297fc08f00654bf63178a948d9f1684367887ca5f70adc1ba425984b20dda97cc7630ef547d626891f4a5ef0abc1b247dd8fba1a2a97ac07709994bce3c1875ea3bf05ec8ef4367870209341b352f1856e1aa2977c25306f1492692484b2a5db1b5496f52eb87be0fe2974c62f071e1c52973c6b710f94b964008822a5c7100c2e852e1a3821c5296fc6550ba14b760f08200a5b70f6c20f52d98dea1af41ab52d787e2202403252d58c6e1afc38d52d388861bd2968c87b11354b3e1298290a46f18dc91b52cd87260de2965d1492517091c1ab52818ec249ae3e1820ea4c30a3414782510449497e1178762a29718a48a5523d82521e343aa52378d7e45d290ac3970e3d47de302871aa3c719643698730a3bb1284898487f894221fa32bc65723b945861218208a2a71ae437b515189ae14f28a5c3ef0b6531a691984fa892718342494bf387b6108a473c6b511cd226601a926a911f1c0c9404817889e205a444c01f24c112fe25f925e910f1c3c8a845b98b4a16e2442c6cd2429220e02a916091031c448a9487f8c8a452a2e4c5a10b9121e6372917a90eb1c348f148738e224a2a436c04918d1171e2d085c690d7091c5f948698e1248f2431c039246d0bf60a882fc90bf1c148fb485d81ce0a921b3c70906cd16ce2cf85b2822b00dc08a41f5807207d20f8c03903e107ce01c81f283df00e40f743f380760fca1f8c03b07e10fd601d83f4814f00d405340a3806a028a052c035014902a601a80a88253012409441278092049a095c049025504960248124823300dc08c40b1808e02c2059c047016502de02380b68423012c10842138096084a107c04b041d046e01b811a87ef00ec1fb41f7807207da10ac04b0429045e01b811688130134204440b809a102a203c04d080d1036026840c8e571c1439547c9911e1f22427c88f109d1da644c87688ecf22643b3475190da1d42403c86d100d1f0643687c08f6b21b43da477190da1dc2425c86d10bd1df6436877c904b21b4412481190da20423a7c8830e9d203e441885c900b220c40247bf91061efa3c8c8830f211e1644187849003220c40747dd90021f723e7c8010f9d20b6425882c90c321d4435485190ea21ca0edc88503b51f6644287d89093221442847f58fea212241fc7f5107d20263fa8808908f1fd443148378fea20da413c7f5104d20563fa88149083211c43047d3908e1f4a3e1c8470f851ede42387b690072224401479b91121e6a3a5c8870e951eee44388408f5b221c3dd468b91021a2a3d5c87f0d151da643c868a8bfb21a42fe41db8f5a076a3b3c7ab03b501963b480648ec31d9c032475f8ec201923aac75f00c9005e3aa80168ea31d4400b47538ea6005a3a7c74f002d4b26451872e9073226c44788390a7147ee38291fa86c71c241b1436b8e120daa1b2c70906c90da638483688e5f1c1439745398e0e14e22dac59f0b6916de2cf85b687c301541f047018e161c0291cc05524711cde3868736a4131c3490451dd8e1a47728d8c03f236146ae02a91aaa38b196c8e251d78c8e475a8afc70f22bd05b6387816ca3471c448d15195847a4652963c0e923210896029822488470154211442780aa109a210c0550841107e02a841e884b015421247358e1a1cd2399c70d0e651cc638687308e731c3439c514d8e1a4532101c0410405150638785408a7f1c3c29f437b8e220dea29ec70f0a79150e38785428e3f) (q (ReplayFast.packedGroup 6 0x164089211000a101aa36c449091e016c284937f084951ae0e691a7022d51a622283f8a8cf0234058546587860ef46f954638b62329aa30d4611be60f2c7055461878e0f246f8545f812e47629a1c0cb268551761a68204a8b701440299358a8b34abca2bc0bf23b151560b7817123b150d6a1a8dc71c160b4c6b8545381963572a28c1b11c5d513e32f8db8a89b11bc06a80a8a8970b3c0a18114a89304e4a23c0f50249511634c86a50676240c09892aea8871a6435281b1035a0ceaa20c2791ab150c62d88dc8a85b50b472184331cb14a36a18928d1ba950fe1698ccaa87b0344a1dc08901454d362d285ab269950e606d80cd1ab950de1698b12a86b50d46b982cd1ad950d616782d11b913886710858d1c4550ce1f78e1ca86308d41178dc2a85f00ec01c8dcaa85b10ec21b8e3ca857034406c8d3aa85300dc01d8d74a84f0bb410254258f26049aa11c13f09ea049c93c8520a843028c3b6c76d0399507e23d9248840b16942d58204a83b45fc3ea541b8b6236d2a0cc3cb1bfd505e09d8126a82b01340248d8aa8270544a08c6990d461452a00d40f280236eaa07c58b0b123952a05d40b1b5550364208760a81717146db5409888a0ff2a03c5db1cc5500e1838d7ea803161c6dc4415807e10529fec6990d4a0ec419a48099baa35ec1688e1687ef019440483f6a74311146c852d38b4a169c65a8cbf0bb632ea931c89b22d20d92928c1ad066946b670b83cb1c0139766e385b11c1d39362d285a7143a286c2ed8a1e9b2303a426649c181d21312480c6990d22494247ac6990d224b4a102c2450409229635a85b105ad20763928c6324c5201e6d78da905a235aa2e6ce4d1cba13dc6c8441581fa02448ec43738d7e45da197c39f252a20741e840598092016477c427783c60b1a02dc1530a1204da02cc2770d7a012c787805906463c8413b804d1e5e46c477491590d763ca48d4832f1e7d016613b804d1e5e01648ac8f2880b324047748415009a3cbc1b985091e723cf4278827700963c3c27688a500b223d402d85cd0b5a46a478485b11e7d016e02885830b023c1c79a814f01da020c8c7823d1e420b44784405989da13c4004800700b2016c16486c1023227443c3878b100e20dc1f885570a41240613b86bd2361173e1ed83fc882b013479783730a123ce479e84f100963c3c20a8441087e462479f8f351e523c242c085b109d21736004805900b614841fa880710690dce13b804b1e1e3cfc2e78f390b9a01fc0408137005a03ec1b982248b9b173c79c8f3f0b9a500409b45cd84ee0134797802f01f6108c1b9cee9009a3cbc0258f0f0b9a1a3435e91590d760dcc7948f0909da16c44e045cf809a3cbc0258f0f1e7e09dc0a9813701f61af48ac86f10d763ba47948f2123520cbe78482d10b62240213bc04b1e1e01347978d671aca09dc0a9850908860cbc09b802f2742173c211432f865e0c8c37b432988be125a13bd3fd1e0e012c787804d1e5e09dc9fc804b1e1e01347978d671aca0ca4017802d020a0894a02808108450ca60a7804b1e1e01347978d671aca04dca0281af03c63c94112823f04823c641df8f2084ef012c787804d1e5e01446b38d6506560cbc19483231e4a46b435494051e420f8c27083bf1e32500c95f84270882117c13b8496a807012c1118f0ea7fb01347978d671aca500ca0293fd009a3cbc02593f91e1d5016286850f0d51500e0258f0f28060134797832903c64fe41125403847e090478c83cb1e414ffe3d1878302294ff60258f0f27fe4ff4a00c1510df94ffe19783230df14ff609b802d0dfa4fee1208224a7f3173c37a51b1829a46c29fbc1dd04014fd611f85d686e746a42e942578586095c1b953f38daa1742338c6e90dde1aa2335c6710cd6186a9f8c051009e07129f7c545030a219c1bd45458d4e15129f6c16109aa14e29f5c6cb239d08261228208a7d300b410253e78c9219d29f2c77d0f3d4f8e36c83348e4f4b84393467d83da1f7233dc67d0bfe19ea442c5a111094f8690b861aa7bf400c80e83bf201d15162a184650a894f7626b8510a54f1b2495353db8eae1c5298cc6d926314f662278484a3df47bc0c2861906f54c663889318a7af48ac45191cea7ab06149a753d38746473a9e8c5db0c7a476a9e7c1350a254f368e785f706c54f2e14c8264a7931b842e853c7857a0dca8edc62523b54f1643087aa8fbb4d2415487dca787100485a53c18c7e0e849ab53bf880a475c2b8889f103612129dec81d07994eee15a86a8a7730a641e653b78c7e188c2558660a76b09341b1484f909e21c29d9c7cf10ed4ec615d811d05ed4ebe34d86faa75b1b641a691a0a7571ac41c38714a753474c3934d05989234129d3d3a727522a9c2a58ab0a753151c2aa8ac4a74f2aa455f854f159d4e960a886f10dd6174c19193a3826e4e8608381050d514e7e203877f902a1dfa9cec251043e195414447a981b21ea4258539b85720afc1ab538b88560f6408b938b07e11f162e28211081a20543e253998f1a04929cbc2ed023d126640a87968927124c24c47d38ec21f4c14f5377a6ee1eba96cc449010201fc96c539581de13329c9c08100fa14ca9c8c1250022083a9c7c29901454e360ba853ea71720243c553898fee0f3a9c3c65f228d4e162188762a7071884358838d0e294e0615a9344a37f) (ReplayFast.packedGroup 6 0x4dfc68f55718c3e176c9e8884f262d55a668c81ed0c3e1acc9a487db1bb216dc1f78c52a63f1b8c98f5545aa8a14f2161d569058555be028804f038555b607782a4aad733dc66e856b191155a61cb8372a48f014c9235567810208042dd42c385860e74ab2c2532ac705cc1bb42678c4a099aab0c70709a621eaa78c0e105494fbe0b9955885870e7439f8a5514b20b0c8cec18527dd0b0e39f929b19fa5574269837d073a0e4c59c817303a61adcaaf8c8f04a60dec16282c30d4e1a745d0833f1a422b8414c8a5914aa1aec38881c1037e02fc01995610a524674a78841b1a3e168492b87dd03d216f2ab0cce1026e15ac0a891492129557e06281c0aabb05cc991555b90ae172aaacc2bd07520dea8ffc65b23fd555e1d193eaa3e3094c8f8555590ca21baaa9d05904c23b3aaa8d55107420e7c5b95551979e0e8c59e554f8caa174a8d1c25323455536365915522fe473c2fb921caa97094410e81e68b6b189c35685b4aa93551c0bf853f0a82137c2328032aa8f1374231853caa8b1a8c30d554386fe187ca9f875d2769550631f838b053251e2399c73f0da61ccaa9fc1ed049a4f2aa9ec3830e2a222c8bf83a10d9648742fb92e0aa5b222c2fb952caa771f3c44a52e1a5c2473a9dac2ab070a4ed2a9cc7510f3e05a215dc705057554c63109530aa170504a854831828a20c2a46c42b2919538e09e94e2814f08a40535473845e51ca177c15705dd00160268004a8d70504a3547c588621f129d2c5a727494ac638892b0a57f015495f48178c46205a9ebc6cb27ad542606495089d9b1884766547b870251eaa23c0f9288d21160468844aa3715fca4e53bf827607329aac647277d17ce2f99354a2bb0abc8ae53eb8c7e4faaa86c1532a3552260a1950ca49f0144927426b828609aaa42c0cf2909520e0679488a8eb10dca41543f827e51d29b0c229287d168e064936083b7168c0ed47678b461d9aa9bc0e72a3d54760a9951ca91f1644a474ccb8452332a9cbc157272d4e061a69380910b191444255358486080a99dc0cf26754cde06d93368c5b188431645c98d8e1722436c13910d9173e123885c80b3011c02c443f887e173a1fdc44707f54b6e21f92da8e03180c38051ab887e46aa8cac041232954ce32d80c505214f5e1d293d72375457612683a506c50aee2d0915d23d10ae615d82b8aa634b849f54521828a1482a7fc6d329fd54be0e881cf010554b68bf8362aa572da45118ca8aa5352e42e85527955218c460a53538bde17c49a955258dc61762920c2472481548e32a85d4aa430ff40159190aa3f090c152551d8a1604daa8dc3230a0a04da980c2012602080aa8cc22f0b62545e0ec81f0aa2b11049f95513880e544600780b2aa1f14a428953358cb612521f8c0f7028a4cd2004c03b100a1d8c00483f08007183c30c849a800300040018168aa1b0b4408d474d8f42002c3a6550b89de51aaa84c47526c1541e36b851aaa0b03b426642b9857200caa81c3db28d1540607184c4a49f053c92754ff8e7a4822978c71125e153f632c8730a3ab0ae415d91ec82f305e40bbc17723b13b3614c92e923aa199275ac5a90b4e1a8c34c8511051f11042104287851e183c1434e739d9a39cc13c8eb4a9f7168431e8864a9f34dfc5d054f78d721c7aa7ac25306ed0dce31b8372a9e7226c8b492f6a9e347648ac83db0d520b0c01954ef9bb216da79bcf37227a11f489b54ed82d21e643c0536f81ea4dbaa75c1ab0a81526e21983d908f6526a9bac13926e953a66f094b2a9cf1d8c3bd80b0a9cb1deca3354e3868e4e643f154e1a81a17a2085c41f2916108a084c10b0211537e23994db810e536aa6ec08926d5536e06480a4a9b314dc0b4526ba4d61e52a6bc3d92961535623d94b0a9a715f429b8572a9a3076410754cf8886020aa42c08d2909533637586f101fd1db63b680a4a9971104247841ea993484441a8524a98f1e3c3c19334a98b48443d381cca987197426154c1888e0fe2a5fc44902ba03b4a4c54bd8932102aa40c15d290120c6291936d10614ffe9ff81cca977021c05854b987b610fc1fc54b7888e14ca422c0cf090215f429b80b3108a15d2a5ac79902d152ce04480a4a93b0504a4e54b1885a101aa23c13b24ea049a9b7c13926de511aa57c323295b09041ab54ab8c0a126aa54c0c908de12049b054a7810e529606480b2a94718cc33b54a18e7a1cdaa4fc443083d527607a946aa93713e4203432186420c5c3545385809a4e12a4cc01b0042020aa4bc1e1058d006600c801f01055256216847b0961524e23a80a4a92301dc03c831705c20d5aa47c44901da1312a46c04d07b24b5a177c11f05c60bbc354548b8ca6174a9b8c14126e1025604980950c35522624080b2a90f08f49fb548588fa02ca3b2c0370ec9520e1ec85c50811520601e80e5010551fe224858f099951f69b1816900ba1e7c3b880a4a8f70e841269224a8f31b2c1d1833f2486473a934c3df07fd469693491a4a4cf18cc94451a5a34a499c2aa8557182549a693491a484fb09c413e861aa8ef03dc9c5c4ef271551d627b81268f6f03a404a9190814f029c3db8cca84d703dc168811484c7098c2f8826aa8e7012c21885c50ec21f0c1095471827603e493a8124a4e305142758521822e49c4290518380f6460aa37c22903b207ca9b3c13926cd)))) (q (q (ReplayFast.packedGroup 6 0x6148f8468b8e0a1a2aafad3532a7957ce31291ccabbb1c248b495dcab4b485cad28542abe318fc31092e0a3430ec48d055ef8d2a0a9c8bb837d06c517e63f685f88d1717cc345887d245617e644e93cc8be717e42f955edaac2226aaf5c38306fe2ca2900c64f240157a688390fb09da3dbaaf3c62f071e4b82af2c16f0219578e349851aabc3145428984d90841577e1c08acea60b05ec98255dd8d0e21eaad2c4dd09be569430d50bf8b1642faad1c0f50272568aaedc39723f9571e25385a2ab67111c20055a1808601042df51dfa3be16eaacdc6dd2ab319649f0c3b70e7107ae3a381eaa563019c0194c738a7e1a6c35381d318e60ec49f895a106652d96387817b04a64f82161c157023d06060bd92ee82ef1a6415e83a92ab20604481817683d70b0c0f5873f0ab23142586c6110d510d8636b86bd056e4ac496641eb85861abc31081eb07061c54445917f1122224c39f87032b8e05d42a0853f02da56a422684cf16ca56241ce8687161a0ec4acd836110fa156461686d116b92c36343836310c20aac3208b0c96cb05d40e98c7316ca0e74ab795492a8a56ca5b2c7030c420e0c8bf81750a8211340e995a90d0e2d9412694fb8ab22a625b2d17f243a53ec430864116ca0ec4aaf9381044632222e8c6530ba1576615c86a8abaf1abc381923189a248c2343c5f90d0e0d8a3b9c3470ee60292acdd59b264a2b9aaeac74b0ed5574e32f911aab931564ae441eb85861cfc0f58559176956ceaa4817503a600b40b6955f038206fc05c95cd026e165c03f84c683d707acad955d18db21af41a686faab8716c41f941eb873a22340f54c73807a00fc0ce41eb82e64c8c16186af0c421cfc1ce8173260a570c38a88950eb622443ec889310a2074c2bc8c7315320a648f8955f054e26345838b5d181e0cfc9a4864107aa0b640f591db1d9a050406c89892b9f10eca6255cd8a6214a409b4c7385861abc310873f073a05cc98295c30e2a22443ec889310a2074c38195cf053248148f8955f054e31ccae68b0d16ca0b5c26981e903da1b3c64195771911573e2a88ac6a75f1a4c9d755cd96ca0cfc58652cd856e4b32ae5c43b0ec5571eae382c30e7e57262a78c36ab8f156416155c582ea1502ae1c38d2b830e3c53447e7830a55623b9c7e70ee556fe56c85db15b956f61d5955eab77094c84855b98d2a1a7437d55b385861cfc35785590a9e56cc61b8bb52b6f0e9c44655b5879a0f4421d823b01b2051ca6255b3986e2ed40bd929b16ba2a641c98def067e2c1aad8d22125d156be1db95828bb3014c02a85d88f831f043c943ad875a22328fcc6590e7137be97491f91bdd56b605995ab9cca0732ad3c08901a21db2ad1d32b0249567e07b8114a7ff03dc0a093fea34f469c0e653b9904620141f94def871e4ee2161c7470e7e0b0c6f75599828e561621d87a8a4631684ac24def8e8a3482161c74524620b0a3a9c7c30ea50b0e39f8def19fa569cad182c30e7e567c59c8a5914aa566419e9549057e08741d89344aa970afcaa555a988be1502ad3c73f1bde33f459c82c32b3e2e8419f8ae1053256626f7c73f1bdd4a8601780312541569612a8251006555ee22f91fe8faf1acc31187d7229548c63a29230aaab1c2415792950da24612aa2c21d270148c6ad2873f18a6569c161959f15c2093452c8a550e12551468c9231056a55240fe954aa46309341c08623174248c494a85f50fde1f34428957aaa8b1c3c629862314b229542cf85ad0c72551464786410946113caaa8664ab4f1cfc2a68cfca46309341c0870917424a543f787cd04ca07a4abb8d1f0b4248c2986c6bd261956963a295a38e7e0a6457055a1843a5522acfc74517f94c7e1d8931eab3b02e4078559b873e4bda906c1c1037e02e4906559587625652acccae1277a0e74ac4559789ae1aa2432c64510c9565609a81beab270b0401955458cb6117caa482512a89564637185d6ab1f196c22f861aab1b3afc2368ebaab170ec4aaf558983a605d4ac453bd87024ef49da5589837e07048d89587a67e0672ac2c6cd10f9560e0ba921eab030a641e8557f8cb245361d9914caafb1fe41e6557b84ce11ae2358664aaf30e0456242c38e8e0b0aa7cc3ab260d5386073919085871cfc16152058c82481294dc53f0a821a9c30c8378a1230eac1bb500d8dae1452427d0cf21220f2480647fb89de3db23ebc84f0cc50b0e3fd87451a420b0c94d8d1915c255e41c587d6a5371d145708d210ff63464161837d0fae0e4c59c47d785321accab881ed1a3e53e419f93490fae0f321eec3dd07fd1fee16194e106e61fec69051f38daa174a056c1a501ce02b28efc1fd00651fee570829914b229548ef8173253633f48f984d30ff655e68d18b388ff71adc1c587faaacf45d4ab383f8a3470eac8d154e1872653823fdcba1067e0aa41e687fb0fb21b3c9a48d1f03d255de35d92ed2acb52e42de47d78fae1fe2a70c37d0b5a0b0c1cb8a5714a6295452c8d2115c22ce414c862502e6074c35b955d17420cfc15483cd0ffa1fec1d5955f10a21f648ce8c8f26920b6494d8cfd0c8207ac08984d30cca198c36784a908765382161c39d05865592abac159023d55ce02a841b00650b0e39f82c2a26f101489b5569a32a0a24148824329e10b0e1cb8d2105860e4c5708d1906fa2ce4ab48ba12ae2) (ReplayFast.packedGroup 6 0x5ecad455ad810e56b2b74c4730902168ab73c13f26c5467e1e483c321f1122e220919f098e122c30d54cf80aa533ab72c89b22d25b8e1d093b4aa2301943b188150ef6544420445f58d9217d2b70c643049a18c415d562d875658b2b6fc6b12bcd4c5619981b5066d0dae2b684d50bea4c541b5889b0bee1cba2e4d1e910aa1722b6ec44108455b6e34087148c8b1b3432255d98d7a1c3c30884652bb12c363878b0d0a855b6626886c90d155b5e363872ead8b137426f86052d895b569da916b2ca54b9e26992e6ada704d498f483b8b3e189c41d8818aa7b1ab4a9e5351849a0e241d087e98fd25b4c3409350ada7473c33f87e8ada30e248ae53cd874a4faa450c6210e291fc645087f1055e1b2c9e6483d8c6a586a3acc759114220f491596baa37b097469546458c8a46f2b67c7190b755b360488032ab2f1c3cacb56cb849a0e041b15641874254b69a996412a5a1c52b64c6bd008200fc17c56c782e64b32664cc6319915b1623286c2a6fb4df41e846898d1214e21b8c37110cd595e85a85b120991076329841d2cae06cc24d4883a2f646dc2218882ad8715645ab56c187060e84970560b8746582ab5fc26901a60992b5ec3a310bd21a61d08868ad770e8434251c1a3821cb2342c72d0e5617dc342520983a6557a3a0c74124115ae6365872e8ee703440e48772a65703d409c932aa62715bc8fd48618e0a191c22788610fde227c9898362aab70484105955b0a01461638282af230a46eab5bc63f0e595ad60b08538ad6703bc26356178d9657d2b06d60d2c2d48be026804b0b9521ee157887a8c971aec32586d3245d5036a0685eaad631244b55c44308454f3e36b86faa45f18cca5192a90b7219d45fbd22f0ded2fa607582a497c31ab49744bc9a3a648125d7cbc9175e4f3c5f48bf70e8a5aac2a68be0ad5f1d1496a56ad88be59fab55d1f717ed5aa631a96a78e865a72902c29924095a968c19684ad43159c364920aac3f05d49a751f9876e1b4c8fc53cf9792154c5d7441185521adc43d409b826a1b9432d80c5076243d40e1961f2d42087410c96a3265e4f3c28a809b08221a9c146886b06695a8e0ae80830886112424956a1876246fc28c9533082e0954ac9561f818a196c07680eb2c3d5a7e36593d297ef2fdc5e48559175d4e463c887bf27215a7635c871aad371bc428286a8ad33431c7b384ed21695a5e1e190dc8233051407b8118ad2b1d443cf8166a123094c0b99090ad2707a48e4569183620a2ab47c0f50ec948761c1921cab6356c494a568d88a62182b45d1c9290e174a90ed1690eae48742f8871483e708a40f956158d4a5852900c7112401570e21b95c2ab1f1c3cac756538d92594a981c70f26054c2635993088b971b1c2e556898dba1cd20bbc61302ed452e359914aa62f18ac98b550d820e5432b3ec39702f60de434a967d11014a66315931703da4a62b43c54f0ab230ca8fbc17523ed5a1622484c4acf301fcb3c46c187321b0227fc04d009213fab41c6372b415a063ae8362acff03140c1567d8c0a45dab3dc55318a559e603b84c68cc319042538660acef02349b1567582724ca2b39c17503794ca607a9328a40b188c90256578dc2595ab38cca10ac632aab37c37f05ad4c568b491e1262959b63268494acd7129c3325669952e154c55856678c462a5a9ecc4a127b10c56025804906294c5698a853890b71ec442d46c18d821c7a603c4a70956301a57bc4ab15ed59962b491faacc712e42cd566180a2013c0de565fa67e53842308496acb7196cb2d565d887a1d8a643d1cf23d2191c64345f5a456228c3f8875909aa15b439785f50a714dde327828aa5e718641454119a5e604620f9c1d926ee07cab2dc0c5051559660b78032acaf107428d5651849a5942b2ac6470ade1cba8fbc53f0a821a4c8fb56538c8e15c439755f5855e0e94afa56518c7e4f5aaa7c6e12a9d593e32485d4ac9b18142a0564b88061212b24c171017e0702b23c16f026606fab22c6170519590e3708514a2b7053409b46c38d86456ab20d35325c14c0e2d39302a79319549e4563d804258f2b1fc649294554c631f9530ac7b01a408f563b848e46621f3c41707cd58e68ba94b925bd4c0e26b9302ac6f09349eb563589a6134466152e3889e4b8c242555baab620aab19c1752b5158c60a88136ac5f09341c4961724420d8ab16c2532ac70e5cab1562b9c6e57b28f7c1850a8a47ba264c4c9254d58a631f92a6ac4f465419b5625a5264a7a2e8c6e30ba15076155824d03da0da4a0e82dcac4700bc016956686730e6419c56218c4a188c547561fa3fe186414653c58e0a168432193c4ac3b45fc426561b8d820e6438e5619818a070a634cc69113921962d088648b97190c2e5561787124cc2225c3ff0895585634885a5232a0bd2584cb0915fd45ee37284d722f5584e0669466ab270afcac9526982ea05b21eec3dd24d2150ab08c0cb03991fae1d087ea96132c9c2518b088feb1fd42b9560fa8f61f1ab06d22110d1582e32395e6ac0718c4b0151df89de44328add5a123bd1a1e8b4868722b5582628d844307c1581e8ab91e8ac0b010401f82faac07191c2279356ac0318bca9e55ffa2fe4ed2afec643057557ee1ca91fcaa531924a9450f5876243d2a94d52922e957ae062828695df57ac577838d17d957e6269868aabef)) (q (ReplayFast.packedGroup 6 0x16943a38d030aaa32d2710c5a5147228d407782470d321a9434f85a70d221104922924128264afa156c293067a46cc2488601069a3884156826d0e8e28a42aa89d69c431a6435285a5121e28e4481838d073a4a8c40c42ad869a517424891b324f61d1c379867305260cf471086ad055a49ce9748819071a29a2156c8950eb60ab45958a69071e503c1ea42ad912a1d6c3568627071a0f54156940f15a10ab644887d9112637640f68dd11b9e16dc16b82df0b1a0ab49394e218b4a340c5988ad9071a1ac497488950eb60f54710817707354d660bc8378a4f718243008675120203bc89751b389221a6430486010d22296452a971f0cea19dc8d986f7120203bc93d43358d321a9419a827326b15ca6a2792aea837506c6d457258326061c9575723835e0cdab8fc4910e8e295452c971b99124692b2cc3851b9151166ea825d1a81501e68c81ed15c1320e2d285a7190549be2a58c8919e135966b2854b24dd35966758557186d335e684854b19ed32262d585a92e35320e59885db16652fee31e86411911161e30086910e351246248834d0b0e1a643488bfb19061bd40f585a50b4e5c0a641c6f32e3e398a5fdc34f0d32182430886a50d3e16942d38691146a28e46898cb503d64aac297852924ee4afc66b8e51080a320c25d80bd09292af6155838705ad161e248834d17f616942d385871a063424595957115a1161e2488d650de60d345fd86090c2616ac2d4858700de019ca038abd01c20ec41488323037605c4b2c540780ce01bc03d886b01da5c8c2558a99163716942d38c4d188e55c45834abd97f65114a03458797f612446b28749069e0a941a8834d067a16942d385ab0b52576c2c392452932006458d8abd00665c942ed8a488b0f2fec6b284910de6501c2c39445ae4a5114adf57279ade13b46fb57259c0236fc1e183b11c69511614c85891b59161e5fd8d650e921244379940719ba161aa03ce5f280e37f266ec6010d22065c8bb4b1b8b4a169c9228abd2a5e243c472957114912af64ac88e3121a0e0414c97188b0f12446b286f3069a0d3c5fd80750b0e0c8c17e81a7035a51122c3c6990d4616942d385872e46110428b97030a3e2af466e8cd72ae22c6ab91ce591bf6501e14c95be9acb2fec2d285a71aca340ca038d089acb12445fd8e63069e56fc14c8e050b9e0a940708d4301de359472d95c78956571ab8fd45d1bae16c41fd8e44a4a3375c702825d1a85470e34c86a30d4a1a7c34881af03564aea6ccc4ab15a1124634c86910dee2fec6cc849128b61a642d285ab0b521a4437d874524a24b4c1fd95bf0532470c6e28df70b6228d4681854719e25c6e0bf9216a3871a6435283b123860ccc8c1823f054956fe2d285a72b7d4946928971b1b7e5c7c304861307620a32b8fc6990d4a03ac15283b104320ccab8dce171b32375411982ff0d321a940a391ad078238d413983371bd6076410787ad0fc60d1c16491b110114946a2797130d321a940d89250ae2746b46df570b8abe33c2a9bc199255d398632f8e0489231a6430486110d461a9434f85a70d221bdc37d95370e9214bc2c792bf0a7a1244b85970f1cc15c2e0f5970a8faf176c3eb570b9932317c2b58ca49b3316ac2d28d99040d54de34c869128c31bdc37d85290e9136662d285ab2a6a3662a27c6990d4a09e413a83329b3316942d582030d4a366434c823d06660cdc0d79433a8c236c46d783c51b5936665fd85a50b4e36649fe8e631c0a0a64adf53fd8b4a16aca9a53158c12184c1d893fd035a0a326ccc3991b31374e6df944f1b59366634c86910df61a942d287490b2636648ca93149b330bc42d285ab033a080ca9b933f2e152fee6cc8bfb1ba62cdca1997210c021a44b8f839522ed50ceb8d8dd38592374c10294332e255c560f68adeae27169468b8adf03da375aa19c2c91ba608142d28d171b322fec56f838b03da37241cb971e9ba736645fd97212e3e0b242d28d170b562b7c103838b03da0e5c6e44d99a8665c4c16497150b4a345c30886a30b562b7c10381ed1b8e3724b408da90316150c6cc8cfb0a6e374ab40c24d05560f2c1e09681253d50ceb898b3728665c841cc971eae431a6434886f6ae3f1d24b8ec1eb197d50ce2d28d172e2a1a44b8986990df632fc1fd943318a15c6e1a68b36ae275c4c149833d2e2a169468b834d166e2b7cb8cc2ab0d6a09340f6929f25860b5ab8bc5a50b520ffab89d713067a5c542d28d1714a2293c30486a30c261a942d585a9069a517459b86b505562b7c12681ed1b8a0b5c3ea917f276a0da41ce83c302c20a241468da9064602fc0ca932cae270d34b89571587022b7ab89c5a51a2e081459b837f251e2b7aa2fc10328bd5c463a4970f83d64b4ab86ce0d1bea0f2c6d9570b8c12184c10c828aae1307ac3a457078892132a990c52926415c16303860f0ced33be2248ceeae072c6465d8ab3197e55c465a570185d60d5a65bd593196d52ae2ff94aaa26b3cd42419134adff450489d847d1e79541e02a805109ae541a36ec6dd09ae5bc2b7ec06d00d214cab7dc44f26a91b6e4a385571269194632886db0bb15be6221844909215bde8ff96dd2cfd107e221805b0a1200bc20f56f5adea159c2b68ce6adeb333c2b18cc6ade71b2c1d190d2ade3014402a851aaddf26a44d38032addb135c36b8b0cadd7) (q (ReplayFast.packedGroup 6 0x46f6050833304c251141c78c52a36735cc1d387431af6372c70e8e511a6e09841994e51831a37ae90b91a49ae70e9c3a1826d01561a942d286911bd60bec6f68d731ca235b46e58d7505a6570459c4d6d8b6235b2728cd19071a2cc26b6cdd109da35b26f6c5a5198232d458c838d286238726f5c5a50b564d2a6d3cd371a7a13b46924d7b874e1d1c955826d8de6057c05583a700ca1a6430486010b4e16ac2d486910cea19dc38e92d9048e03bc1129499003209b401994cf149222666f685c51ca102ae73186f3015504660bc91f08157398c1d3811901561d1c03a806d281a5c6a199c33315c104663048613048e090470081191c4e0f241dd8dbf2d2238d208cc2411bd6012c1238e01048a37541138e431cbe10d401d85a5113235ec2768cb5156607b414b825d023235040c88da6913309046f5804b048e38041228dd5044e10d417591b1032a06646c98dbf1a8204fc06b825d02ef11d444c40aba81a01948d981572e020d5c713803f0b56169410180ab01060ccc52c40ab807e019c9ac811d237a02ac0bb51b38b5616941018dd51cbe390c1d38d7b09da32d44ed89d7156607b458c835501060a8c8d9540d9cc638863a183a69a271a6434891e4874f16ac2d2934b074d2c6e9ac8bae874f180434883a71636344cb8791770e91344e58d86010d2245dc1d386f31a252c6e1d38b1b0e921bccb878d139c86397c27489db13ae33046448ca50aa2307a58dc3a70b4a169c1cc97030de62c6c72184e91cbd2c6e1d383990e8a1bcc2d285a72e06344cadf82991c422c6ca0692d31bfa13a46fb52d3848e55b2710c5cf03325c52689c3a70b4a344c3a48e211baa5964b864e219a2634345288a4f25a6151c6448cfa9a275c741d348f59cc639142d88dd6874f0e9c2d380650b56091c11286110b4a16a47318e451bae37b42d88d130b8a394447a8e2123fe1082b91d41b1b7d0e9e2d28e631c8a375c70285b11a2e0a6456c433386fa0e3c1d386130d4a0ccc1bc4d739c4638742768d72ae2b5c9c6fe570d9a2e5c5459b53598c261a949ac561d87560e6a248d3172c3a4ed2032c06509221a443a186010e3559663008338a8b72b641c08bf4a81b1694a068a351472340c644854919e151166e78d2d08de372aa06d4070b6211b46e754079a6e11cc71e51b38c12180433c91b31c014f1e6d6825b1b6146ce2d285ab00f203a410194449c2337849854d57832238421d3c383071e2a120bbcd411baa389c1308ae107062a12032c3a702ee0194a2e834d1aae0e9c0bb834d00ca0e6c8d98ae09aaf0e6c6ab838f1c4d0e9e34c86a5074e240c9e352b19a5636b412e8da8a37b16ac2d4806f25610cce47288e302f10ab66cd8d9d0796365a0bbc333280e0ab4a2d80650d4a1a44a0682f902ee00f464491bd16722c942a88b06a37b01941568333280e516ca0688089c234c8c1cd4177855a1a94348806528b60ccca03940d05f250cc1cd81771c2246f46d683c107525c320bbc8e302ed5036a19803f03323224a068ae1158e154454c540d9c2246f4700540bab92307a8dec3cb237a36a2a03c33300ca501c6df8e27078e385aa03c2ad28b61a94348940707365b2417c818f023a0664b945407a8b64f1e9918179262b29544c5855913ad0cce15683332546062c99152a38d4a1a441cd819505f10cce98a833304e60ab403286130d4a1a4417a93c71aae46ce52d8e269aaf16945708d5716710cce35293150d320ccc0d78334a35b2b841c08bfc9c2337c46e3825d1a65376e11982371b89355e5fe94072cb1291e6a68d55078e355a156c2ad0922182430093fd0cf10ab666b8a470559335e34c86910df50ab624880651b7e1a6434886f70ce646b2032c4910d32184435185a70d2246cc15686f70e8e4a8ca06972b00ca14f466b4a4780821124a2d86990d4a03b40ae8083047a5c8c19940658d221a6437d806508921a6435285a5232a0ccc19b9473035e502a032c5a50b56081c0f486990d221bec22484910dee19cc35686270e8e1a94b9782f706fa20644498dd90b6e00ec21b84910cba1a6435285a50b4e16ac1019195044e0cdca398ddb148e17ac6848847039607240324ddb9bba0f2c6fc85c51bb537766ee85c51c215cbe0e382f128655cae24886990d220ab437b940d0ce64c54b95572d84320922b95c4910d321a4415686f7281a19cc95186fb07f63974a0d83cb282737142d88df6a81b4a8c24886990d220ab437b87470df618243008679066a054ca09947327fa0feca06571f8b163922a06c6090c02124433c945b0cba1844352940d047e0a8ca278083266a5b244868a2911c626bc0f6898b0942373aa06ce5d285a0cd417f86990d4a0ccc0d7940ca8e7169c2d485090845504e34c82ad0d22124437b874728b601d4b8d540d847650bca0d81471b86012ca098dcf1b9a03642e2940ca82716c40ec8e3d1c760364a394dc39b8616c46f1540f8aaa155c60f52a389221a6434882ad0dee1d1ca2d91b30b4a49be68185a5146a49ba93dc39b24e705e41bd4d65a2ce4eac54242ad8c02124430482ad0cee1bcc1a6945d236649ec3568627067a49cc44988911bb21f646b2890d071a238c4eb81ed1ba216dc27682dea4e71ab49394d658c02124430482ad0cee1d1c8d98d650c12184c92e4d659912359293dc6010922182415686772366) (ReplayFast.packedGroup 6 0xfbc5b94a379ae20f2c6b745b580ca00242d38b9b0b4a2e5c2da85db173e1d0c5d08747108f2e3c032892f1262211a2dac065001224bc2d28b970b6a2e8453b8a3714d237540f68add87322b9a534c5a50b564ff456e8206946f02ac70b8065001224c435286911c4e46cc1e28d7b05e916d603280090b4a2e5c31386ad146e0df440c88931bb216d42d981e9148a223e03285a5172e02ac35286911012223c5734a4580ca06646a0847516b928de0328009125e24c4713838326b22d22423c54b19122e1a0bcd28f15cd04662d385ab047e0892004c179001202ac3528393108e0cfc4878118908f002405583ab1c1916be58d8dae801305e400485af01561a942d2839b146e5b244234a37947229644ad88e5114b1ab4ad84847a7fa2912004c5af02f202ac3048613001238d442388a5051606c4b8948a580ca02ac2d3918925465c4a423c8a50c26182492e86a5015604666ef811880132294534860902f218443008b330012291c1c98b2b0a962d9459247b9a5f2519a08cc6a5023100260bc85af114a29a403286a50156377c59b8add1b3a1ee400486130c1249741a18e0d167206546d747b981561a643488d19285d002635280ab1bbe2cdc6ce806515ba2ccc34c85a50d221ee40048df104761bec1fd94131bee10dcb888a370cba1d1c99981cb1a051ee605586990d221bec1fd81950b4a3fd4b918dad1b5236d451b84370f7207dc14c829726651ee63dc87b1108e1d7c14e85ec966f2ccc6418b370e8e503c5954ddfad922432004c3cb01ae08e4004839b1b3b02ac03286a50d222b7417c4d1987f61bea004c69901561a4437d83fb0c26182492e80ab1c1e10dc0cc818f191234cc6ce95c90112524c23a80090edd2ce6055813b028236146b880fb036a06e401f953695bb184c304925d0d461a942d385ab0b522b72534c5af114a2ce452a86130c1249740bc80650d461a942d385ab0b5229a456ed18905e20a2c14480bf037206dc9964a6982f216bc4528b3914aa184c304925d148b02ac352869105f206640c7811d28b122962d780ab0b4a16ac16488a51a32081c6f68ae0914b291434c80ab0d222b7437d82a902f20df419f8e0d14d2206444887d9114a0fec7074a698b4a29a2599c0ab2e412cc601f85ab0b52025c07e803295bb0b241ac85af073605e2523c7472e1d291619f80ab1c2d16be0bc83990b5e291c2d28ad90b4e2b7405585ab040e371c5988a452e192cc605586990e86454a523c5a5015616ac10385af148e38346f68b331bbe0a4c5984ddf8c1218046e1c7430ced2cce2d280ab0b56081c6e3970d0156383414c85a516634ef4534c3ab17e9291e2d780ab148e1d0c70c4a478b4a02ac59885a716662cdc522c5db1c2d16be0bc85a70b5e0cfc59945af8c021a4438d85a5067e0e5c5234179948a394470d85af02f246f434886010e3a02ac30486130d4a169452382f52c2a4ff4b489432948f2bd45348b31252a1d0c3f78b3710a24f420bcce510156382c6e18179067e291a2d7c0ab1c16370c2d78ddf25724d626efc0ab02f2382c6e18a47921a4d620bcc6a50c260de47058dc32d9205e22d7d1bd0b5e361c05585a5036a06bc0dc8d9f286636c4523808d04e6032c6ef80b10ef61ecc9228b3116722bd49a686ad1b9256c466552458d4a16942d586912a6a0bd22d7d1bd0156382c03286a50b4a169c34883071bbe462417a8dc91c4e29a45988b3915ea16bcad851bd81560cfc7054dc380a2014c6e14e518156169472891bd004201a48cb890f023e50d28dece51236746cc4868a6907024d6457a51b387160dfc471935915093946352861300ca169c34880ab05ea462430493fd28660a2c0d882889637500c6d54a458c26169c5248a451ca2347c8d9838316360e345d78a6902f24b328d9c5a70156019435285a50b561a447058e1b067e2ccc17a91891bbe0c1c6c381af2a6a50ca728c5a715ba1a44300871d01561a9458d8e0b067e2ccc3a182f51a3a4ff414c8df29637169c5228a4907022c6a6f6c33f1ba307b46e34dc39b0e0c1c6ef4d7ba7fa38026bcc07f01020d5a44cc8991c9135b61d38db6913339642e28de6874f36ac2e28dbe84db226473140abae2e09b4055833385d20812055c26d074e019430485a50c0202ac51c833310b2091c33b87430e8e49bc68c433386661bcc2d280ab196a37b442dc4e909de35e22f5c437087a38fa055c333015601947108dc304da35ec42c8dd110b6171421883a70cba17aa42cc1572e0117ae2d380651c42370c9468cbb0de617ac6b688591b961eb40ec82109af7169c05580651c42370c6e8885b0b8a18041d38609048e19dc65d81eb00d61d0c6bd4e218b4e16ac9fd4ded9aea13ac71f4dd1874e0ccc3a383331c4201546bdd1a5191228a4a078a549ae7108471d485b9c7616c46e643338c020e9c304867727fa19d4077824700ca1a6496c85a52556057c47a924484db1a64348826d0dea02ac1d387431ae6509c6bd8ded1ae6509c6bd83a70e8602ac32e80650b4e16ac1648353044a4a3442d8cc1071e0cca42dce1d1b92377c21b85b128de216c2f64d7b84da46cc6bd84e91c4535ee8d98d73074e1d0c6bd826d0156394433983331ba2503412f82611b89374630986a50b4a06341bc945b0b6213a46e84e51a37a3944a06c5a51a5a0ccc2d8838f1a31))))) (q (q (q (ReplayFast.packedGroup 6 0x38ec3c984210efa11dc24793391ab117ae02585eb1c42378a56ecaf51bee2e6c56e80f70f7a1e0c08a82c905a608146e54b9b82b602a4074803d0f7a1ec40a281391c7e3624224918f249e378c1228dcb032e387412d936095eb02a401e80f70f7a1e0c1238af5022a051409c8e3f1b1211249274af58b561694a9a8dcb05a62b723f1c0a91b4203dc3de87831b6a050408a82c9040a372c1698e1d0fc637dc12385cf0ce6344c2c38d568fc700dc6da814101ae1d8c3d28e41039a160c72287d38de638fa054c0370fc6378c0258d9d173637dc11580a91b6a050471e8ddf285a1d8c3bd87d3079237b470e8d3703224cfc6d094671ab102a65cd8df70f7a36743c18de1015234dc0c48da119ba485c1f88af5234902a60508ded280e02a26f6c5a50b5609749a58dca97371ef43d887e31bc6386469b8b9b1b6a4ff46f68dca97372e6c6ac8e191a6e021c3de87e31bc63674025942d1c7a378401b814127fa372ca6d82290ec61e943bd80b30942073270ccb9b1ab21f8c6f18d9d009650b401b85a50b5654d46e582291c3206446d0808d032e36d40a094e69c3316ac2d295351b962e6c12387e30f7a1e0c08786090c261a943488e1d05f60b4ca7080911b4203dc08a81391b120bf41484e0b85a604525cdc7e31bc6367470c942d1c1636d40a08dcb045203841238279054a38bc5cd94a10746002270cc2471c1b16942d582029c171ef43d887e31bc6372c99f8d371bdb37b470e826126c137b669b87bd1b3a37840c58da1280e52ca6cece3d16cb033c06a8d59267e34da3f1d42d1c7a1f8c06d80cf1bee09d46ac47e38fc638841918d89027217ac17f803724221e4ca2447e38b4a16ac3f18df72a6a372c59cc2351c851f8e710831d1c5e16941188dcb23520ba41dd8e1c8f7b1e3c3de87e31c411ef63de8d890f1e21b45738e40963736242d385a90852390c2188e3b08462916278886c8d3f10a434c86a50d3e169c3488e3f085e504452247bd8ef22d947178ded1bee2c6c214824702a22ce41ab8de300961ef401b85a50b5654d46e581d90452084472185c51c76110c2208e3f1c7a05146ce875e9ae70324a5d4b1b9ae6091c0a88051010606bc0dc803d1b6a356469b8b1b297535ce2d385a900f6038407780e71ab238f469b94a708ee11f46b94ded96ca38bc3048613052606e41454b65873a18243098b650511377e32f8e4296cb391412381511672378c025803716ca390c1ab86f3045e38fc0a2875f1b3a38f46eec67325a537461d28bae9b3b1a942d285ab0d22036406a8db51a6e54d48c54b399672378a6bdc0d903992ce659c822f1c852ce617f87bd28ba53446e54ae789e2169c2d484f509f238fcb558e3a8fc70c8c17f94491b1117ae02580491bc60c8c6c441798fc617ac0a3813d1b6a362402880fb035a05e22f5cae7167217ac11693fd1735346600680a29737012c6e5942f03b24a0259cc5eb045a012c2d285ab060e0c046c48e2f167206e40da8db51ab23684a9a81471636519ca1792f88bd708b47228b651b120c1c5b28d8900c601842148e43285a17ac21880ef0ce6163c71d84cb08ee123c6ac80b527221dea58dc0cb28811f8e58d8db5067a4ff43f183071b1235d46e581d90d22050ca14822d00961a645738b650eaa1eb41088e430b8a38ec5cd8c8388861bea5cdc5a70b52108ca3984f11c7e39042c194c896cb390c59bc4290bd610c4599d4731c752c6e9fe8b390fc735d40a1822d1b960764168820f0f5a1f8c1a34af59c7e164c7224ae7845a2bd46e581d915ce37dc58d8b331b6a1eb459c820e96671f8c58d8db5166635640648d37166e2b7259cc307060236240d78e2e966f2c6c6da8af51b96017411682cd07720d1c7178307035e3622599cb1b1b6a1f8c57a8dcb00ba08b413c8e2f06020ee41a38e1d05a206546ba4b1b8782032ca208e2e95eb4ff46fb8ae781ae034c1e28db51a6e2b760cb8e1c94d30f2c6fb4a47810e169c2d49483294a38f423b8483051e38ea522d2bf1c75223e0798da101ee03e46ba8d89007e21ce02892ae908f08b4183820e8fff1ad43588ad68b6b1ffc8f445b38196035c6a94179807e5c92032cd8301f635ba004c00902f216cc032839f15ea0cfc2da45b380120e7430986a5238d02ae026842b01b611b4a0f406580120e7403286090c26169c05591890b6502ae05586a50d220be4b648009073a0194304861310e6014c08c8847051921ce05586a50d220be4b648009073a18243098291009e211e08e94568b6b2a142d28bf5015616ac1038dd115e916ce9fe828882f301944238ba100120e7430486130b6a046414885a7173624bc49885a5172e02ac34c869114ee4ff41c786fb0b6605e443983c11bba3974a9991aa82f301942d28b9701561a9434882f502f121ce9fe86130d4a1a4443982f924f521ce9fe86a516620fec43992a3283516ce4238065174216945cb86ad0b6a29dc97488931bb20e3c9fe8627111e389c52285b2908f211c2da93fd00ca29dc00485a5172e02ac70b8dd5077207b456e8e26908f01942d38b9b0b4a2e5c05586990d22176c5cf87430ded16d603285a7173616945cb800901562ccc2da85db173e211c3a18ba0908f019405580090b6a2ccc52388468b6b385c1df8e008013019400485b50d2216945cb80ab0d321be41fd8e4516ba) (ReplayFast.packedGroup 6 0x1340258de498c32a3c61e8aff187255c461d4b9bab56519a5b2c0d928a52ce613c8db2966336cc6d482751b5603cc6b586a30d4a35fc086830b03224e646d887811c152b9e35186a5035a06a40864a47874a002240ec4770ad22072447cd39090634fa439c1392d1d1a7e29b84f926c517361918e20800f5c5c00345278c4e1ab48f544719cc6398472d4469a2e621b21aecc61103905fe2e6817f09e613d46c5417f9c9613e46c740a980a2040c3f14007800e35d40bf8da10152061c6da40a99c8205fc6d088731ab2001c6ba80cb031e063470e8d370152021c52382bba6ca028a0bfc17f0a4e1a7c5cd88731ab2390429b888f0d4618440b08543011a001c6ba86090b4e38f424b9483090221143bc8c0318da190c3cd81c1033211c4234816b073a38741ae82ba911f34dc4398161111e35640468e410a6e291c9f2816890e739044398e3d16ca2ce46c48ae7009e001c6ba8b311b42149c2bc9447173636d259cc8731c7a013c0038d7502fe149c2bc803f01f647647208085011e34dca0380d5014a1dd441394951c76110ca39487382fe149c34fc58f1c8905fe29385791c7e2e6c6da81491906344c6d0817f1b121a7c07c8b39024e1e5c41b852482ff001c6ba8873007e014407d91d9011e35645cd8db50196344c6d085270af238fc0a481cd0f421ddc99c84771906390475a848302fd21ce6898b9b1b6a001c6ba803f1a6e03446ab8d8901f621cc0038d75173636d469b80d11aae362407d803f009e515a6abcd131b42320c5cd8db51c7e149c2bc8b39288d344e71f8b9b1b6a05242938579000e35d40f7818f031a356470e8d37019602a4043942099072e6c2cb85269737074c2934b3989e213dc0bf4b3781a2511a599c6990d46014402a851695eb03e40934add809e4bfa534c4490a651f4e33993948bd703ec8ec45279c82149c6d085370c221a8c29e80071aea169430085ab0d221ec419c9177040e06546e58db50afe17aa3d8c6110d4614f48d245eb99c62c740f68abe8a4f001c6ba86110d4614f43008691031e45dc8d242f78afe4efa0f7c04f166105fe71d81798b4e16a4b6e40a984c2097c0bc4007800e02a42938e0e82f337dc9fe8dca800f05fc0548e0f0286001c6c480f503de04546ce817883df02a470785a50b560b2417b4179809202a47078143006e1e1ca169210800f05fc71e80a91c1e050c01b80510bd61f4c3c38179000e3564023875f1bc21ec46e582d104d604546d080f303de1f8e2d585a9007a5b323d8c17f1c7a05e401b85eb0152383c0a180071ab2011c3af8de10fa61e1c02885ab0b5201043f182c9022a03cc07b80331b4202440f7cd37280e536a003c7d30f0e01440548e0f028616942d580071b960104a2f8da101ee04541648206800f1f4c3c38a691bee05fc71e81790bd601440548e0f028600dc168826b022a3684003801128be1d7c01e87b11a6e09740f74a698152383c9fe8dcb04d606cc6d041798152383c06d80cf1bee35640bc8a688fa705fc6ce87d294d309d46f147d382fe38f42f580a91c1e050c01b86990d2248440268e3b190600dc0bf8e3d0bd602a470781432422013471d80070b4e16a4211947309e238fc720858124e117ae2148439085a2ccc71f417f8152383c0a1810f0d4a1a440bf8da101ee17ac16482f9022a4ff43c08df70eee1f4cb098d588fa702a408786a50d2217ac17c93fd1bee383c1e583bf28a236d22f5c0a91c1e1f4c6da8a690fa636d40548e0f15ba17ac6ac4add878209e471745eb8fa636d40bf8da101ee02a470781430bd604543c087771153032ca3347d382fe368407b80a91c1e050c2f581150f021e6430486110b4e16a43e981791bc6046419a8af5289e356409a914d011a05a472096f718c51f4e3f18dcb02fe368407b80a91c1e050c2f581150f0e1dc46fb87d31a6e09743de47d39bee02a470781970fa51f8e2d285ab040d1f4e1e28e1c8f7b022406980a28bd702a470785a50b560bde16882071b9505fe0548e0f0bd636d40bf82cf031638720bfc0a9021e1a942d585a90d221ef469b82f71b960be43e98e1d04c222a4453817f14c2297c2a68a5c85ef16942d5820701521a94087869105ee1f4e2f58adc8f7b17ac0c48db48bd702a470783c1079638bc6fb827302f2378a293c23b1c8502a672287e31bee02a46da80d7028217ac01b8e4304721ef46c48b37242220d43798e3f09d6162429347bd8f7a1e0c9ba84eb0fa52c6e11c9384840b021c05140a9840a02a430886a30c021a440c591770a7a469457ac5951c892b760c58db48fc72bd405442058fc6081472147e3963636d43de8da101ee02a43c186090c2204540a281391c7e3624224948f28e6031424d42058f7a37846d087e31a6e2b746fb8247163636d40ad80a90c260b241028357028a04e471f8d89291e0c8c18f953295bb034c6f6943a840b2c6c6da82c9040a372c56e80a902b636843f18d370bd61ef46f08037048e0d5c59c80c91ab209d4a214b39846a50ec0f692d30cba4cca56ec0a9163636d40768da10fc634dc3de8de100c250ec6f68df7048e2b7258dcda10fc634dc05487bd1bc250f46f68df715eb091c0778add854a19cc72247e39b4203dc2f587bd0f062b746da8141022a0b241028dcb15ea2ce43f14af58152169c2d4842900c2390c59b84311636)) (q (ReplayFast.packedGroup 6 0x20c2054c00707d237f46b7971501ea148464b854b1921015e02b80d301520fd4a088179081637e46c18dfd09ee07bc003440b88160fd40548ddd255517a6aac8748881702a466b43f58152015c06980c901aa005c6dc8d5d1bf609d46f38e551b1a1a6430486a30c261a940d88e31067606a41858e570a2a1ce41bd84f5167e0e8400440a98c220fd48ff83f500ae03540698dfb0192357413a8de7009e005c6dc8d8d0152031c34c86090d461a942d38691081601d422188990bd206c4a2a8e3106762c3418586f31cae146c3988c63170117a602b80d501a637ec0648d5d04ea379c6c680070b4a169c7098335060e2e445ab83ef16d9102e13a8de7009e05746c680070b4a169c2d48421081649040418e13066a090c1838dcf1cb222642d88b90881739246c686990d461a9434895590352395c28d8009161a13e440e899487eb02a402b80d3019211241fa840b1aa6344c0ae85e88817015c06480a907ea1d446898d63089201540bc85a70b5210846b08d490fc60cd46aa81191aa20c1c20584f100ba5154a6e8d4a8817001c2d28041081624823f1c4f102ba017406380070c1216941239241233201046a3916f1a9e4ca42d882c9247e280c1ab8563229a00223a8c15d089217a634c86a30a3614ca205c5b11a9d0fd602b80d30192005c6a68dad1a26005c13a8d6d1b7e36dc6bf800707d21a6435185a50b4e36f428d84f919aa4ff4a0d40a980ae034c06480d5002e001c2d380a908160fd42c881791afe35346d68db71b7a09d427c84751ada309a1fac0d5002e0fd2205c3f50d321a8c2c88d4d1a26146a1facdb90b26396a054c6990d46145402b80d30192001c05483f5000e169c6af8dfd04ea05fc6f48475184d0fd60bf81ef88ea13a460840a980ae035400b817903a636e2047d41102f1015e02b8d39018e1a6430486110d46169c2d4808f0a2a110c21080c51a46125c06680a91a6102de04680b68153350c339947e811f18442d385a902f247fc21340579a4e1a64351840300ae349407a8d3f0a36023c27c800707b2100c00b8d2b0d32182435186a50d220a3c4478d23036206a439c8b0d103a0022047c4f91a4a03d400383d9002e34ac1f4828f08f634ec2c88da726cd015e69380a9000e0f6469380571a76033c69181ef1a5203e469f847b051d01961838b5280af005c695803f000e0f64693805d00c2015c69180cd1a6235040c38d2901f2049c3c787930f2e200c4088837081617146978053023208fc9578335297e0cf469e8d330a4a16c4ae1855307e9015e00b8d2b000e0f642018d270d321a8c352869103de34a407c828f08ee34fc28d8b0d000e523c29b8d3d09d2324200bc061000e03440658065011e50ac69182751a8234bc6898d3907b2171400b8d2700ae34a407c85e908161264a0b45e99a2634e4054c4f91a7d015e0038d131a720f640f78d251a7e13e4a5e886c802f03440478065285635040658d2304ea34bc6898d390b8a015c027945f002d015e00385a50b4e010451685b11a59005e00b803f0bd6023c06880cb017e348a00bc0d1011e34a403280cb1a4609d4697942b1a82344c69c85c5009e001c34c86090c261a942d285a727fa34b42d88017145a09e48ec8d3506f62ebc0988739148e2e4200bc08f01a201940658d2304ea34bc69681d9000e50ac6a08d2501ee344c69c85c507b2015c030803b010a005c3a888150f3e51d420581690ad634fa047c08f267e2d92047c08f00ca1a643488cd71bba1bd2047c0cb011e02a46ad800700ca358c2d585a52a6a353c2d8803d018e169c22485e91a9210546a885c5145e490419a8d55060e2e422f4c4490fc6001c065808f0152356c1ec80651ac616ac2d295351a9e16c401e8061018e1a642d3805102a6020c11f8d510b8a31fc2f489c1098e1d044098d61001215c420545e980c2017c42085e88fc7023c05486090c22126a20ac0530232490419a428f80ba018420a40a9800e0194065808f1ac616ac2d295351a9e16c40bc8441051e358402a80070b4a45bc3f180a928e6352c6af853709d232723f1c1c7037a05bc3f14d13891e0a3e2d385a9051d023e04780c72321105620a81268feb0f6420345b3a4d6049220ac7931022101a032c0d70b66344c06c8dfb00ca013c01e808f23b203cc02e80071b6613bc6b784151b3636d423b848f1bfe37e42bf853709f21fd40934db581ae03646fd80071b6613a46fe844909de35bc68985b3009e105403285a70b5210846ff8df90d4618442a18d9b02421a642bf853709f2146c661858f1c0936ce06b85b31a260194090804f007a023c8ec86110d461a9430086911b6637d40db8d9b021a150c6ff8537033204748bb8df3161e0e346514db3a8ca36cc0cc8d6e9b67048435186a5021e5792032c04f007a023c8ec86990d461a9434880651b0602a46cd8b0d1bfe36cc9b887810f3214dc0b5813103722d9c1cf8df49b67013c01e808f23b2019427780069b13089c11c82351b11368616485a50b560b441038dce9b3b03dca354d8f885a48426c5c431242136262d285ab040637123afd4e90ebd35d663685cd28291d9607b87649ab308e411882371baa509c70b4d57801a083a69bc6090c26169c2d58241044a463c18e80ef24b534ce69694271a6517ae02885ea9a27035c0688d309907052409d8d8e98db) (q (ReplayFast.packedGroup 6 0x25d644591550ea2246436593d30ea218ec31f86470c8627244c889c50e521d1c25c86750cf6181413a849692cf23cc49d8967256925b649383a726fe486451d496791e60e5449d495d87320bca4acc049247924be1d3937f121b486451648f18b3e49323a8d1f90ea1238e170871c8ea34c5447889d70ea22854471890d0e8a151c514490d8a2e28d448681ed0a2e28d40208043250e262a3a8d31511e2243401f803d0ea2145c51a88e303da275c038803f0082010c03a81d3145249a44fa85330a3e3d6c277905a91f3094cb3e48f1a52224bc4eb88f912b223c452a49598e86293c28b8a350d7a01bc01f8041008601cc1cc91791316256447182a507de0e0414c909c91f323e43608a5491f34a4449789d711e31abc47195b1256e2562447c395256921962b29136908310148dc48319292145c4a948139242145c49547e7a6fe271215dc08701920aeca5d47e38082010c314c6bb0b790e9eabf83a7010618a44eb87e70c520e9c04188130fc626dc2b689b28fc700743f148138fce031431483b1074e020c09a90f5038605d40e98803936e158c4dd47e78c520e9c04187e726f60e9c041801d100646dc9bf842090071f9c31483a7010626442b889b28fcf18a41d380832afe275a314c3a701060074abf862910261f9c9bf8421236e200c4d78a290ac22852401c80313f615a44cc47e78a521f9a40ec4210a35204e3148135076203140e181d30c520ec41d380832afe204c40e883122a221042a9854d13f521064ba856312d920c64c5855314512076302845f2d4e20744c5854d1429207640e896d0ab2283a40ec5630a9a25d2409c0c50cb613348ff8619054a0a32401c5630ade26723f3c6e5026a1454af086a7263d18a61d380830c52259c00e957f131615b42b8896d12ba1f8eb56937f08451f5e98b83852c4918a61d38083003a18a43eb87e308be4dfcb7b47e38fc6145c2ac89ee8fc7145cabf87e30ab229523f1c5170ae215644d547d7aafe1f5c3f18a1513ba15c44cc47e38fc615b42b589ae8fc71f9c4fa47d7a6fe0074b7b86050d765682314c3b1074e020c00e957f26fe108c3f186291006196c0628003051a0a4c40985670ada27ec5008a052566190c3eb8a08902715344ee48038c5255fc1d3808326fe1f8c40189dd0fcf15bc4ca4629aafe0e9c041937f0fc61c1400e84232d5a200c4ca89e313ce113c1f7862911821f9c432884d22ca4a4447c47e7849609343f3893e900755fc1d3808326fe1f8c01e80430ae2268c4d083ef1006269c26385db225211cc76a48038ae226841f78567133a22dc020804325221d1c47881ed20b91f8e00e8423007e00f44fa854d142a5ab44d785651452074c3a8c17503391ce637286bd056a565a2d7c3ef22c9145e35f9682882b1fcc9da43a7aafe013c02a83a7082a26c40c183b10815105602a957f074e014c02780510762070c8df89f70aca074c515440b80a6013c30c860d05210e9e0278051074e102c1d881c327e210544cb856d02ea266a20ac5690ae2074c4f0440b80aa014c02886e50a361a9c1d8833a874f0154029804f0cb6000c1d8829085f7020403f83f30b5a4fa408f408f81c6023a0f7c3cb1f5902a60be82c523e1023e220848f098d015e00b80070d461a942d285ab0d22015c0478d7f032606240cb8d69021a361c27783f51a9203346c18d932a6a36048c585b1286d023e02b8017000e184435186130d4a1804348808f032606340cc8d9722ee150c6d88379015207bc6dc80cf08da35341fa811d05f62ecc1ad8b3885f736c41c68afd0a9e2be20f7c01700ae023c0c980a9031a365c0f78d4d011a0bec00b805d02f213c49b58dbc85f7015c0478193002e06346cb80a903de3534046805d1b6e1a7c6de41ef8b561694a9a800707d2064cb9186a5031a184c0cc83791b62180434891770b4e09d41fa8d131ada04745d78b2d070e3442054c057011e063400b81930d4a184c0cc83790d4618442a186010d2245dc00386990b4a169c6d680cd01b635346dc83f51a2604746db80a909d236ec0f7942723520cdc2d783a72d862e620f7c6010d2245dc6d493c7274e163c6e040a99b6202a46d493c714be2ac41c38a7a81531a6435285a50b4e509c8d483370b5e35b45b6408f80ae00f400b8007011e06240c88d6b09de02a46d680cd1a9a013ca2a40a9802e36c46b5800707d21a942d285ab0d2254d46d482fb03dd023e0478057002e001c1f486a30d4a16942d5810d07ea02a46a680cf019a36e46d684492a6a5c8c0638057007a105400b8d6b000e169427789c326de49042d740a98e72015a047c057011e02a420585170e73337435186110a8614860e991a48a2f005c02e80071b7635ac6a684ed01ea033c08b8db90f0250440bc878d287e36da205c5ab0b4a54d400383e90d22005c3528189032236ec6b58da91b620bec27681ef85a65c8c58940a98b56015c2d29535002e017435186a507ea04340c482791661023e00b808f1b5a36ec6b580cd01b603d46a68db91a2636dc27b81ee811f015c30886a30d4a062466e8543021a0fd4054840b1abe13dc047440b89e2033c0668dfb1bfa05e427b8df881530184205808f019a5044054408f9aa6356c047943888171a8c03086990806145c05480cd1a8e03d40f78d5e87eb00f42d585a915b907be030800709da) (ReplayFast.packedGroup 6 0x394c0e6406f88e642ba021c397007f18d435c87430e3900f632493f2803b0e243f4401b89c600f4948841d0ea2006c35986af1026007401f8831111e0adc43996c900830cf4273403f807a00743a8929110260e8c35e807100ea58dcaa6863f0c8e190c43788730fc618744d08a31145a1d0c36a9229251214cc37a401d86fa0e0495a88308037138c01e92910ea21fec15382b71156252c00d838112220074aab88b6803b107428b803d056e25242cf87512522244436582a7113a226c2fc956124d2250a00dc4e30ff622cc27187fb054e00f415b88ab00364a44037804300e622bc15288bd053223ec01f8813003a42742d890a0807f22ac01e8751007e0104273833d12b922f601e88af25221d4445b9637124d22ce153803d056e22ac948841d0ea218fc3238643116e5b64459891b124e245c9148922916f0adc457894e91671d4436586470c7e0a9c01e82b711561074b6c868b09a622bc45989ea907b1d0c41e48b3915e269c8b78a08915f1a7435e87430c6a238c8a948ab803600f4948841d0ea224ac4a98e29070258dcb6c863f0c8e190c4f78a4b135648a451f47fb89c6006c01e86bd083a1d44b02837d003a1b2c1d192b70732254c12685f32c6e0abc8c286432db2134c51f89ef2606283a273c3a30532490caab401d807a4a441cc892a803700f494892e9071e222c44a875b003a139c3fd801b0302244200dc03d2d920cf48bf92910d7a1d44038801b07420d9ca3d83cf02c2191c0e396ed122e04dc453c0c503791fee01e9291083a1d4415382b712220e84b1744e7ab62139c00e45f9883a1d4438282a7056e21f4268893e89cf00f420e81810ab224ca00ec4e7071e18bc01e92910d7a1d4400d801d123a1b2c1d195b12a62579c8f589431412191c5028711056e26642d386d50d5248a427044e78a9e1072271c41d09c622f2272c6cb070657d2271c751007a4a4445586cb083a1c14037803f008601d43898517111e2344457859f0d660abc46e88d92aae227444d887d2ac2134446288c122de22cc45b84c707de128c2728f76874f490c396403d807a139c20e855911650b2e31f8662807b139c45382cb09ce237401e8a4b074e4dfc49543a78daa19543a886cb0746474444e87e12de6082c2e9403d8d720b2c36a84e711ba00f420e807100de010c039807526fe0d5c8f286fb0e8a14cc8da84cb11b222ac45988c9067e0fbc25590de8597139c46b84e7114e139c3fd82cb06fe22ba165c7fb09ce23743a884e7007a1074038806f00e601d416583a72432227c6ec88d90bb6452c45942cb8ea21b1c273841d007a1acc2cf807100e60d5c16585db11b10b2e20e87510e0a00fc020804311da3d747bc8f6d09c60cfc165887d12220e842fc48ed883a010c476833f115523b627790e28ff7139c46e803d083a01c401f804300e623b41ab88d91156176c19f87fb21c523b63a8803d083a01c4037807300ea0e9c90c889f1bb2576c52585db2296260a46ed6a911b9139e01e841d0ea201c4037807300ea23b40f6890709ce0e9c51196a9121228fc90c889f1bb24c244c14909944601cc038806f00ea0e9c20e875122ce15644459155243225f2273c03d11da0e2c48381ed083a1acc2cf807100e60d5c2738915083a010402183ef0ab241743a1892a89cf10743a88705007e010402184e6920f23b41c5803d03da23ec20e86b30b3e1d44382807100de00fc020804300e601d448383a706ae249c273c6cb067e1f747aa84e7209d241e0f6838b083a1acc3a88907124e0e8c9a4885f22aa1f52483c41d0716241c9988a4b0ea24dfc51d92192dca576c4a7490783da0e2c20e86b30ea201c4037807300ea224444587d922aa4d244b648fb883a01bc01f8041008601cc32e88f385320a9482384ef1ea523b601e806f00e623cc484890d054a241c14c88ed120e1074037804300ea0fbc85a874511f6133425590ae921b23ccb54890891ff18d4b4e48f3883a1564476403d8082010c01e862911fd00f601e88d1083a145c45ec8b30ab2237201ec041008618a43a8803d10e245a4b7188bd14661ae44a488f314321d1490a48f3917a28cc3a8803d10e245a4b71894911e623e450048f38a9225ea01ec7e312f622f43f18a330c3a18c4b53803c8c3b187431a897b007b1d44037803d008601cc1528a310c7e0a6433284ab14321d1485a846f1d7122f60208043117a243435d88f30b7d243645e9167111645543a8807100de01cc03a8a312a8224bc49048f38e26010402186290c7122f68b3888b22aa1d44038806f008601cc03a92c1123224841d38a2312191f9e31f91da883b24ec20e929100e601c40378075074e1d4447989cf117a459c445915524321f9a49dc8bd083a1f9c20e929111e601cc038806f00ea0e9c3a892192dca576c49d4919871e1d441d1862f22ce1ac444891eb0fc228b4b79820b0e5121ce0218a332582292a401c04910e5107620e8041008618a44df441d8ea2200c20e891912ce273c4b0881906fa189c01f803d0aa226dc0d1817b2a7a24ea4b3c7510e8a5a7431a88bd13921b04aa088f2883b1d4448c841d1232200c44e889b0fb245a445e896717c2273a4b3d29512ce07b415486b507164d1a401c751111645544ba8919083b5af44dd88030ad2159c4c889b308be135c8b68185083a24ec4e283a523d1)))) (q (q (ReplayFast.packedGroup 6 0xe8c8e8889b0eae4e0c5328d3f15024c14560854f155534fe699921c9a73233c3dc8ad914e21b2c1d191d1113a227c31f8a910c462a443dc8ad907461d1471b88d51a722a044f18ac1165a092cab14d398f722b641d187451c6e1b0455582af0f722b643658a6512fa562456048cf95562b242a98a908f73478c3dc8ac90e4a233a3dcd1e30e761ee456b4d3789aa1402469c6bd069a1bda467c1eb15551ee62aa8aaa83971b242b3872b11461d6c44d9169113e13c469782ab264a0dfc4918ac126a60d8c56b85f70bf61ae4b548ad503960f441e7833f068a29c436c829d0e1e058446788d30f722a849bf934f2af65ab43538441257d072e0b08851119e234c0e481cb2b522a8425386650f73214440d84a70cc20a6c243848508621ee269ac2ab06fe0d8a504c463141134ce3578aaa9a5f151c5554d2da9e64f32248c07706ad0dd6155849082fb0b140be8374973f2e7c5ae84ab171d2b7e56f8d99153111ae31f824d05320e841c0947b12f64d5c437846a9a531adc15596d89a4f01fc97a4d258c624732691d6f7076218644d3821d2a6523c615588f09a23159c2b68ce89737088c5cd4cef8742473c8b5932499bb02240b34cd5819250ea664c03501a6484265bc13f085e13dc2924c918746455cb5e48178b42101440b4923870e248a32bc73b0cad322607c816898ff014c0ee89d68b67169435d86a8801b08ac9c8877b0162002c00685b298e70564a5b4c45860604aa5fbc48101692f8606495ab1ae52e6e3299525083203141d8829104aa09444fa803302624c7a5ccc6d50d761bda5b6c441091e54025b2c6b9244e4f9c2ec86f51027112440944fb8a3a13ea59cc6432dad25ee126863f0532583c133496d825645cca534095812a46424a4c6b503da25ec4b68949078657fc3ea4b318c6619e2596c7072d192c4e3738a3e84c700d401c829904c52c3607484c695bb59e42cb4abd848a0d5a52ac5f12755293e1d1965290ab221442a91d694971cfc8f14a47a5e64cd251fc0ff2ae90c2691984d12bae0c242804a3b85ba4b0c1344a35871a0e0c5744a33860e568a518d36105a61ed43c381148037006c69b4a2d803651522f5c01b0bd528a600d8cee9433006ca2f4a158036470a507c01b1911282600d95d8940b006ca974a038036533a500c01b196d0dc600d83708c97006c325409b8036026a4fdc01b2d4527d600d959293df006c8f749eb803656921b0c01b06c1279e00d957293c7006c8ce40ad803602b24eec01b2419275e00d9548939f006c92749c98036475215cc01b0571271600d92408a8b006c2a249c3803643ca4dfc01b265d136e00d84da9377006c95d49b780364aba04ec01b013926ce00d912e935f006c93b49ab80363112435c01b10d512fe00d84be90cf006c43349a7803647b24d1c01b23b1221e00d88869343006c8c74033803600ca041c01b010501be4d0847500dd2686758846d1d5d2676764825d20a9266632288552ca526568e088a09323006c224922c931704f409249838dae5a6a335c04d0cd5160621c858092fb1c1c97342f781a20bda4bdc3812d0120ee381883a86d71b241b549758af233224a5c62b129523461fd88d08faf128c3eb46278c4e54f24b6c3852e311fc61d287f092cf18342e94943870a250a08ac1390229258607b944a8feb10ac3fa461d888618721f3c4d907cd257635e92f092a71af49d842f58d7a0bd24a7c68f0d221a4c34682ee929b1b1c9e2494b86fe54fa4a4c2ab2cdd250e35a941c927f18cca94493b82ea31ca499c625279524be1d1954c925700eca46432f87020cba3e2c22f0f89239ea4185852b55045607a81148cd703646c7409381d253843db82a5012619aa3a8c13901ea13e447394248b0316043a84927a0360f0486849238eae45a415593ab0be20d8a490c6c92c81247600d861324e51c8e35c872292371ae48bb49199232152c4a6491993721554509491780ce007c8c84915945615544ed49118c6e0ce2486cfc908fa3f2a17cc6bd05f1242612f87bc920f13e4a23475380961d4c108475f806a1d7a47dc0cb1b3923b60658b9a91cf1df4408951291c708c4a6848dd8482055c17183568ec300d406a876091b300d4064875491af111c37583f907be0bba468c159088e14cc37594cd05de13641fc48c9869e4d12462c6d90df52306062865b07564b3a3e9c4490fa5029e13080a6917b0344a5948b7886610ec89148b38c82206c25192e28faf113c32084848ecb32d41558491070a093465a81ed0c561d943eb87db0f9a0994a9f8293197e18d43278dc28faf0aac65a86b505920b5c9a4833d16e61ae436c937f0dee1d0cb814765996a18ac660835913b235941c2824d055607b435a862b112622444458dd90f9a1f648bf916504ca5afc55e82dd06d210dc11b81430ec9124635a8385049a1f5c94c83bf092122be36c9320915722ac81083bf202522ae1e59696911f00e49934873827e049a418c4ab09462eea3fdc01b0ff5204e00d8bf68ff7490437b47e9832a063c0dd47e38caa47cca439576864b18cc1924751828a13d4292927910d91c7e00d805124fd1876284805b005e108a2fcc3032891145e02d841f091e040c0e044e7a76a07b48bf88e689c7428c75c82612099107635a92fc86430c8435482e1240501d635c87450e3d01ce1c0963680e3) (ReplayFast.packedGroup 6 0x5c8c95881ca9a63001c6988df31c022ae46e24f71a03e197c80e48b7885a22da7afcf5f21ae3ef418390809ebf3d7c7d583011f393d7e181830b20e13d0e2d492a09b97372c7294f1d80923c726e5d0312336372c7a14423892611742114f4d81b207343d287a70ec619ac45b4f2780923c9a73fce7f1ebd395672a8fa09c77035c71d4e539ca63d3270cce191c753c5e24187c49c8705047214e1981b6386276ac239046208dc11590509da33b5432f8ed09dff00ec3b1876f08ea524c00792d69bab197474d90290cbe4094a3f84c301c611dc77f8087016637543bc4eedaa123c5a741ce831f3e54247764f6d9eda42cc21590ba9edb10dc21890ac9ea308ac7a8420795ae081c2d586a88457089c9fb822a9ea308cc11d904a9ca73d1c32f8f509b9712746e5865f1ca53d867b0865f1ed93d767fc865f20213d6e06884750ebd0fde01c85b1086e0fda6a5c0f508ea352a7aac4311b6928ce1688a329ea723643bb94a69e8740c44018f8e95c717145714f27809a012c7cd4f1d8096011c7754b2d965a30e276ec46d18713b5e029823f01053b1e7638f6d046a3d52763c23304763d72761d4a726723a4275fc4ab094e257a75eced105763c9a75ac235045e4102754c0d501923cd271ec0d91c793a8e0a1814102723e32102cee3040a3cd2051d44d0146021c79440198032464274cc05301052f86ae38be09cff07644234e699d86362c75e4db381f236ca257d00921460f1c84c44ada19613d47d24347860e0d1a179c243048e0bca254c4af095a12a46024e619cc2034406c8eb09cc33a6406a90029c6b38d477e80c91d31397672e8e6101aa033c7344e619d3a03247804e5d81a203640658e709caf424c1e090a49cab4dbc84983032149234e36c88d29ca7400c8038f8b0876200a728cd8d0ef5391684b83c12151390e0a3813b1e8539062c5857f218138fe02780dd010538f60658f349c774cec99b8f129c6f162485f4de5888a379271ac0d1019639b2718c3032b4538be2c590c49c43426480483c1215537960748de49c3b2b0454784a7150d386e1498e1a8bb319542ec4e1ba55a0f241e290129c3303347804e1781f2508a707c22523124632705cff127fe3dfa6fdc0f1010537de0a88323026d37d60238ef09bdb03340698e68825303d4094411b8282469c08d4de9886e36d26f2c019258d362e0268d8a9bc739fc74d84371005377e08181369bab37849c74dcb9ea2200c7c94dc382a614ca6dac049006e1d54522c78d148a14ca6d9c30329c5180e386860b0c061c2c33c87489b4f15e4387870b234936765f3839f170d0cb6196951c8eff11f4a42877f0fe90b9e35e82e70d51366e309828a8457366c6ce8239045641d26cecd9b20ce08bc84b4d9b845a08ec11b90689b3341dc11590989b2f0c7cb184d93808e11f421695109b1f054c5014d8d8476572a6c1ca0325bd096612c80329b030344026875e9adf4254875865f21dd1d462418750801b0c2c0064d65885a11ec3a84d619d7e3c7487590e521be35847b44d639f8e3eac7a28fc51d123e240a1847528ed358621581f5890607d26afcd5f08e611b476b4d5fa25611d47714d5dadfe120423d8f2e9aab4b54ad94d539cee11f476e4d518e761cc635c86d30e3617fc398499d89de200a271c4e31d5226723aec24d07024a543ae89329a3311142664b658712093431796db06c5192e39e864a94531b545b249bfac1226fa00ec24d00391ed636485670e5507de0278a2883eb03243a8405f822a1e1c3b887b503ee07d402f8d189a9f077c1004d4d847600dc0a193849a9704e49c54d4981d21114262443388664ee42584815902a1dd26a3c0f5282d35060ae853292430aac1bf86b1124121569aa865f10a934fe0f6929f25264c2269cc45f2d5a4d3c1f196f695b3196c56c422583c60892699d02508ea3a72697c6cb0d8e1b245bb4ac189562b02631c05100a60cc2596c5db1875278e32989e295b303149304a6592ea559c1fc8a6495af07841034ad58556139e1c284e695a712ec25b8082959318142ff804f00aa126a560c4a3153d214e20e885322c92ae613085b103952aae418931b17d520c64188bab094e2e8a12ec25d1d8d1d9658c8ab30eca2f3a550c6d70de92a768158ea329523c1a548cf351ae63b8a540c1b3033529c630385ff248d0c46365831094cb07842df49e38daa5a2a1aecc6306b925d60178031058d23562b1856f153d233e2b18a9c86bb0d744ba8cea915f18c459647ff8f7216c47b847b99ee60b4486d41cb8f722a041d581ca8f73233c3dc8aab0e8a2a448fb854d15811ee656b8aab0d5e1ee456c87ff09ca29c23ffc3b103951e2635883872c2d072e0e58ad71556156454841cb8ffe0df41cb8399150229940e582ab0f722b641d0878915561adcb6c8745115e2ae20e5cac9039634bc56041cb8f722b643ff839715020e841cc8a651592072c9348ab88fff2a4455580750aa62b223c4ca711a722b546998a651a7e2b5c3ff87b915b213945408d3314ca1e2446a8ac08f130e34154833f0f722b641d186cb0a9e278c44e87d90fc20b649a496f3263a076411481f183e21e249ba49e38f722b6439591e92caa15b45698aa124522ae246ac8d513c534fe69c96a915a934ce98387b915b22a04b548ad71a66139269cca711a722b5c3dc8ad90d96)) (q (ReplayFast.packedGroup 6 0x1aa40f181e10491000ea6186e70dda2b64224865d099a019c00184170a0612341db8cfe80071124a618ad9036a46d4373875109e2146c97583b7076219743a49237036a37d40018449099a031c6c88e4308ee596c8c48ff51da207bc7508dd5204639e42778eff1bc507be14c83cb039607bc2bf8f47957e200e554854d151d07be72181ef10060fbc8704ad9a986112432e8ad88ea33fec3a84ded889201e426647518cba530c7a387490dce1bb40da875100aa105c281848d19ff1d24385836f02de05c45168f61140207943544751a36a1b9c296851b0322197423b87511bea390c2248ded25d639f491b8f6d1bd23adc2bf94c50bc2179467f4f4788922b660e18135236a133403c8ad89e23390c8cd90071f163d1c7aa9000919f39a414c8f110ad2233a788cac70a8e2aca734c29915a2235455f41ef83de0f2c7b541ef9cd221b40f74e69806e1e3c3c98de105360a641e5930b1cd137a684a8fa321923d94858823b1bd139167888e448ea3401c7a38f8b01ea4014800875109f237b414793a107b23ffa644c08d19113bf627790de9ca33f4c77e8f471ff2400c8008047006e050c23e8e509af7162c6bd4f6187321d22728ce191dfa400c8038e5126713d4e8a0938721953d3e6b790251da60efc7a94ee59e0a3b4c7f7912728ee44c274fc65d03ea01bc57b8aab180e3d4caa1857d151d1ffe32e8af7180e2e7c3ff90449a973d847ce4be19f063b9479d814117c1200e6a5880307960a6478f82bb1d81200e4018f649a973a7c6a58f4e83df07bc7d14a33a1d6422c7be905f14663f2a662ccc5267a5c2c681503da3a2474c16550358b52169c30886092d61395672a8f62a0533104617856d1845409688a95d3214d3fb623984751fd9403eac6847308ea437a769d00f1da611b476f500f88e611d48934fd78bfe181c1444fd5a07a401432f90349a6741dc6994fd39fa63f5c32f8fd49ebb3d748074f039e063d4474f4fdf838206f41d88d6c9f9f070419681bc9ea742e484a8fdf1eca42c40a194769ea33d2c0438d7326ca524ca6f91269d2f14dc2be8c2f17ba2afcb10846b19d53a4674b8e909e97033c0648ede9e673e8c7e5865f1f9d3c167b28f830cbe3df25cfcb9f07420e8c59d4b9f973e0e7c5da4ee78cba2aac6038af712923d44a3c8ade958319745558c0715ee176caa18ac115253b2e7708f332a1244a275dce9d204a54247804e9b88da11cc74d8ebb07823b2a750cea11e0a40a42d148039d063db44014e799dce39e47a584311ea54276076947ea12f4ea43325093971e0cfc595461f8c3e18940e55029a05211d475050818dbe35b271ac4491c69222699f8889232135766ae91352dfd40be0c884aea04f033c06d8f189f231124b594f7f81a6035486241f5a18607d421890b69c6b038c2634ded9bda38d23a8c7510862400254ed039153a40fa6a5d027205e352c7c84751a00a400477e8f470ea23e2a705cf7f1c1541ee0e585db159541de239846d1d3541d61c08bb2a0e31b7c9454f8da6ea3e347d5499d933a35fa836c15f0a6541a62248d90a0cf032c0688e769e83460c8154e6d81aa036c0678e6c9ca713bc85744e19e9a53147298f4087bf0f7c2704e659cca521282ed05d2199418634886a50d4626ea6f6c0d71bd9417683585c5217938ee32f911e9c3338ec70c4f73845a41ea70dc979144e15444ff41e59ee60b1c0f2828a8ff701ac3fd44af9c3612ba82dc0e70ff51cce3998f669f0f03dca8547339f0e197c7c046598cb21cca82bc6bd05d61bda828c6b9209f0e6451f4fdd8d723c4e07389170ff523ee7898f631fba42bc27788faa0973d9c27790b4a08f0c2cad15043acae4332820d21302d140de14c935ea0631aa437b82e123c93b563698ed529f93ac6758806f0b463c4a070c0e10ff540b60738094a05711242664f118cbe395a756cead0b463c4280fce450b16561280ec2e50d5102460489190a02738646e550118b16573a7fdc73b23493fd68c4822505f109661df8ffa84af095c0be82589fe30ae48c94d6d81f6456a5bbc5a71b7a36bc6db8d7f1b5635b427c830716ed3e7e50791a49beb01246fa4e539e9a3e7ca624dcb9ca6372c27790291ffe197c8124eaf807600d47574fa182a6377a76ac6590dce4f82768ced11daa410c11a909683eb43047b18f131d6242dc0fa8fa09d4708fc1124c7584864dcc8d49344980f301c63a8c07094630e2721ce431d45109622184249d2f197c74b4fc9a0523a8481e8f05295240da631c331290e318a5fdc63f17f5318e631972d010512564d384948f731ee482b4b63971a129c5b14fc7840e525c2d94fa79f4e433c185906c9f3f10dc21891209ec305040a38f609ee30efc7b84f9d8282051c7b44e57a7be395c1e583c321ad3dfe876906105a23dfa7cdc1351e853e5681a8f01090640b27c9c6210c4a599a7c7c04d0096011c7854f89a69a090c96e86a89e9315fc76f4e7d806e00ec01a8e7c9cc339847c44f41a26610ac8944df5809a37d26f1cde31cf13a8e7518f41027a3d227a8cac114d52bde32e8b09094e2bda722ce4507860f2c86d4ed19daa3d42757ced11d5d3e369ba94891f29398606b8e609f13398406d80d31d3939ee01b8039006a39ea7bcc57f1e613dde2c5857f227d3bb61e590ea9d6f42cc7768eb69ee7078c19382c69be7) (q (ReplayFast.packedGroup 6 0x1b5c35c87fb1fba1c2c8288399072e22dc278819d103a4b544658d5508d22c246af8a9d180e20c44a48a8e8ff703ac3fd8be886cb45a41b288cf97562f742a68bc4903b05cc0c58509036a233a3ffc5d3103902ee3ff80bb094e303a46ad2692349233eb44837d03863574465813518fa2a7c5dd965116bd232e46590390afe4502465c57d0b1640fa45bc65d000611249ca48ab84de09ec30d47ff895602ea234cf81152211a47e647d39c8e351a3afc58503991c8e3d087a30f1a37849b481268e2f378445e470d81f2505a35fc7a30f061e843d686bf0e1a3d647b48e7f1e891c362778f8c8d7f437c84383071f89188e06c88e68c0718fc4ca43fb87f6235a2f4c1b1142904060a081008b8f18d451445bf819e2fda2d1c13b188911ae311846a8953011c46c4129827204a21ffc2292a2d0f9e3a392668643163c3e942e58d4a2472124c04f143108ae22e83e683eb1afcb6740ab807602aa0f1c3b113b904ce068875e82030344ad640f18e1e27aa05dcc7d09463102037ce3b222d000e0378003031e05b437986eb0de202ec23884a9234902ee037800305d655d408091b10dd6197407880bb091e146a078c06f00060bac8d88195031e06f2037c0f1000601bc06f81a902da06c40af852b0de626848d28fd72d3903c6078806f0006057c2958133267e49a40ce81b7234a5a742ff86072b3a2684144413380de19742d140f18de6000a037c00300de057c295926903a226848d281e3000501be078806f00061bcc238819124d246940e086f30e165a741cc85ff037a04d409982e5130503c60ce806f01e205d48d2800302be14ac4d081e38de21bcc142871a80df19742248d91033a000c0ba865d234a1bc437586f308921c2c2c3871b0bfe181426684c300f2126c281832124f9000e0f183ff00de4cfc0fa806f032e000c32e81bd0a1617a20fac06f0332566c037933f03e9085e1418248840f3d0c1fc41f5840e01bc0cb80030dae14ac38b87190e1605b40fa81bd026a1414284813307320e5c7a18fc727920fe42df822b1c32085c7ea88cf1ca1085e6a58f57042e301c57b858b10623d344a488ca842f085c70588fb053241ea10bc57f1dda3902103c65d20d201be001816d234a1b5c103806f0b0e085a103c71700de081c36b84a9073246c435185a70b52146c22180c5084112a6385904e842f1c2c828420780de06540378003042e01441034217800606f2103c0fb136e142c0b6865d23621af41cc8207042d0b961b681e4842f46c428286bd05e20b943548d45274d081e3a4870d037a014407d91b10a0a26dc80e41f5892614240de406f80de078e001816d234901be1ff800303c607d403780c5092614240e2406f8ffe07d40f191b5000605b40d884930a06141ca5c91a50362124c02a86030dda06bc4dd8443080611dc1ce815d0e7648dc10b8207095239b42e3806f1d5a3adc7418b2d027a15f46f445c78cba197c14c8adf0b8e2a4c2558aca89533ac4765829903963af42ed85b1152611d47524217939247fa0fac7ff0cba42720f1d59b0ffe078c06f81ad0362013c32e88ab0c06057437680030e923d8438c87230a561b9c5028975246e25d40b6865d03ea318c4df8f4f1d2e15f47488e691fda2e7c7ed41f592ea07d47b18e531ca907d64ba804f02da02fc63189bf0a363d3c26d82171ebe0a6453b88d514dd078e3ff865d1156180c376800303ea014409a850b0a0a04cc4db86a92ab21d247b087190e4614aca4b82c7140a078c12441f583ea000c0e241f58cba07d41db8748864f246470d41f5ab361c6400187ff02ba197445581af0c061bb40b6852b0dce1c8c7b081d112ea48dc0fa80550a06280c83086a9040e092419389be83eb19747b0822b073a3a7c0fa88cf15ee22dc7998f051ade0d142548db4937f140c5018f43040e108410d824883eb358c0fa8d61027a233c7724975a5d652e428d48ab889203b426547ff800606722ddc68d2bc5000e0ba800287ff1b5c8a940038dae000c8a991a4850b17fc303828a850342ac7d28303213107be0da81e19156388205dc0e32e0d000eacd865d0e921c2c373852d0a561bb400181b30352063c7218097036e013c0b7819102e628b42d18e6103c211dc05d808303de4bac6e58e571d36407a0f7c1b30a36105c0f741e19cc219743768f610e921c6438586e70a5a14ac02781e10d4e136428184db05023c447b88f5c85033984721959d04a2020c113821703ce3c9c0fd83ff1cfa13847228e4083c3013c28d86a903c2279c16389bf06620a04142861a83c3398401882bf03c20fe42dd8dcb1cae391474d87fe8b47038c06297068007062c001436f89261d448924003831e05d436b86ed00060dbc2498503082e14b42d147518c22182424b45a38c061bb42498055088606440f78dfa891b3a747808f950b450dbe0c8800301e214b4295848d0c0606d47218e190cba0dbc28192eb20260edc32e8f610ea208ae1158ed08ea33abc6fa84e11eee390432f8f791e92233c7a8436f836a0dbcb788751145a020c35481ef12ea0ed419382b50e92092491b8ad692eb25d41db8f608ea35bc428d808307b607ba246c48d0a16070a246c6ed0a5a14ac001819101e2070c02885050106556432e8f61091a182cb22448d82e63e6c0f740038cba37b400141ef80d605bc0b88a2d0066) (ReplayFast.packedGroup 6 0x2e9c2a98bc090bb00fc418963309862aac500851f2066235c473835302ea21740d04a0194f62f2c5d28bb717925a824f5ca01071627aa500ca7b0aa629e2459c373123600fc2ff860510620e044598aa50aa62a2a459c3810396167c1bf83a10e0a1b242b3872b113a48cc4f788b309a21acc8fa887d02420abc4f1855314d522ce2b383a10d921cac44f885107022abc5448175276e56a42a185db15361a6c4598aac93df297c2a98a5c93d72bac2a98ae893c70ad41a6930d0db2589a4eec6af11412726310863f26a126fe05d8d0c93772ac41c08bcc936f190c4cac62f26a125368d281750342067c99f8fde923b45a43ab8b6483e70d540f948fba8ce4f9464448e7879238da430c243260120c6430883091b308e490848d78b12162c1e390e8913322641dd83b91ff1226642783c51ff920264048898916f1b6419b483988b220e4b2a4899a07e16248a248618af615fc80b4831a032162488248098af615fc81d47ff819656ac99c47fd8742334a38cc6670e311fee3fd85550aae306a3fdcc4f0aa632f21fbc00707ee24ac6e644a198a2128464647b9800e11d42368d3a8e3319b430d46bfa276451c2e2908c8d17112433c46838c9a126a318c239046e43ba30fc007086e10ac72745df8dca46822dacd0107de30f22bbc9bd14360fbc4bc4503809e0154249448d844200ca151c4532dc10a8615082a30105000eacd800288d3471462c44678d622c4220bc7050d8e4b4490c400380065aa446a436f8aa630da1b2c553176909ee04d8c5883e70d4c0414119aa0e27ba04cc13506dd000e0018119072e49a404c411983e63d84934811883e72354934800303e632ac60d8549194107ce0018399082e1ae436b81f306ca2f8c5618b2107425b8c15584e7245633b445191e904f50d9635c839909a6151c5f58c3d164e2b341d0845305561adc318824d09ce2534680827b93c634120f9c00306fa0d945f18c3315862c8463781f304f50d96001837d06ca151c5f58c3d18f22c9c566827b874209ea20bccbf18a2154c68641198006046465f8cab2ce22f2c5578b1507425b8c91588a323d247ec62491b518b50466001837d0232105c5f58ce7159a2c9c1d084d305561adcb71868b24561b1c4518d05236a31e41b291fa882f000c2a38be315862c841d096e32456228c8f48c49236a31bc0f991fa823334342a38cfa8133046420b80991955105e2a7855519cd0dbe1d893ac86cb0d942b1856f18f10d966868561191907ce67d81f319cd04666858119197909ee3238631049a4ed4430922b0d064b22136cbe70a9e2f3a0f9c56918dd04662a38cf88133152c65040038132000c32e8365073204648a4873b20e25c8208cc099116e046406287508233026413686f30a56000c32e836522920e641cb88b7000e4ff430486130b4e16a4210811901ce4cfc0cc8ed705220e7413d8e591bce384c6e788991aee36842d881f284f716942d38af71582202208cc0990b52169c295842106ca002413686f30c7e000c1cc8397116e001c1f493fd0b4a0a4c1be827b032a063c8d89575066a03cc08c836f180e3b9cb91436fa51a001c01d8da31c92379c69d8dcf113202241ec81d90ea509ee04c852b06ca09b4379800307320e5c9fe837d04f61a6435196f1145909ee32e91490d32182435185a50b52485c0ce80eb1dae1ffc0d6827a84db000c04c88b727fa09b21b2c0990c2245448d2427d860e2d52136ce5b000e0fa434c85a50d2214ac070875111ea301a103c26d145d026604c80c5000623542348099236a45bc32d84770e761bcc38c870b0dae414435c8399072e22dc149837d09e2124c1b7849700aa1424281841729720a9c30c84612cbe3e2450092371d46187c148839d040e071c13e83651da60f443fb91552d6e1d9461b854718810d9674b857d06ca4a9213ec3d10ffa1fe442891690cca17dc31e95ef175d081e0de8161040e34cc7e48ebb1e0615f459642079cba390c78e861f1cfa081c13e8ed317c2162c596427d8b0a07341b287a10f4a1fe443887bb079a15dc6c682ca840f39747218f1d1cfa28cc765857f1d6a0734a6286bf0bbe2e2a04cc8d50006081c23487190e1609f4934852b04ea553c1f0809904f21b5c35c8399072e46fc23384d91e850f5623d87c4840f197400188d508d21cec37991490e161b5c828852b07320e5c1be820701d6062ca8f8ed724d2472413dd54f17f6187c0e3829321ea09ec1ce83d5017620c457b8c070b6a51e4aa18a7287ab4df4332427b8f722fec30f866510de21dc8aa875b07a20f54aa8827b21260e84aab8b4284f7151c2a98a8d16a230dcb1b8ba8840f000c46a86b90dae14ac1cc83970e16081c284850324fa09cc13d83b11e861ffa103c00311aa1c2c36b905108d21c643fd817124d2081c0e1851b11561364233420780062354234873b27922fec45b839707321c2c36b90510e321bcc3fd819102c249a435c852b0526141409a81b51f121aa4751820723923e3c24687b9817620c457b83a115821ee2246c61f054e39ec72e837d0cca21c42468ed31a663e742bf836509c255441e08efd1d8d123624688d706ca31041d18b5291af3d247bc881da9b64d946b947fb8e1607040ce827b205911a600188d50dae1ae429588b701c211a48ff86052d39038602780e088d3197400188d50a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e40bf8a2d06f3001c2d28969136a0fbc4f2410d99ae165c955810d06f2068417591b1282205e430f8d751906015c3a2857907360dec1138d5a86f7184c352837b0b2e04341bc81a105d646c4a0881790c3e35d4a13857910b20c749468dba86f34aac2cb87470e8a04342bc92d30c26066430485a70b560de41a6811d27f60fd414543798c261a941bc80072362296c7118d9f1b0e389421a84e91c2d2406175963c821b335c0ce85a70b5604341a693fb06a60d542cb86990c12184c34889010e8e173c6f4490181d2240400c410d833a165c34c86090c261a4495587470b9e04340bc8d132822126e2e6828a821b4aac3a386990d22067c2e787450d461a9424d810d0b9a366c304861303720a226cdd2ab0d461a943a28747033e126c08685cd0d321a442e786091b35126e30885970c120fd424d80e9098e35e46d4839a95e7373c0034a5b94b64d045794dbb80ae320c6ad4d7f9bce376c1188dc69907320c6bf4d5b800e00eca6292111b7620d46df4047809a011c6ad4de9a67e0a2a6dfc4e924d936a630993ee9a5736a46d88d2b157236fa6f3cddb1be135fe6dd813f1afd291e32d8a469b5701b403384cc9a6723d492881ca84fb001c1f485a51b5e35fcb918d3304fa36aa6c2cd851b5e04f46bf4d858276051c6c24d6388fa358a6f1c6332329366635e869d056a4e8a565cacb1b31375638882530cde186a204c42d08124b9425a4dcf885610d47254dcda39248dc100803107f1372e1178d8a801b03340064db5aada0204b594da3806e00ec7bd4da18756094c91d46e18dc23e9c7d7830720f1364686290bd1e3242d43bf8fe09b1b08ec7b946e19f4e0c0c1808f968843144c28a86e108411a3634686930a2935de24093389adf2aac1d084a08b9f173c37d4b098a5a14ac04149bf87461b2c929969e894312844df4af795ee2c22585d10509ee3ed257bc57915ee2c2a248c0790921210622095048d0707b4315826886e3117c9ea864d111a1a0c35183710c35192636688408b8f1d0c32485c69ac710b49244d618c6619d26aac4f309f23eca341c04f00aa1a0a264c4d5099131966aa856f0ada31926aacc6f0ae2331a246c6e30ba2522c20c848c9a9f0ec4aa24d4b8d920e846a596528d1315bc3444d4b9402226a20bc5a1082d31161d08d2883fb183430c83b103fa55a41d8954b188907f61d881fd18891a2622c868886cb09441b24d459c524962692d25719b6347a209c65308264fca691c1c31bbe070210dc21b23e534060a893a2935f26bc37a4b9b87462d023acc6e30bb22e6a344c7590d122e7a67fc49d2c95259e87f90fd09ea3ec20fec1fd2a950886110896697732edc2a78bb8991b1abc3568bc698c71b349c0955b2759316632991f2954b0c9455286fc98932afcaa08b7c988b1194231840b0065301e1ce888c97f7441c7dc84f5221128062688a0097ef2e6c6914be190321c5431781ca88cf1abc2334a018d6e28025e4c6d1055e21f25cfc3a124c61cb25c5c6af2d812d7e49390f8963f0d748844b0191a61bdc1a9903095bf436456f8fbe95fb24bc19f938895bf0c1c8414ad98c1205e424d46158c0a183433a460b8c16185424b4ad78d3a1bda566c6930d361bda037c06f21552b2e116823720d52b0683380c91e0d2a96122820080ef01fc03b84ca953b02240468e7695231814306867894ef28cc4e98a330aa6261a31ac6350e4129ce32694a3281129be36c88f0946715542ab8964945f181c3078678913303dca76959e84b3226480a8259201528a68cf90a3077a42aa50dc6730e9128660648a1599124f9499c498b8606262a2d8c4f3085e149212ed12d228616c4832425b84b6414c12e909e8d2f521c6a795328d1f1a3c34b86fa93d7117c26144a1817612824a6c6b10d5e2c62478c6bd27750afe15f833684b7096c75982612091096e12f825b1d4d239ea07967b19812176074809083f307e417a45f58c5e2a221b2c21f05150b1616286910c0245dc8d28a0f058b25341b2885d0bea246c303870b02e60de40cf869d0d4e0b1417795b88beb00fc2fa8ceb195e153462045f59e8e233c1c085f502c2239c0d080a112f5239e6738c3d0a9a32aa2fac3a106ce48ac45185f508d640a4b5b45f5999e17d467344c98c7e132429c485d929a05d4b26891a86cb42441b248318d724c621b2c94d06ca20c442e8be7179e15345da485d906221742a385491749217601f89ea906320c41b785470a92307a1b7c36f194920c6418803f10ba239c478854d13df2a942358c9491e3151c60848e78742158c36485490e56226c8b488e7252a151cae88b4c91cf151c544485d91ce21742a98aa708d6328242ec3a118262a34619851f0702594487b83b116a120c61b9885d106215241d0803f11e120c61d085630d9213542a4872b113a226c8b4883111ae151c57c485d942a217401f88e690bb0e8436485670e56226c8b4885d007e286450d89ef08d62c8250dc3a105565b8c35a96d9154d28661bf838113dd28566098afd151a30c4610851f06fe252480b4a0185560dfcaee49eb97c62f445d48a7d0c7e5a8425591d31a4923c65458c29184a550c57d48e7998e30842358ab491af1c24478483190622c0242ecb1f10635b8c0e5436590ba20c41b28bce90632174418838111672a642a98ab290bb22cc41889eb10ba) (ReplayFast.packedGroup 6 0x364a055c42905f5027e0408d82803b18bc00e4057845a0d1a023c68d1541006e60b85271831002607784491389001e023801b000e01b400486990d465bc46a0401b800e01540288b3302fe0de2003c0070c02246c02b40078012001c0ae800300361644534401b800e000c00486990d22006c37b8593032e06545079393230617a4172809f0492469204fc003206a00240ca86a50d321a4437b85932726383417c839b1aa20d746ff8e15077e38ca00dc00700121a6430086910de60cccb4e8197141e0dec0758247135e4692003c009000e4aac2ca8197145a0654507801b09861d0c8d2401b8d32184430985ab252e268c4e18ae715b1001e00386990d221bec123800901d6092402b40078012065430086090cf2006c2d285a700ae0e643dc8007182e306457c8a892ae2306a02bcf9f008f074c004400790b6001a00dc1970011005e1bf890a8013043400d8017001202b49fe86a505ea55d401380fd29c2068200dc017021a1a6434886f302be091c023942700ae1124077801b1026280c00383e90b4a169c47a820680af04343798057015604343798047284e002434880170d32027c08686f30c02182433a8017048e01ec15240ab9b82182430086751cc6396c2c58e4c813f416c04f4057821a1bcc00383e9008e509c01d85a70b5616a42bc85292d5635d4055834d27f635b49468dc100ae0ab427040ab821a14bc02386f3002e002434c86912aea58f407e905b0341011e00480170d4a16942d580472a6a463204fc0070b4a38ac7318d431572375a023c017021a057c945934d00121bcc8fe86010d221c7400383e90b4a38ac6be8dd711ea2bc41698b2e802f043400b80090de650ca00bc0090b0e3702004c235021a002400b800302f2460c9c98248802f169c2d4810d00065aac055800906421bcc11a819927fa15e40c7809f04ea4a340238d85066a005c13e4047a36235b40dc9380802f005c023849a813f1844309809f0bd606f2156c13b1b2902ae05586012d3a05e411a40ab846a04340c781590d321a44004852f01c2184c0558611013e17ac37b905725160ec43f44235821a000c004823523064e4cb7e8f9f04935aa41524235801208d408683210de6169c2d480032d56184435185790a6214bc3a2853d049206743dc8a2d130e25942a789708493187c9fe86a505f2011c0c880e729c200641cd8ed7004e089c9918137055a2dda11ac10d000608d42d385a9021a000cb558009008e4ff400386990c12180434885790a6214bc124861f0cea1bdc077801b048e1c7c9468057055a26746b542ad80ae001c01d94c5028204ec6b44249821a002434c86910a5e0384001859b0c222b647c840ab8a5e1a643488f128013092408680ab00065bf400487431f3d00260868003015600248c1947f0493043400180ab046b5bf4300969d1f3d05e60c78dea801302ac0868003046a1bcc00497130c02182433c800707d250b42d385a92d5616942d59393031e0ab49808d7f03321ee46f981790b165c7c0e48d811a7505e62d285a7165a30f2004c10d046a1bccb8986010492001c1f480ab0b4e16a400196ab0b4a16ac9c980090f7236249808df3079228dc277896307ed0026086800301564e4c11a86f32e2618043048679000e0fa42d58191242e469439d933f260200243a8835d02f250642da42358c02182433c80ab2d3a11c43fd83f5195502ae08686990d2202ac21a858f0dee0664a138234886b1804304867904920434055818f242e15e42d385a900065aac21a86f30e7e5c4c00490351b1216d42bb8dd318ca36f22dace131be2385432f8c648aef051c1e5849b009a37e224dc00707d200ec27044358c02182433c80ab031e485cb4e847103321ee460d9687189d02ae08684350b1e1bcc2d385a900065aac003849b1b7235ac6d78dad1ba636dc6de919b028602aa24dc10d086a1bccb8980070b1e1d1c2d285a7146e13bc24d87b91836305c2ed8c188937043421a86f3000e28dc2c782490af206447c382ac886b1a6434886f7066608d42d385a9021a000cb55859b0a5e180430486770c2259fc58640038a52000a1fac0070b4a16d20bcc6a505f205e21e4c141028e35c21bdc6f3046b001c1f485a51a6504360868cd6808f011c13a8c6c82f336e44038af6821b04342d2837b284e15dc0bc818f031a4aac2e787b11bba0f24698417987ea068400383e907ea15dc1bd94270b4a0bac8d89411190605e46ba8af3086a37746f982350b9a16246c48da51eb634f211ac57706f60bac21a8007284e46c4a0881791aea37745798c8300ae00ec42c8dc51bfa380411a849a90b30dec17591b10aee50440bc8d7515e635646dd47b1800e16946d88e231b92389c274858928c515de1bd810d000e169430087b1031e500448d85768f630dec08685a50b4e0fd4a00921703420bac8d287b92d5231822e7c0070b4a34aa1fac37b021a180490b819907e910d60868601242e5a748d2437b821a10d41bd87b12d5236ac51645cd8b12397a2bbc5771f3d161e70283c91c55126e27491ae886b0434003940106f610d43dc885b182910d600385a50aee283c300819107eb246c8d2437ba42e043434c86090c261a440ce91a50b0e1d0c99f85cf093606f2124c0171b72036c6d6410d99ae0434304861306f606d42e6824905210dee2cb810d2822)) (q (ReplayFast.packedGroup 6 0x1e248f5952a8e8347e43a4827b8e8647e465783a106fe549c4de8cab0c7e1d0469a93c127ae48ac5b488a323a21b2464992691936116413d4741849a2aa214fc23101ae0a7c3e893708e731b5c1f446f7a6fe32a22f9cacd0a7d17461c189dc891b032c06c8486864335b40ce4075853201d48fc8a9880eb0a642e88a79074201d452e837f0be60aac24686a90cba1bdc53583210d9622749348a8d12fa2a2237bc2990ba229e41d0848d0d5222d432e809b07622a1c19d8a8f0986129c2b49114867714a40e9833a80eb123435480990532174453c8a6b15121234354873906fa0e0c54b926900ea1bda39cc6d715120e8445a8d2d02c21c14546854f152e0e6403a8547151d1c1626b8a0922bd1746b1682990cba2a5ca7c8a5d2706222c8aa955d0641123614c84f10ba2123454681f5152e153c54445d185321b242788a790c7e07d454b8f9317162a22246c2990ba22a1c8eb889b0eae13c40fa81810919174614c8a8909e207d47c98a970d9218fc2a786af151a5b04b758a78891b2a5c9c18a5c86e7576c5a642338ba2015424641f5ac5a0dcc0fa82330e0a1ce41cc803f1866151c38e8c3c8e7308cc19cc3390c0a5712382c2330bff0e6401f8c1a83eb0dcc0fa86a90d92474444f889b11461f3442891690eb61c142ff89630e3304cc54445ff846607d435485ff0d924744451875b113645a444f88510f9a1c6438ec7450d811c665478977026517fe35484d10d9207d48e888a30eb6226c8b4889d2466227c42887cd0466159c28f918109fe100c0998339122217fc0e593f30bb62a4a382c6a90d9207d48e8889b113a48cc44f885106e608cc1cc87050fce2a242688075151e159c8fa81211222278c0e58a6b0b3e1acc43d46f7951e151c546423383ea1aa436486f72d522c0c8e8889f10a208cc3f38a5c84671bdc35481f52d522c0c36491d111461d6c44d9169113e21443e688ef14ba04ce31f862507020934103829906ce24cc1e6866507a208cc21d814702651bde0fa86a906fe34a4b548a890dee306caa18c168def2a243f196e30fe630621b9c3730e8a5abcb5486c1175a2ec453c8ae92a8255c433a8b3a86e707d435486c91756159c395889d24662e9428f91b908064bb41b9469788064bb45d74373975e10145d196ad0a8e2ea20fac6a907420e8cb168b3b06e60e640fa8a7915d24b545d686972d522ec234bd5710ce907d61d086f707420e8c59d872514f21d145d5839d0cba5a8431f86250532227c42886651ade4dfc5d793d1175a07d434b9487048657aa37ec54717550dcea7b807507420e8cb168b3b0d520dcc37bc74317610dce1b98bad17565a8444f885126fe29e49e88bae8d531a6461585c90e8a139e27386992c5a30aa352c39700e9139e34c8c2b0d4a1a6461584e72d5230a2273cba706fe47e4616863f09ce1b645459637169d139e15591f9185a1a6461583a10d724b542738a8a8d4b1b0457d45ef867e0e343589479079a17bc9ed87f88d3317245258c2d0d4a2e9c34c8b4f0e32139234cc6a5174e17241d886991842153c60846a582e61c742e48a4b185a074c36583a329f22bec3588a8b2bce191c3008c008c2338d4b3c861089cf139c61245c98dee308c8fc8c2d0d4a30ac1cc94f90dfa2e9c35483b1007e21d49c08c290416088c61385c90bb657446128c73246d1a962a586a518411c663578c108def1c6437b8c2a8e3b4c8c5a746f78dee308a38ccafb1846354461696a918522a2caa0838b169e162caed8ba68b1718fc14c862507420934a3d935b10de56042c586648dfb0e8c1d08b4f2bf62e9a354cb4f074a2a2c3548c2b003a580431f86430d5a30a46138c250e520c942a58c7f18411bde2aa8c108d530e04b1b96510c8630a42e38c268d4b05d460885410c0a0ce42aa8c2a8d3305d40e981c1037e1504302958723620ce461586991802560c6168647132a2a2a351d33f03411a664b48175269e0b9426f8bf68d230e8461b468d8c5e1c5233bc6c9254e15b426a8c688ceb4dfc5d742ad82c20ab2338c13f01ea531c436461f8d5e1ab4658461ba5d616ca309c173075606fa308c48b0379182636987408c0305ccade45eb871e29f22f4c57117a1177e1d08b9a867721e435386e5026a0ec4b24833a8b9f555c5a045cd8282531219dc4db043a0cea2dacd6d23250c461a0822f062116ae22e8bf683f70c9455292a90dfa07ec36c8d791b9916a64b38d5516150b8636b86bd0df20b841f44007800e36622d3c0071ba916960038d008b27001c58042e7800e0b9a2c3c00714dd15de00387188a7b001c47844e1800e19c2264c0071061126e00388aa8917001c9d14095800e0252238c007147d10d60038b128127001c049431b800e0c6a1fbc0070e710fd6003848a87d3001cacb43c9800e260a1bdc00724010de6003958e86e3001c4ae4109800e0422177c00705dd0d9600394cc868f001ca0240ff800e03fa19ac0070c350cce00386a886432a54aab8a6a86130cf41e942fb8c0e183c33a42e5805600c42318886851b0ad419b41e5851a0ec40f242ad8ada132213eca730cf50926388837081430284560423587061faa10dc1350bbd027e03f809e80af04f402b40478a56011a103c38112f505fe32a836482f30c6446e410d8caa086a07ec69514c903be368830880e3052403840ad819e) (q (ReplayFast.packedGroup 6 0x568c08a830b0f0242ac3cc81b121963c6429b8c8884af428c7f0800f04260914826803900f2020403e89a120d6076402590cd00d6064c75c84e3011210942ba8a5b06b23374b4a879f07ae1dc412b8cd503623c622bac2c919964e9c3d785352969109685192d515724f0a13bc69f2195084e0088fa501f203d42478fe0828b3d9c2148449088a110486390b52d3242f40a283d9090613cc203936d101902de7f094d9219500460d781ad1e3200447b3814f2156069c7f090cb01ee02340e880c921460d6c0b3879d0f3e1e143be8961213202dc2408483218a42f422089a1050d03267f0808d01ee003c0e881971d720324b748537218a05a43ce879f0f0a1df41f88ec3218e11dcb424011835e42ac0c38fe1035a3c648658193032a3ae4851853701920d6c0b5879f0efa519a007c011001e431c0a48910801f00440078fa51c12074c8048147028242647b380fb042600440e99009028e42640078fa502823d9c07d8d9723620bac51442138a1602a628282ee8023003c7d285791c12246c863815303a640240088fe12196166c0d98f19019658443d08777036a02a46ef80b508ee120c85e8425293e1b8c1f1853d04ee0782054c00f1f4a00447f081b503a6402448d90c7219615e40d98f192c221e843bb80cb24fa42f424180b48023074c804800f1f4a15e4865853700221ffc78c81b9215602a40e687a10f321eec0b583a10ae902a64869008802311dc48d90c7002214a40078fa51236431c0e9895d219614dc10981b92156038c224815300a2259c09b802d13ae478c05481e113424174a918b811ba255aa4b3c00f1f4a246c863895d01c606e422480511366074c0f042138a12527c017946c802311dc48d90c7219614dc0b081d32012003c7d285791e320704046961109061e8485e87990f5a1424212841f02d2170417f832b063e00448358acb042525760e9859a9237074c28e85989223074c804490d81a2032c75c87d3a67e3c622c4c1b91451003e0e9800e891f061c7b3428fa97242d204bc1871fc1003e804813b009215e486585990b36003c1478f19012e42d401d848f1ece05640c681f71d72089c06894c5086e4332247c0f52a16034475c8191036e28a204bc28f1e32162424780970fa63d9a2c4c4f109f242f41ed94ca812f025c17b92c71d71123e1478f19027605640c681f71d72089c01a80d105ee1e9ca5c90bd1b164332147c13b019608143d087a30eee37840478eb9010e529ca49848301d300ac85a408f827608143d0878d019606347b3951b10da412c27c802ba97242f2007cfe101f240248658537001e3ae417b80892081003e8048fe1219614dc2c480e9089204ec2bc800f097246440158085293e1a7c85e400f8a6e2c3423b800f120e285485e848f1e31003e07c813b01963c6404790bd09f21a7c007828e8b1303a409d84f126c602148c845179efe0224261c47326ba0292256c53701125b9a21fd0c70b12052421f818d1ece13ac2618f19019651ac256800b218a188c86544c38366432c7d284f50ce112b642e843fa18e16240a481c71d7203440e687a10f461ddc6f084ad2196166428b8f19010e529ca498477090642d426190bd087e58fc8d54751a5b642f228bc7a5106606cc7d28cb716da42f2256d0c70292162406881cd0f463784862843929be01c478c81b3095909de0af844904ee031c06880cb11e2268475c8f19048a41ac0c68191036606dc8268f6721463e9485582d3208d09de224816f02e6071c704890d1f4a06d40d990cb1e3215fc48887a10eee09dc83580b1010e02d475c848301d242f438f8517044e0bfc3a842779bee0c8c13b83c8922307340a08a29031e3d9a486c15f02de047c47fc13b1ece432c2bf951b039a412c3d0878d1a8e13e4a8190bc91eb29143d048f181b2032c86281f71e3123be141906a8c673d9c0c68eb8812b38240748445012a18cca9048dda04e35da102c57f2c21028e75482051d52028a455c90d1de921ee16795a290f308b411790ee90b701b49bc48598a5220c63a3880783a616623fdcaf9071a006a3f9c273095d1fae2ac89b88fd30364ae747e39a5e4b823e8c003279d1ee623995a680c301840e647b1a47214fa3a8c7770f5a355c05846f781f20c2c092468d9e1e0c1c77c446985620acca9c439187221072233c62f0d1a54ec132429f92ea14ac289427ba3f232bc14f8b1104f62f1412983ab2ac64fbc5548cad16d2119c36583a32bce17bc323829308d10a7e13d94f9178909ee13d8b6923f232bc14f8cab2aae226c8b49295155109ee13d8b110dee3b54ae846f78ea20a7c65587b1194e176c37b47b1853e09ec58888d30e9232ac657863f2a4e47240f48aa9049a0e0414c947b25391d468fc8caf053e32ac3a8829915511d4614f8cab0c7e549c165886f28f62aa2099c46b02650a7e14f8caf0e7a0a7c8f18cae853f0a7c13d8b110d7a2aa44ca864319521b54511893f16d2189c65341ff83fe0c923a0c71323490a7e13d8b11107a32b213dcaa904f60b2414f8caf1aa232b423395b10dbe2da214fc29f195611ac60a429f84f623fc65682c908ce19741bf82ab2a4e4eac448888b112a1f648bf875b0e822da41cf833f2b6245f497b934905b20a7c1e64741a2fe09ec36f8caf2dc62aa213dc2c92a4e47e4657874104f60dfc1d08cad08ce) (ReplayFast.packedGroup 6 0x447d2800100fa431c0ae805b1fc2025c78c804f01be07dc5018083218a42f422384f9216a526c40088430121025e03e90c700223e94000809709f242f402a84431409025e057805b00fa431c04b8449088e110c6c840978002281402d80111f4a3f8407c807d218e003c02a90bd090602dc3c981ef2132025c83640b78efa2044a5394850fea3ae486280952169025e00880550b76016c7f0800f02da14dc4cd89ff15921c6c48c405b891e06a478c805b218a1204813807d218e05740088fa50002003c09c80f51aca42f402a84431406520475c94a70ef61e4409384f12305016e0d581a900fa431c0ae800101da112402d407d812e3f840c381cf00f9025e0088fa509ea03e4439878f0f061e6c06480b71d7101f60d581a91e3200447d280011ece03d42c090c501da051402dce99050d0006000801104f900062de80971ece016c00090c7029601f47f081ab036a06dc8048fa521963c6427a8583019609de93a8d46812f000403e8fe1012e084e21f9008812f01f404b400180fa3f8402d80011d7206240c8833d095d0006000805b042614247d2827d027a09da13ecfa500fa3f8402d833d0356061c0c582811ece21ec85142778002084c86585091f4a01f47f0805b067a402406885c1036e3c640438623218a12bc0c788fe8427003c9c9421180064e4a064c19307e23d9a03ec00100b601e4040800f00fa40240a380c91d72432c1088b6d218a1614ad3846f051d08468048089001e3c6431190c5098a11dc2bf87fe8193016c03e9009028e05840008081219615fc29b80c9042211dc3ff80c51e31084600789f913fa30bc1138081138231ac86284a5093e5312064d5a90f6101f602d801104263e9403e8f19036242ac4c5878f0f061e6c05b8eb9032e064c85189611ecd02de1098161016d01f602d808d00fa3ae486580111f4a01e4040800f2dd214dc8628211143101f60088fa5027a065c0c990a31ece0b3c44c85372195000685e807d1fc20004804805b00223e9407c81ef04ee3ae43c7879b219614dc06481b12156065c0b5835b214509de02d90bd0002402403e8fe100223e9409e90cb04af022434f41ef80223e9409e812709f2432a000c0011d72034401a807d00b6051c7f090bd044e01e4040800f03de3c6412b90c5098a11dc99c877b270a43320f7c0011d7201f47f0808900b6051c85e81ef04ee3e920f7c05b038e0cf413e4001838e016c19e80011f4a0c7c02d814700fa3f8485e80cb04ae431404a81ef2169095e7328d7a83df016c0a382270aea1092000c05b028e01f47f090bd0002095c0f7400180b6051c03e8fe1217a01341138081001e14d4ad489c1218a38bc21680d91af653143d087990001095e090804d044e01e404092d52a42243499f90b51e3200ec215842504ae48442a4879f191107be00791a480fb42f402d833d03de3e9409e85ed00fa40bc75c407d80b60cf485e81ef1f4a04f42f6900902ea01f403c8081001e034423990c511fe13340c7803f234917b67d28189035206ac75c8f190502432c24184f912d917060e385bd80b60cf40f041ef80b60cf400881ee8aeb15fc8654425809a00ec21594c4863f3c6413ec1b903c1095e7d28227001e032c12b870d268659dca23878f08ee38bc2a38de1125622f485a8d491d71095e7d2800f09e213dc9c990c680fb3e948659009087e016c09e833d09f201f478c81b703c101f603e8081001e032c10288f50e4618ca064cf19011a016c7d2813d04ed02de7f08089016d0246a6990bd08f6432a02dd0990192402402d8091218a036412b8245209a00e403c808100fa2684835804b044e003c7048e2f298a04ec0a481411f4a431c7b380fb11a2253c85a90430b7a3b72048c05b0102003c4e0909900b60254064900900f2020400784cd08ee0914821825700f24334113865d0122243499f8fe11e324ce43bd880f0bd902560078d492742193404a4257a19a003c21d84370862431485a90bd1a924e841ed827c80b7016c865421188ee131202dd0cd00b610dc21890b5217a0f6c04083f880b7089c84c8079010201f44d0906b0096091482680390192402475c80d10422016c2bf94c480b740240078e0900c604ec0a481411f4a431c7b381b5063e06e407d88d121963f846b6805b1e3242d427890bd20ba15d424188150819084685580c920123ae40688245209a00e403c808100fa268483581d900964334113800f1c1208447d2813b0616083c3d687c30eaa1e5421e84372892431c85a88d11ecd08461138079010201f44d08245209a41ac0ec80390192402475c90ab04ae3c640078e0903663f8421281490282431c7b388d101f642d42ba876f0f7e083c10882ff00b641722baceb901120344a494425844e01e4040807d13420914826906b03b200e406490092156095c78c90cb01a2433400784250f4a07342c18585218e43140629684884b012c3df8763270a083c108843d217a0bfc2e0861d218d095e068906b0096433404380b10ef61efc107821105fe0c2c2e0905d1f4a187486381492cb9032612280c9035206240c58f191d72138c15d40c9842600447d28079010201f44d0906b1fc2095c0ca81971ece3ae409c80892196032429b8f1902d206c43ce90ab0f221bda12bcfe100223e94122904d00f2020403e89a120d6428c12b8f6705a6)))) (q (q (ReplayFast.packedGroup 6 0x18c794808f2c7a3ba402f87871bca19ac79a408f80a63c3c00c80511df239dc1308a31011d018e0298f0f0452014477c813b00aa3cbc02c842b122e39dc833826102ed0066034806700d601b400c82c900a23be40488ee9022a1e1c01b813b00c5024604880531e1e00d479082ed1e1208a436080511df204ec02a8f2f004a01b41fc8a77084a3ca2048c06900ce01ac03680198032419a03ec0511df204e4031c0551e5e014c78780619b963cfa01ac05300a23be4346807d012200d40318ee8806b025473b803500aa3cbc0648f07014201842188f3e80c301f402980511e1e3be409e806101f20f1c77d818f1e45032673b80511df204f402a8f2f030e3bec05bc2571e7902560c98199012a3c1a048c02300d60b2404880ab84023c2204bc3c5000102561e38f22812301f40288ef9027a0b441668ee91e4606540cc818f1e0e39dc8338efb153a511c38693630f1e152438b408fac7a3ba203ec0551e5e014477c84f91e79018e995812880c308b4183895880bf0b4c08a405b84c20b4c02f402b8096497a009c46d0f5100469cf9338801f1e5c3c688370f4201842924001801e016c78c8063218a2db400090c700263e9486584f5002240242c1802b1d72034405b90bc80c700048638439002240242c6802b1d7203440098fa5219613d4038402b80b61f4a000c011201200ac717805b1e3200040fb815902be42647b3805b1e32003c8658b6d00263e9400090bd09f221b4b3a879505920b443e1904d290e080483581d7108d00ae0098fa500b63c64000802b218a07dc0ac815f1ece426403185f9289242ac18388ee80c7004c7d28f6701ea426400890090f1e1e343c187a12896428c03180d11d7202540c88fe120964dc2031c0131f4a00449df90088057004480480131f4a04ec06c802b1ece09dc0098fa500563d9c008900901b2016c78c8063036e42ac1e0909902be432c09d800f09f242f40e6844311e9018e86580131f4a00ac7b38011201203640078fe127fe51c44839447217a13c4221906d067e4262015d0cb00b63c64008900900563f840db80c880570564008900900263e9409d800f00563ae459b95a709e211bc63990b48057004c7d2805b1e320044804800101ba38fc5018447217a42d427c949b09321c32009c05b1e3200448048001219600ac7b3814d00fa23c40fb90c50b0a004c06e8e3f140610a422390bd216a11ec1ec846d086612c43d490431046051c402909905da02aa009c05b1e32432c0d98fe1002206e40158f6700fa40240a6800103ee43142c2853711e242ac0078e091d721ee4239851700c6051c45e801321321dbc3b5877511a220143cc8827107e42d40b584b10aba0ef41f9835f08fe11e441d407d80b63c6486581b31fc2004480490c70292160c03e808f218a10e40488eb92b4e01c423784f301d10246863808f218a10e403e805b1e32432c00890090b0600ac7b3804f001e01c4278908103320b12047c07d00b63c6486580112012160c0158f67029a013c00080e3010610a422090bd09e601c203ec05b1e32432c00890090b0600ac7b3814d009e000400780c701b2020c8628445216a13a413d402ba1960044804800f021e00ac06c80d1218a3ae404a807d218e5a642c1827a80fb0044804800102a623c2015c02b00b63c6400890090282432c0dc8001039a07842c1858502a2431c0fb90c4805700448048141021e016c78c90cb03663f843d187a50f0620cc9b8807d218e5a642c185b1005501f602d8f1903663f8400890090f064dc4087800f02a601f40018533088e412a03ec0112012016c2c48f1880b701f402d8fe1002240240658091036a3e94865808f031e06447b38eb90afe546c080904b08ee120c0018750811f0044804805b1fc202440da8fa52196023c008900900b63f8404890cb036a3e9409d82050f4637843d0877700fa032c75c81a5010e5ba4a539493012e431424190b5089242f428389748123016c7f0801120120244064c18f145102467b380910f421ddc02d8fe10022402451481911ae63ae2048c011201205040484097801e06346398eb9216a021ca49407d80b63f84008821280b7004402d8161015e06f202dc05b0022402445487770f42382403e80972196037c84c8179028a431c0a480c8828b03ec4a7950d065a0cca06fc7770f4200448048147040903262c19610812f00440b080af038101f602d8011201222a43bd87851ece0504acf82c900fa07840a894ae80fb004480488a91ece05043bd87852b3e0b2402d800106560bf484c826b209a46a45cc918880b7004480488a90ef21e6c3bd8785011a02bc000906b050e0edc1d8807d1ece050407b959f11da059c0b482c906fe428c02d8fa505fa432c84c855f0b06158c19f90c700062dea02dc01120123d9c0a0877b0f0a567c3bc879b01ee059c1bf93710d6e05a426987911c0e380ca24830f00b61f7203ec0af050e0ec48358011201222a43bc879b0ef61ecc04680cb012e426403e82e305d60b2435e82ed2146413466580c91f4a03e41c08166819300448048e091ada13c41a383c9219642f48638583016f10bc03840978022402445487770f42051c048c205219501f60ab800106ad016e3bc879b0ef61e1400890091c0e380c7b3814101ee4dc4acf826b02ce05a4269837f08220e7cabe4011a196) (ReplayFast.packedGroup 6 0x46440008299148e22e415d814a82d70514521414b80aa013c6a98ee2808b07bc28189a88047052c101802329420154027816b1362102c538837b074224da011c2030296197405b8055004a013c0368019222e444c21680231eea084c23683f92219008e01182c9029602dc88b8055222610b40278019019e01447e181f90406197408a8787104a12d42ab84b28047052c05b911700aa444c0278019019e014c84280511f8607e4101865d008a008c035963d1eea00dc09c822d1ac608a41009058845b0154889842d009e0064067865d045a208c2ab84b4845b01447e18139006e014c842802b223d084e06784b3103e20843bb8de12672536c7f5818d1d9d08161d08956840702dc0f7c04f00aa3572094c05300a204a20a5c0b700aa013c0f784931aba53fc4d88203133e158c2b3814a840753fc4d88859132e15b40c8899a83df07bc10183b72d522962101c3b703de02dc32783b107563584472893112b6229451c41ef80aa013c24981ef03f35aa44c380b7004a01b448b83f91abd07be05b81ef10b2009403683f900aa00f41ce81f9113a48cc02989171abe139c4bf895f12ca4224274864883f348648fd89a483df28cc4bc81998ab209ea0bbc2bd120505ae205966c82cf0e049ab41338e7e04ca0afd47b10de1f9a05bc1770e7e013c02a849302be267c05b8a7682bf05dc02a805102ce06640af85651daa144c0b589de82bf05dc0b3819903de057c2538ed500aa44c40278f3100a222ac2898f37027e13dc4ef967702ea3fba0afc06900aa013c0368a0b0dba14cc0af8f3683df1cf40bb419993fe05ae0ba819882cf05dc0b385610ad6566c4f0416782ee194405b805503de07e425391310a8e271c0b5816683f353fc526854f139507be9328a2683330edc9f84177816e06640bb8535064d05de05b819903de015402881772a1e154434c4177816e06640bb81330ad61164027805123ae226c8f081d327da06f20f7c17708b2013c0288a5903de05e44f98747149a074c15681bc83df274c2a38a26839f00f45214199816e0664509819114ee289a0ccc199039e541c4dc41cf833202dc0e7827b032226e20e7c1770af201a402a804f00a201b44ed89b50a6615a479b88ab12ca13dc8ee41998aaa06642ac8978833302dc0bb8055009e01440c88a1703a606f40b08173128a0664a8789de833315c411a4191809e01440e9967282f30154028950e82ef013c02a84930042007c0118025136226b40bb899f02f2266c0c887472ddd064602780550926264c0278055092649a44cb86c90d5e18fc31096c1126e223445c839d2bcd05e602780550926153c4c94177809e015424989ad0aaa264a0a5c9972a0e266a05bc745016e1d0c0a5416b80a6013c2e28f0d08fa422a0b3c055009e44e479d847d227d052e02780550926052c39d89b082970154029873b1456294425381451492052c84591310b8a44fa0a5c5650ac227dc9348a16828b1b542ec40b78e8a013c02a849300a202dc4c9899f0e8626a40a58513028a147c4cb414b93265bf4a83899b0a9a257a0a2c04f00aa124c0288513132e159c75f913c816f1d0c0a280b70296541c45f88c70a9a22d20a5c04f00aa0144455806900da14cc79b88cd02be129c89884f7118502de0a2806700aa014403582a5016e052c28e851302ce0a6450f41678532057e4f6851f1395052e033806b054a051405b8055009e3cdcb7e82992a0e287c4e58547141505162b485710ade2784a8389fe816f015402780b7217104ce0f589da82530d341464101869a22da074c6471329037e320966a81933b54369873b262102de78a847d218102ae1cf93bc81531af415c8332814f00a415c81f303f1028635b9230812b235c44e40938126025457740938142029c1bf80931609029e050809515de028e5d985531799028604a8aef0aae28d204ac37d03a64e340ba81a1033e137cad4811f2aea01fc2cc85970e8e2c32049c553162d024651a8b04811f242c1c188ea80fb1fbc44f868480c700048b08ff680c308dc11d866280bf000c170405b8c7e0e8409991da806b03ec09b951d0151006602a8f2f00323c8c01a81971cee062c77d80511df206547748139016d00d600c8f23006a3c846b38f0700be016c4808ee880bf01ac83380d71c7a024c000405b80a23be407a80370276016c17f812500fa1e4a02dc037006a3c8402a8f2f00a63c3c0288ef900d201ac1ab82c9022a01843c34019922e016cb1e8e7700323c1c02d885b1e5211d40c38efb153a00d479080531e1e0b2417680a71e11016e73b837d006a3c8402a8f2f00a63c3c0288ef900d23ba402f8f0900b6018c8cb91871e7e171455e9591120a0e345214063804a01b41fe8ee900a23be416481150f0e212c0298f0f0272006478380551e5e01ac02c85ad1e7e08bc2e284311992179c000865d17d1016e0288ef900a63c3c73b805f1e1200647838067004601ac02d82c900c6097c101800125820a9202dc0511df2014c787805f1e12016c8cb406380aa3cbc794842b00a23be409c8e77022a1e043c3878b10161dc441b80a300c63ce427b84ed0a45018e02a8f2f00a63c3ca47847728ea3cfa02fc2611461016e0288ef9004601ac2d6805b0155006600c805f1e1201ac011820080bf00640288ef90276015479780531e1e01a403580390452)) (q (ReplayFast.packedGroup 6 0x94c1d5956315125b7c60e427d84fa306a140d4f9174909f613e94ff183d09f651185c7183a00f4a5c92c1182e1ab45a686cb04fa09ec3a38a892c162ffc94484b90c0a47fa13ec5c7183a00f45a694b92582305c3568a8907461b2c974960b11162ffc8aa91b50e56159c34c426b87420a0444d91e9183209f460d826104d6305a140c3a122d21d5c5b28a8884ef006c544815f8c7e057a00dc3a112c60a0460c86c70036306c14691d080372a2414082610036307401f837d0e86305c13b8c190c860e84126828f27ae2d32147c6d911a62b5457c401b87420e0c00d42818502305c1478c1b0b8e3074135c62704d50a3e1d0896326fe2d349e6828d913e226c45187cd10a245a43ad871885031b5435d8281183a18dcb1c428184c2306c13ec9c9151109de35c86bd0d5609841d08c1d0ff61394135ca231699098635d826118321b5449f42618742190c8f48261183a26545444261913645a441e8af92dc62a2212bc389049a119a114c3b103a612e404d955f23fe05bc1144249828a092412b85511835095e4e482568493051412482578aa22a22124c1450a9609ec3a38859070603a4124888b22aa45fcb5d856d03a6598c62a42499032154460b83e717fd051612481451945092612b8bc31aa232941d0824907322c3c55393b52456228c8f48c9f0b8e0982124caa7028a328c1248ca50e7653da124c25717860924130c261194109260a2803f1945051612b8bc30e8209ac553814516ce182465282491329051612b8bc3028a327431386091949051612b8bc3028a0f9c65280e918ad09ae650825717862a9c4e48ca514961d02130c46b1825095e848825327de0df41cb8393161e2a9c5b382a9067e328c35892e91122222c3ec915526920e440f48c9d064a3284aab91f91949092e2bc87408493190c3238c9f0eb2315a095c13b24ea04aa054c0ff0585005e00b80a8814f005c0534231802e0cea116c0170e0908a600b85aa8427005c1724009802e0022102c0170929080e00b8b088403005cb1d41f3802e07ca0fcc017058907c600b82a083df005c7f841e3802e2b4a0e7c01717ed064600b899082f3005c4094177802e28220b5c0171409052e00b96c48137005c04d4145802e192a099c01713f504a600b89f481e3005c36140b7802e03c204ec01706c1023e00b81e28107005c4eb406d802e2712035c0170a89019e00b84da80ab005c04e4053802e26ca028c0171355013e00b886a808b005c25f4033802e219a012c017134d008e00b88868043005c019401f802e020a00cc63f212d005e00b804503a6598200bc0210032019c0368023002e02dc5218025098a007c4c3805500a6013c94296ad12ae081450982a311c1009600b80190762009200bc019011e008c00f892d00a2242c0228a430c86005c4ab806b06fa56ea035c053009e51e414983ab050d005e0118051003e005cb1b88e08047014400f80190266023c0a2835900d6008c3588789055604a4492414580a201ac00f80510266052c00c806700da05ac48984c500a62302047c06700aa01b401e808f028905ae1c686b1003e1b2c1d195310bde05dc0b5969f2d7a18ec3238563028a26945038a3d175e2b24124416b867e0aa41c686b1113a226c3ec87e10eae4d2416c931d21a6459c2aa881902d505de1d185ef067e0aa4365838d0d62190c8f485272bce26fc44e87d90fc24d2416c90d30aaa05ae11881d903e1052e027894711fa247c358838d074654c42f78a1f05263682099c6d902661b6c1d481768267006405b8051008a007c0358133143a24842a589e91106281a099c01f00a201ac15586b106b2008c094c6c72c8102de033805500a601b4a92803d011f194c265406b91fa155447b405182520144327801900ce01b432d84ca80a302dc022801f00ce0154029806b24ba0a4c152964f011e01440bc892c80a3014446688e10aae22d2028c04f00a20cbc0e381bc811f023c099414580aa014c2ea40b7811e007c05b895711c224b41c096370c8605aa05bc08f003e05140a580b7122605e645689b71249052e4a388cd136e287205bc6190496023c022801f0296226c8b480b711620e0c8dd414b874647a42a58541140d02de00f91692da204ca047d2ef008b02dc022808f02f60c9a047c08f008a04ce36d8956811f023c05bc0450041023e00f83a1008a058404780b7119a583413d40b7803e0584022808f07420154029854b016e007431d86430baa05d450340b782ea231a047c3a100aa289c470838106ce162c9158a4d114647a40e74045811e1d1400c80b700ce01b42cc818b0e4218d402240b78b1e02da047c05500a2023c099950f13e504ce099854f02f226d2099c05500a2543c0c889de811f05cc0c8801f0d9205840e9956f073a023c2b684d50e56226c8f0853908a6261c11a8934811f284c3f5897080430064b548daa803f00840998021011e007c3a1891514b1023e010873f0e7a007a010d1e30041008e047802306fe255a034d07d060e4342012c053009e01acab6828680470e34047402180d20084012806d13b6008c36092d5121e047c1fe8a39232e23940f696a911ca019c03588f314a104a636c81288047008c52c40b780ce01b4b54969d008b2b242634023931e15644ed401f9b56006605b8023008a013c00c806700aa014c00f806b054a) (q (ReplayFast.packedGroup 6 0xbf45408f22828704d40978011203600547b78141006e442413d81430a120bf48808f2308f6440c046814d83ee073411387a71b16442a0a1c6d72bd2050c8ac86f482874424880851108f61364087d4692205023606880cb1d924cfc7914015a3621af400a930f154235b200ad1b1029a11dc00891091c5a0054880847b0906440c79181b903ee2d7c1a48034802b1424a4f841f07c6161a008c1a71fd2442429b8011220e15ec00a816d03a604d40d78b7d21f25a2467583a529ea2f72026c1931d9100560d38fe90022441c88481ad1e46023400a804c81cb52e4880404d9fd23dbc07b83f10a6e53b200ac1af035a3c8c0a791091ada074c0c981d11d925ba4881881d08ea43ec2228d19003e13140f882192bd500460e9830f0892273c076817d034e3fa4072850b0a1213c40a79109035a06bc79190f905fa00447b7816d0a6e076487c910121a2091476b93f5221641f418085c51701004679180ed08924404087801500020334008843122150056880824705e63b5c02893f521a2442c83e92bd06022b8a008c0371e460234113804d016600443bd80150ec6050c868824122161f1483e430f834e3fa40728509220213c48849103085a06b479180cf0efe0044186d0fb060b0f5ca60417d826a03960a79109034e05f409b81ad0dbe3c8c0728f6f18e643ec1828ec92a1252a423b848322062c7c88084490f610c160be81a7029e04dc0d680e503263dba072cf231fd203dc18680e5060a1b7c7f48b1f0426527c88080e5011a4424a6c96850f3e440c3be9484861b043c0d14305a72604ca17ed10908ee120c20f910082fb041c0d38fe9221206b40d7813102fa3c8c87c853f0a6e177c42282d122050b9622186eb0b4a0c8c18d83e302150b8e82a82e723610b8621e910a848b0efc00041d9848a076216ecfb9203643440a3833f02490b660d881a921f23fa418586f70f82238a0ecd055048241f40ec804b2216020402780010072061c0c98fe91d92138c04487bd0ede1dac3d988632a320ffc16490fb0b5a46c47dc80f90e960f5c1fe42d7830e05b4a7b91a485a71974693405184860142168c4490b22350211fc23f00a10b3e06c875e8023120c00842cd8c7e190464742c58aaa006a0c2c34503920f3a035c18500d50a4632a8223229e5b4c148841b017e04a215ecc07239d0a5ea6281490276483a14ac6d728c109a62948596800b036423d800484730364808421581ee059604480d50985058e26f802082270e8412683812c0504461ba824d06fe0aac269859f0e0e0a5414b821510a610741f683eb0fb61f5408887cd22fe1da40898683252a0da417082bd02c61dbc3df81650e9d085614b829506ea18ac1df8345276a04443f783ed29dd076e1668cc082cb08543b340a585a60b1435a85ad0b3e1c1c167876509a60b444c6898915322ed431581ed05560e1412682d902ca4a7cb5f82690472044415e80a502261dbc16e89430f7e1f6c3ea81631bb245fc3b485b7276a0fac3a78767061a08520b2c385055607b431586b50f9621243ec88290b6d04461268385055607b431584d30d6a1d8c3aa876f0f5a0b8408882e304d21f2c3e388490fb2235c8bf82d706d24ed40b28305042a16dc0ed83eb0e9508562e1821485c70af405242e1849a0e1415581ed0c561ad44a18a3b02ca029216cc5dd0bc63134628854f0b8e314a15ec38501120af2167c2cf058a2a640f6862b183e134c16986b50b3e1c1c1c582d918a60e5c3528c41008631442ed8299189a47f45ae867d26921b443ed8c2d10a246d406f8c0e85b3153c60f42cf8a9a58b416742d385a20b1460f82d905a62ed216cc37515310b4e2a38c410d4a153c62942d18a9a0b42107c20f0f861d82168c5ad059a0b3e2a88cc0859b58b43b242c5960e153458c42c3849a0aac1f785af1a7e214c42683bf2bfd0af612682ab12860da43f78dd909de459215cc549056f153413d42ad83ea3102151c04f03350a8607f810903350a3e2b1856f18090a362a4801a850307d4628427781fe047a00dc28104d6307400d91f9183e18fc437827722aa2e94b4f8372850309ac60e801b23f2307c1478b4d05022a24aa0826115f10a068fc8c1f0502228c3ad889b22d2227c3e6801b12c60a32147c28111461d6c44d9169113e1f3400d91f9183e258caae828d974a016c5444281803647e460f863f2d3e2d34140955d17490a0600d91f9183e18fcb4f8b4d074247a49bf8c1884d7006c8fc8c1f0c7e09ac5d2828115f24e0c44591552d3e55745a64281a3f2307c135828084fb05d4116424982ea220a00dc01b04923074146828e8493092457c801b182209f460c838d0d620a8c5a682ad151218bc1508c1f0c860e8c3f142a185420eb45d242a192420a82156c24915f20a8c5a682a90d621c0c00d8c1104fa30640a284d50d9e22448b38a888547092457c86b1071a09f460c801b18221b341518c1f0c8609ac5d295b7028a15b42fa87268547306c1d994a0849309245d285ff183a09ac150d1f9183d0a3e0fa8c1e84930604a7c801b174a0a3460f824903ea3072146d4ff1835006e60d801b10b220f48d2883d183a1af4a7f8739183e0adc1358ba484c30e548d1401b8036566c60f401b95f209f460c8c1b0d8e190c130955d003509865a683a3051a006e5d282610036305c1ba8a88851b) (ReplayFast.packedGroup 6 0x3dbc0028fb9001a440c00791090026406c0d48f23019e35948808443035643e407a8139022e4dbc3c38303002a4342009c0f501b21614a35400f80163dbc00784470109003e0069103000a3ee40058f6f01ea04e40078d4109e2049c3c98015002659d200ac0051f72002c7b78139006e012402780012216036c21d88d8802700147dc800b1ede04e401b804921a24af4028800101b608dc908843b2215003e0069103000a3ee40058f6f01ea04e480d8d7b0f421e8c3c6878310da0454278906d05b90036007800b033e003c7f480051f72002c7b78139001a43e40d88f23221214dcb3b84f105a1003622480ed02ba007c0028fb900163dbc09c80130012014c4d081f3157a000483e9055001a0b647914013800a3ee40058f6f21a238c495e82430489003e00a94f7001e004ca474015801e13c40028fb900163dbc07a8139024e1e343d0901b29ee112400a8ec905ee442200ac9c1002745bc8d2400f801e00fc7a0400fa21200147dc8013220213e4007401385a2002c7b780051f72406c2bf8013011a5272009c00b1ede13bc008d4b921f5003e884800b1ede00147dc82d1203615fc9b38cd102ea153c661400b8016003c0028fb901f200bc008801521f5004600891030026002c0028fb9006a441c5fd8872806b164463940158016064c7648089005e00147dc80f9006a1dac3cc8014806b00147dc949300ba034c092812721462fec0089103001600147dc8449001208fc034402f8f1e1e6c0028fb901f2002c0c98ec9011200560b48537221100460028fb900223fa407c800b221214dc0c981651d91004e00581871fd2004c87d84f1000a3ee40c98ec908ea442404480f90a6e51f2009c4f10016004c0c38fe9002a16448819109005e141c880847b29a6210c400830529a900be0098447000a25d200ac2d70015004e005804d000a442488384f100163ee40c384ad1fd100460c3800a801f061c7f4400ba03644242bf901b2212002c00794f711aa05640028fb9027614cc63984290886112487d9101220611ec009400b801e002c88480051f7213e48808015203604ec04681cd0f4e012400894c5000a3ee40248e2d221608ec44790d120aa00ae1b29396802b00ec87d95030b3500468858437087643eca819102801700147dc901b027602340e687a31bc21e843c6800f1c5a511c09594171fd203cc005818d1d92524c87d83fb21a2168c18390f90fe641f2007c00517f6441c80d80051f7204ec007870d1fd2063476480d105c201c2002c039000a35b40178076800b00d47b78011203600bc88381490056001400a81031e4658443a6946a806b0044046901a805f00ac0028039002a004480d8153005e35b47d081371ede3fa407981410ffe51ac79180d901ae06e488190a321f20024493402f80560014017852f04f500be01580390022406c716802f0646014c378834d20fa442c06382e52362012c11791011ede10c401b85cc805f1b6401580050022406c86881470796428c01786bd0d7646c47b7808d023651ac95e80f718ea06d47f4402f8022406c884817901c23c4c8818f231d92021c311402b8022406c2bf9108800b004480d91090afe0014883801120360234015802f11a646c47b78141039a1e843bb8131006a0f6c042c4ef21f500d601c8015293e5aac1198085018202cc791402f82a600e4008901b1c5a35b47d08137083e18747b78fe9005e009c08281070ca61b5462c93ff0b664e9400b91a9257900ae8808011203602340029107221610c40158141006a3dbc46991b08057001488380390022406c0e687a5005635b47d080dc8057442c46991b11ede00dc6a6802b21a20c8c83e40058022406c0a4851d0072005488480b12bd202d4880842f09e616c4417883510162094206840707ae51a40029102816b4b6c5f9915927f23162058cd6d00ef4c3c8d840399c5a00e403b91010a1e143405a80b12bd246c407d86bd05de1be2058d1090022406c01c91070b0602c413d40b581ca01de008901b0072441c0a491090b0613c400a842f0a4a20bc40587f5080e43ec1eb810f09e2005401c9107085e004480d81492212160c292882f1016103441a8825000b036400284b50bc2442a01cc0112036442403b857f007101de09a80348073004480d808d016a440c0a980150022406c03b85092202142c28280391fd21ffc0a68f2280ef004480d81b31e46032c03b40b589e2142405a9100807338b401b803905c63dba05ac0150022406c88482cf0f42202ca6b830d296102c600885990022406c046857900ef13c409a8077006b054c008901b1c5a051c0a090d1006a3dba03bc0150022406c88481cd0f421ddc3dd85730a6e3fa40d980b51e4500568848015016201dc284910109063c8c081c1b301b901de008859900ed02c603b85790022406c00a8f6f028211dc884810303663c8c065848322024b6cb0890fb0f421ddca85800b0161040e00a80dd8022067a03bc0151ede11dc008901b2212050c0a780771fd2066c07b81032206036423d848128d6440479192db01ba57a49c98d8e82073dbc0468d49138251ac22495e880ef050c23b9109036a040c0d981751e462c7c24086df0e6e440c03b8136829f050c008901b221216142c19103220e11246e14143802a11dc008901b221204d40a185850b06440c88384491382))))) (q (q (q (ReplayFast.packedGroup 6 0x13c40fa810f0032159c36481b52416227c40d812b094e05a42a987d72df6100c9768113155906d600c812b09e2043c0fa81692d52154c0898aae82d3043c27881f500325aa40b488f90aa62f2a0b4c10f0256191c47c86c90032159c278920b113e206c0fa93d910fe1a5a095c4f1021e07d447c96a9003258cc0b48553153604ac62d41698aa62eda00cc33924d2018cb54801904f6043cb198169153e04ac63c416980c605a45318d4b156d05a603183a102562c9cb6a8cce8033018c93488f9021e58cc5dd8a7f17a62fac2b886c90c4a0a645558018821f354408788f900c62fbc3848063021e58cc63e926915a2334c126816906722cac15596a91a1a09ec320862526fe342415685a10142113c2fe416980c62b445c792952d521fbc6868851240a0ab20a6c7090c8209340a6410fa3f258cc0878c5f0aa6303a087d26923f2018c0878c990aa61722087d26911f247e4b198063067206d40e696a90942154c140816915322c1c623894b2766043a0e6c1b5067247e4b1996a900c612840e6818f8daa063a0e6c1cd103621440e7810f1165073e628887f1a39073628f8565105619242a98c4c836b0ce42b288f923f227644ea801b179e2acc3b28709049a05f465f81a7102e55449bf8cba834f09341c087090c82129c14c95f30c4a21c443b91690f921a1c3ad836706c6099c227845708b60f4415982b12baa22f20d0c153091501de26886b300ed01ae03595f682cb177c6ce40d38532189431f824d040e057c235935b27824f5caa1808b0bca0f343b983d080bb4b5402e40ab867a003a02ec1a11aa2018c02e80010532345c62183a12dc6044c9158c81114647a468287592c6646d40698cc52d7901760d082930156034c36c8d510d72017468b889702c901760d082c91aa2017462385530ec902ae19f80aa834335440d0862505324b545d68bf5095618fc332886f22aa5a845ea92690a922f7a0d0d2d517e1063e31b818f29724a0a0cdc6b7082d063e2eb9487239105f6031803f0e864b040fd80032726111c6e64179874a45748b5885e82db168432188ae82d307d45da416587424ef205ac0750001018e3a2873100c502562b7801880c75abc031871d012a02d43a280d103e9025638e80632d5e1c4c022854d2c5a076c0b281590d9213542b6809515d62f2c53d8bc72a8255c433a8b3c812b025458a8cb1155e235c3f696e2812b0e8423596b70396025452f41658e8a03420acc9ef1781053e0408079098d018e3a291f7029e1a945f396af19e21d1436081d3158e2c940f689492d5233ec14c8062829f1a943a286c1029e5aa4b57874523ee1d14a7b837d0e8a03440fa8145074205942358ced02b22c820b2c3a114c234a455a41598586550c619414fad5e1c74b54814f0e8a47da0a7caed17be2f8c53e95712a822ebc9bf8b40829b4814343887082930a6431f889f114621443ad95f32b6a1f9a0a1c3d1079a198c030c665028e01843f4414182be51ec235838126b64f0443783d1079a1164acc95f282771b242b88018825711ac0fa412787421052011c02d004e0424011412584aa008208dc22b0041046636b822c822f191c34441158dca0fa2087c6412be5041e4dd8383071e29ea082c33d06fa0f1c12c410384b2213c1de83c3211d03ee0f5801a81ef052c2a040f58c9e19e46f1828481e71bcc2cd40e58caa4bb48f9840f043e0082070c0df16361982003c0070b6903765a08b430ac62d2206dc4650041034e06d8b9501a6037206dc0db2d522e4a06ecb8901b601145c940db81b647e45cb40db96d603745ca86af01b6222c97481ca81bb03745aa40db8c7e4554070839d07422d1406d8b7f02320af43648b7481b7455407083a1168a094c1ce956301b62e52070c63f23d2473c5c886c916ea49a45bf9313236a2d8206ec1cb08d658b45a240db8aa22d5206bc1610469034e2aa8b6a81a314a4403403980725b4c8a7825104aa0b044f340cb8c361002063c54f0aa2006a060c00500020f1487840b5814a311a059c4270895029e2e28408808b20c405980c10e8e19ec02284c103a614bc42c80c72e0a5aa438080b5014e06dc903824103c1029e0d0819d014e0784b0e82f1042d02d6b8296a90e0202d4327828b048208f40088acd095e0e6c35e82f90b26063c08e8fce818f4cfc42e92c7037a009cae640c190621d1c059867b008a074c1a783b103c102d60b98321037902ce418852f0a6207c2058c3c70009029e37581f30de211c204fc0db01a63b8a046c6cb239e22743f0831511461d6c44f8851059619941e883a700a2051c11c40878a9e09aa042c39b14b60012023c04703e501de3848bc880e31b2cb0540698062029a02ec3810b1501461d18310809b0e0cb5d404b874a34b2024c3591a8900e61d88290806b074c300403380662202003c6a1000d00be03d809e802b026c0e740138dda10d2008c69515ad003e36b80030df1002e0ce82eb03410016007800517f600440079107001613ac7b74011800a3ee400593671edd003e006800f203602342bc80051f72002c7b780f5027207343d0878d10da442427c950b00224402007c1d3001b00147dc9109005e3fa4007800d2206002c7b780f50272004c80d811726ce4dbc3c0878709f21ddc3c6910108860054868898b060e43e483e81b1047e2374791402f8016) (ReplayFast.packedGroup 6 0x6462741d9803230d20e7c01916b5073600c8b04836f00645d941b58032312a0cfc0191301063e00c8a9682fb0064562417b80322aea0b5c0191545056e00c8ace82a30064541412980322b6a092c0190c71047600c8b70822b00646594113803232f2084c019197103ae00c8c9681c7006458b40db80322ac205fc019179902a600c8c5c814700644e64033975e2fbc5ed8033177d014e00c839b004500ce28f8864804f00640514023a3f2006437786e90e1e02a4011874902ea074c0cf4023aa8e009c379917b004619bc33483510e8e1cf438786e90dde00cc09484e104ee014c19a853b03f203ac8c881a280a7009c01180330e1e04a427084df04a20082019c66f0cd21c3c23282550669008e01980270de605d437780530dd20d3c0b5917b15221c3c01182130c9e288c00a81128067009c379917b0e7a1d1c0fc402780a61d1c39e86f3004e02fc0bd8a91006502fe6bc928b0cd2169c02781512536118c22f853b084207e2013c0530e1e1ba437780bf004e036c548802281b71c3c6bc804f0541009e0138491232102fe24880bf0052464408480bf0c9e038c6bc87470e7a1c3c37980db251619bc027811502a20cd41bc853b03f2590c8b840db8c9e014c598939d05120824120822501b504566bc849104020a8a084cd7900a61d1c39e870f0dd21bccabd81090cde013c24d82730e520f849ee81f8821302fc071864f00a62a44598820901b61a9c0f281b70a85036e3a3873d0dd21bbc37983e903ce52b40ad81f8817f038c3278d7900a61c3c16384e109ba036c01083350cde55ec05f9239051600f49fd40e382120944071410980a628bc94581511af2013c38786e90dde042430c8607093609c40dd40e38e1e0b1c27084dd0249014e0ba86670cda0454387833500a6137c26e82510249014e3a3811d00a612449a784c480a7047433986ef00a6038c0be873906320c5c143417d823a014c07687470e7a1bcc0fc4115823a1d1c39e86ef0de6117c2318465098a03b42488129022a07e208ec7470e7a00643a484452582082408e41598032239c2ab8c66825700646338ce0823b01fc04083572a96020a089cb310165036e1f284df01b5015602a81bc82230064aef410f803255e2083c01920ea59a2082c8790c6241cc13a909481fb16640c8859a81bf29b400c8a750ab229aa065c019020d021600c808480c7087415f403fa34a006600c80cb028a00fc03140d381be0a7407040638032018c55f85531519032e01f8063100602862a3828c807f00fc00c8063028a0ae400d404388a21154234403fad5258b401f8043003202846638be30196006432b8cfb0702026c8da8b8311d233ca065c0191866006463781131aa233ea050c03f2c5a032c02180a10aa6006403185c91752195c1268381186e1a4431f947b01a61f1c0878c30814300fcb1680cb0032154c4b5896f1752300c1c081a701421a42065c01900c630bc5ee8ce708d6354467540c98762146410e806702e202fc87a405d829247a201fc03f00c60ae201fc063007e01742a38aff17560e6441e8c3d01922d4c94a922b1146555c07e40c9849a018c1c0930d069a07a4064893318821f1c1d0863f2449028639d807501921b7c002800107324b2a02ec5470086018c2e4803f15fe05cc04e403fac5a151c050805d0d6e0b2403184d30e0e30ec01f8c3902fa30f4b4980ca81fb354462040cb80ea018cb1085a1049a0aac1c592c504ca0cf43e580c910fa1b1c620403f80c625cc4bb86b90142017412682ab0d6e0e2c02185c90b5a18ac0f6837502224b14596833d187a1f4401f40a180ba0b2403185470b8e063c61e8c392a8635441d080a480bb018c37e4043820a04ac0218547020a04ac14680438086006439d836e8087354402e80190d822c9400c8cf1186e2b1c03182c903da010c67d84ab0532000490d916120c5010e00c8ac707160b24678804317ce0b0c3b2405d803216b40ac835901960b240508d51158e05f402e40a18e760aac1bf870900322b1c126874319f603f40da8b8726fe33dc0508144819713c40ac83590196006438587430e7633ec5638b25073203f45c388750b0e04741ef923681fb5a4c3ae40cb8c6e0064385961b164a1b4c2dc92370dbe03f406541b58f96043a0acd62d003247e45f340e1894e121c24280e129c904ae082812b02b200642a4814482b313c40fa412b89e2154c0fa410589e20064031827b020a354409581cf036a010c01f837d055a05640e68abf19c60b0c5ee41cd89e2018c13d8d510a9a0ab20dac4f1039a13c400c8063055a153455f8ce708d606d4aed8bdc839f00640318ceb014a340a095cd51020a018c13d9237025613c40318b2b039b05640fa412b80c609ec0be86370d7213c400c82ad2c46063c1ef812b039a073cb168bee839f0064031854d036a13245ee41cd80c658b45f541b58032018c2a68c4882b30064031854d163904ae1bf86b709e2018c00c96350e120aac6228ad11a1209342d086cd0f5604ac68641059aa2018c082801919d613c415b82ac8257018c56887cd021f5a4c499410580c613c4156827b020a153400c8abf08d609845ee410580c613c41568399007e09ec03180190a9a339a081c259020604141e083cb21350066095806324d21724087801911f25aa42a9815882d349a4354412b821e)) (q (ReplayFast.packedGroup 6 0x39607280ef2c662ea2077c087036d039600d8ba3020a03945d780cf176a486444f8857113a06dc2a78ba924d21aa420280ef0c89041606781051769041e2a79269175104162b78ba90ae205a2072c6d5036e006c2a78ba90caa174c10f808281ab1abc00d40cf836e478c39f801b0aaa2eaa060c547003502de37d800b0de90226387938d2c6605d4349869b09be06fc0d08add026d01be53e854f14f5013e6b69193000e054cadc403b8ab20512015c217028a156461b4013802607548c1401383a6013c9c9802b0026528415240138056061c0ca804f18e602dc00981c51ada46c415a9345261a234c0ee83030cde2182009c0b7005635042218c7303260b440c38195009e06b40378303007a0314138827506ee00fc38780830026075c164803b1da6022476280cb0ab2154c088828081130cc4aa885590aa60196187828880771aa401d80650662022427c80c107723eac2be847b1809030619886e11f2e03047db408981120ee46c68fb11b663f92044d0e51f5241bc2be830b16a50196198808921aa02248878fbb20fe15f4032408989f23e647de8fc10b8a15f423d8c7680770cc401d80892106446c56f9111018317145ab408987723f9c7da8d8d1b6500ee8708fe321de3eb48738ec120e6041401d808901f20f642e28752816f00ac639819305a24e4c0c38195009e1bcc15282fb06ee00146af805301961554083402b809e06540678c7303260b440c3802b016e03045488541007d030618185f30182357cb7a8c50816f1974181806f8be600fa015cc730de619ec000800500560eec037402b9abe02dc61e8da70055033e0c3921f007d029e1958c4100af0664144404f832a31cc0d8819301ca052c0b1815505920b446a093930852110c0998273052619740d581b1035e0e7401f853529d6020c30a804f03ae068c02b80d50036056413d4057814e20746b9900f0ef61de43bb87e50f36033c09e8057191212a411d8fd8819f5ba423a8fc4814f04ac7448e8d1d0e3a04742857d019e1204053412b82563aac7708ed909f23c5a095c5bf019e12043bd8a150fca3a4c02b8e8e81ab03547378e6b1cea399c73884f907a903566fa80d503f21aa42ac812a81ab3bcc7758ef71de23bbc06a857d08f6029e1ec80a683f313e478d8f2d1e563c2c09e823b03f1068e6fa8ed303463c7c7398ef51e1a3cc409e887903f30c1c10741a39e9620747458e951dbe3b6c23e8a1482ab055408f802d010600fa0b1d4ff01c9052e072803f29d61814306868b1a8103960c981ab036231cc1d580e529d656a4aa389eb293e0edc18180051abe357400d805301ff15540f040e581ca3b5418140e5836203948f18155032631cc9c9801f140604cc2248d5d06ba357c7a98c0a81cb4e4c5f440b79abe138c54a4033870617aa011c2c7041215240ed400b801600cc01186e90dde1bcc05b873d01ca05d404180290a8206743db94e11521039638782eb01fe0bbc26b81f8816f002c18186e92ab1002e01980230de6020c2cb8029258e05d400540b38e1e058c00b409189d6032a019c0330c32183c3038175016d00ceae291f900461ba4aa3870f010600a400b853b02960d541a9939b07ba117c306844d0dde0d341f485a5038e1bcc19e804f0122165407684c508825b1ca8a803305d60bb40c980b3003609ec065955101c902ce05981a300a616a43548bd319a62adcb708ccc816702cc0d1c1a30a3e096c0e5825d0aa6159454341a38aa61aa2059c0530b521ff45e940338c1a03b42629515088200cc3db81a280675b1c19e837d05d2079c10580332aa20cb419780b31126215c2ac8c3b0d52310460284050b950cbe0248280865b1554182832a8067071c019801b04f603962ab81092c0e0a82019c1c7079e1fe43fb91690eae45540598333065e08cc0199295050d02ce3578be08123013c54881d30605013e01186e92a8e1c3c0418029002e052c22f86ef06aa0d4c9cd83e9005a1bcc027809101ca02ca048c5950659014e0298a7f071e0a02029c3830221008e029802302ea1a9c8f8402380a61c3c01184e106da223200cc01901210cee00c8e1e8673006429042cd80320b3214ac01905290cd600c970881270064049433380323492197c019190d012600c8048865b006450d432b8032239a193c01914b50c8e00c8aee864300645b1431f80323e4a18dc0191a210c6600c91ac862f006466d431180321bfa187c01918cd0c3600c9254860b0064714430380321d22180c01914810bf600c8a5685f3006450842f380322832172c01914a50b8e00c892885c300644c242dd8032274216cc019168d0b5e00c8b84859f00645bc42cb803227c2163c0191a150b0e00c8ce88583006451242bf8032288215ec01917b10ade00c8954856700644a842b180322f92156c01919e90a8e00c8b3485430064660429180322e32146c01916510a2e00c8d0685130064687428780322e82140c01917d909de00c8cd084d7006461f4267803231ea132c01917f9098600c8d1e84b3006466f425380322e72122c0191a29090e00c8c8a847f006464742378032314a11ac0191a4108ce00c8ae0845b006446f422b8032236a113c01917f1089600c8c70842f006467e4209803233e2100c0191a3507ee00c839a83ef006457241f580322c8a0f2c01914cd078600c8c0c83b7) (q (ReplayFast.packedGroup 6 0x8a0a7c577004504fe0f880228273197471a41338cba53c2097c65d2ad9049632e951e82370c9401141138cba4b4a01ec03d0045041e32e83f48203598c01140ff9446008a07ed229004503b6960802281cf1ca401140c98cba0c0a061c747004502e63268022815b19748a4409d897a008a04bc65d024902460a493ea81030ebc1d68659007d01fe2b78838808f0dfc023407b820a47aa03cc3a5010101c6ae4833a80d301e4034404787462bf2011c047018e008a036c1d304d1011e03d806b00e201ec0368047004605d45e595af197e03dc30f84e480e301fc0238023192a2f2c58a892100e102063ef87e122d222748dd85f72d7101fe934807a80db01b403dc047028901b60238b6f00da011c038d1f9197d01b60238aaf004656dc5e580e92c66316a02bc1750231011e0118555008e292c03680230d5e041402b80710e2a222c8aa807b2c6649a4adb807f23ae2ef41d0937f23d6321203fc023020a2f5c1d091eb26fe336203dc023020a1abc38a888b22aa01ec03f854f0462331a03fc0230a9e475c637407b804604143578715111645fc01181d30a9e2b0c01a958b17c6058443440718c5a008a02bca4b00ae008cb1995c880af07ac525806d00ae074c0ba85990b3611240a7808e80db074c036870f2c6605d4934938d0d261a6c03881eb0b3218442cd407180461abc2ac8b59181601c454a406d8046153c01186af19f62e0c561802309ca2f8c038803518dd015e67d854d18a1011e0118559187900be36b8371013a133cb5a4023804600ba009c1d30762004a011d269004600be10481130a9a076a011c1750046094c017957f046900be12c80470ace00bc39285790606008c12983b12239011e011825307620b1c904802f04b21b2401182530486191c2b8872f00f6227c44e889b103648cc8b4807f044e015c1d8806d091202bc04082c703a606ec02381211a6e0822040c2590d92090c2b8802f0c8e1cbc44e923300ae4604089407f80464c8c129402f80460e84017407b8416096401182531332088c100406d8046094c12c85fb1a6a0a8c15a811309a21404090810080af008c1298259080610148a782008047015c0368235075a0ebc32c802280db015c1d5807b04b201b4104856d0e4a0c0c1d1911c80f7096403682090ada015c36881d302e600d41d592ef23e2090c15182a70d3a191c5278459067e0e8c44f889d10361f84b798313041604840dd80af0912100c20285d7040101b6035805783b6015c12c823500f6089c03682a300fe08242a6811280ff0e940ba963301ee044c12182452ca601dc44e407b8ada15c41049633048501b61d2885f0da20e9444d8a010225015e52582c70226154c0ed404782ea0702018c54d039900be1299323044d00a614083a10511004e15a821b026a1b9428c80c904820d2c0e1851b0a2a02e45014003805e000c81083c721ba091c023810502ea00a40c6815705da3b3caa98057204206cc88e80fd00263f0c17b82c30f460ae470840299eea00bc0019021078e4374123837d034a039c014806d0e3e44647e1867109ea4472014c175005e000c81083c721ba091c03f80fd007d000e19c8083030e05cc7ba804706fa00c401481ef0006024488c404782e60c9a017c001008e3b3c12f802f06fa28a481080032232447402b81ad03523f0c7f584f5027e24249258af480af0aec7924047805e0df4514902100064464082819303123dd47f584eb07e21e2c41f911d0af614dc2ad402f812e437200fc06b008a00fa009c8090322232a004c12f037d000e0e9800301da40ac3798003089203b40ae89a100125c140b4400d8186046a001c00324d20ce2001c02f003e015c00986f3000605749c98d410036111c02380cf00f6003400c834d020a01248ef8f7480f7033c0cb818b00f630f4620826b13922a3a03dc0cf003601ec1d0832a80f7445c7ba8feb1d9e151c10a4047a60e55741ab402f803e011c379800302ba4e4c6a08447005e003403d930723fa0d5a03dc339012604141a68305020e443202bc6f30c2a571419c40478656015a017c1971abd007e37986eb0e6a000e01786f3001a000c8c1802f0de6003400181970dd6011c0d8815d038e01ec9c9839d067a007c50183570892111c6ae831d076a357c2eb8c0f2c0e302203dc6f306a607cc5018449088e35746af8c0501fe006a023c04702ba104c8da8532808f00bc0d886f30de21bac0068003008e0844099404780f603b4a4884930c164afa017c6f3032a1af41be81b103a206bca7c91e3008e004c0f980810892111c2218133069a00bc7078da3015a04141878318815b423479e8fd11f0a451c35f9141227608bc09c80ac808f06540e881af008d068e08782b0832b0df4848832682d3481c0d89376803300641bf80ce82c7041400240b384a209540594159a9721b9414f40f781ee4e320aad4fb1565052e44a88a322c50416082837d212104f61628afe8257153406740f381e6165a017c6d5005e1bd2088c0c70289041e2369116820b0e0c0658559019d01de2cf807681df191c91140e59246226c1c386852442458a070c5fb01c1033e00d81b70a9e2ea4b1981b701de153c5d480e516762e8c041938d02ea1a6c067854104422eba067c69b0d261aa40678bb523ae22749198571036e153c5d486490a3a02da077c107036d) (ReplayFast.packedGroup 6 0x12488b902100420df451480b102264372010c085000e005c024857900e200840bd817d0ada4472007c085001e1abc019810500da228444591550b9e58a4aab8b3e80670414019854f02c900ce357854f005618fcb0b801d01bd000e04a8085000e074c24e859d0a6214745258579002e01248108003006608cc015829900ee557c6ef961880670364024863f004208ac116817b01be05f4364856d0cee0abc3f8892f085a20b43fb886f052e0a6c03040218c7e012414c963702820b5a001c085000e01241be8e3920421af451480b1000643741a986eb0b4a04cc0dd40178af2001c132815105660adc16c863f060a5a7c44f88512be605241be849d04ca074c13482bd060a0b64044859701e60ac4298804f020615b4691827515bd003e00b8579001e29ec49e8bcf12720414aa880911679003e082800f1392005c06f892f11160552007c00f2aa2005e088938d02ea150426f815c801f2acc0828621029a0442003c007006e0edc1ce86bd07560ec400b80c9004200cc35e810502c6012c3578b3d14f60104007404b820a058ca98860300be0372019c105150a2f3c00286af015637ba010c3ab076e005c1d88007006e0e740108bcf0aaa2fba010c6210c7e041401086810d5e24e413d8b3d14f62f042b382990119005e1d883ab000e00dc1db839d00960164039801702ea03dc6468105004318fc31092e12a621b2459f4017876e00dc1d58579000e012c02c8073073a005c0378bb9004215bc2f44021820a18fc04f86030d5e24f200bc04b03a60ec435e865b002e12dc25d858f03e600844538d6d033a222436a86fa8043196c06283ab00e60ec4310839d02de05c401094ab0306117407893f3191a01ec5d740218066043420c812f004100cea5c80cf073a1af437d868f0d8a015404b9175191a154401995f10055025e04b8285024a18a202ac27f2312041cab28096802f031435e85970c16124c8ff86e70a5e118422e84230216068400b821f00a9016601b83b7000e012c1d8809500b1027e082814b0e5a1f3c1318148812b074c041963302ea16642cd802d030e04e40b54059806e0eac1db800700b201bc4ae8299032a000202cc3ab0af20ec41ce80c5019e01641368551006629f44a081490b9d01b62a78be6809701b402584b709761af40f981928097012c93483ab0a52201c0378621013e0a6433f86af179e051404a8bb6813f3b3431f8073831a2f3a025c49d00d9001e01b83b7073a1af4025863f07560ec40a882d905324fac44f88a310a21d6caf9849d000e01cc06482690326071c18440738756012c31f8151073a0ec416c93eb113e2144af980d1050212ac0674007806e0eac01381d3000d009e0138280800f0eac01b83b7009618fc0a8839d07620b649f5889f10a257cc24e82b7056615e40a4837d0196165c0798531000e03ec032c12b056101462b682b080970eac1324037876e0e74028804b01920ec401b800104e609e402c806500e60a24255823680e7127404f80732af600fa039c63f00e60c8204fc15b0956063a032c09f0c7e019406f93eb113e214418f8664813f08cc1728289050e069c3129295047e1fbc42886650c7a316413040658c7e1894332947b10dd00de1db804b019201441d881670a6a05d40b494c300ca3fcc01b933f0372027c7718fcd01f240da01bc3b70096032402883b102ce05d40b494c300ca3fcc29a8037035e3cd47e680cd11f5019632f80bb02be387201bc05102ce05d408c83b7009603241ce805102ce05d40de8059076205a4a6182931ada3d4c399830f00ca00dc11981a7047d00860bf802082d3031432d83292c3e117cb56915f02d20b4c26f816b826e06f20b3c2990287036c03ac1ad02f9012e0258299009601441db807507620a1c94a87ef10a208dc902823f2c6601c603882a080ef0b9417e82cd047e0934312870908b21a1c3fc8871028501d6025857900a20e7403a8077028318fc1268625028101de31f824d021e4f5c1d882d680eb18fc126862502ea15042268166809701441db8233009601d40be926902f658cc18f818f02d6128c09d407580a206b406d40618c7e4d4c1e883cd00c240f2025c0db073a08cc1d880df27d6227403a804b02c206b40be926902f603dc03b81ca835b15340c7407581be0abc31f837d078a26fc09080fb021e153403a40fb83a605d435181bc80a30edc1ce805101f618fc00e83b101be4fac44d87570362055606f83590196012c40c8161039603dc08840fb85320552028c3b700a205541db8051020a0e7407d800104de09cc13c83b100b206b4357962f0a9e095c153802b03d2079c04141ad923a21c43fc862113aa2dcc1e883cd2b620d0c1a0833d0d5a32d45cc8cbb0c7a198c11c866481f70e7431080c9031a0534015855101f505360ba96330a82006c62f844d0299014631f839d003a06b431f801d0c420d6436593eb055e40f444f889d114621443f0875b0cca0c540d880cb117601441e883cd068608e20d8d3eb11361d5c2e841ad8762037a0d5d637052106a6126862b2bf906960e7833f0399065e0fa833f05ad008e9bb8022803f007c01140898cba02220cac65d1b6903d607a8022808b011401141938cba0a520c8c1ff0045063632e8334831708a4011418990b2008a0c3c65d2cf105a632e884082bb19740fe41578c2a)))) (q (q (ReplayFast.packedGroup 6 0x227c42887cd0602016c094400f803200e400e800f050200960168064801f001caae83ab23960094153800f0d6e056c06f802d2aae1b2c1d1962b02f9010600c80148077151c0be4039803a00d62a98000805f0a34b798290804b003c0f24021856e0acc0a883270291007600e801901c6028c01080a9005e03ac01a827b004a02fc00a82ab06fe159425386410d92475c5cf83a1113e226c4519353103621448b4875b027634d40c2829d01c1009600c801d004200d40408024806b038c054802f01d600b40a2864114960a84953889b22d200d405f96e301b500be01780bf01020a8401ad55d01b6550408e402f805e566c150402f85560dfc32080a3074200bc13d85692cca01f45cf889b1146206c42891690eb634d40c285f10bf6034a017c3a106fe13c42bc802d03a6051422c856f022e4c4c0b0889d0fc200bcaca811c805f0e841bf807d10361b2c023931d091a511a010c019003a038c8fc82a1004203ac8da810901b65504093811d2aba02fa010c021005a05140e9801923f20a8431f801d01c64a9c44d916901b65b8c30080be804b032400e8019001e036a010c27b2c6602840a2401d8032001c05f91f90542036c23580008033031c00c803b0001006e0198000803300040168032800f001c9834015a3f2000400a85530541005600091f9051200b410b854d0541001613382250a8e02a2000c005000247e411b401182ea1d6469c4005800247e400d80050aaa3102002d1f9000200b4a054001800a007c002955d0002005400d8011005a0e8c01240118032001400a8725019205cc1ce91f1260e02b49458010802b005400d40198e4a032405a401580021abc002801900d6005200cc54f000100560028001020a54c4aae8b50800b005400280cf00021c9400c802d003a1aa4364856d0ae21a44601810503160354af8401d802a08c400240198032005401680cf0002007460180e91519007600283b1002a074c067800101ae557a00ac0cf0742001400a86a9003a0fdc01f401d8002033c00e80e50279007601080150d52033c000802f187647a444d8923003a2bfa017c0390009007600283f7185e026c1474015800a0074017856d0ace301461781752c3e084c26f8014805f000400d80cf0d921cac44d891d0aaa2a3a00ec001019e191c00e82c5151d008616280008033021c00040058042037c0678021074200040828005003100962a78b508043033c00080d509c9001600080cf139226dc0748b57169600142b3856d16a600b45a84019923a052c44d922b0099000601081cf004a0df400080cf005e00640bc818e805f00940fd80018002007a012c025031d006600c826b0ac6159c0204025800200641358021039e009406783812c6e05e4321802e804b009400c826b030203040ec4025839a063c01280210716000400c826b039e58dc0bc8127005f191c2b381b503c2001607e86a8800300643928001000a012c012d091019d000601081cf2aae226c8b480190e4a03240128001031d00961c9804e80430064392802501920084aae8084804b55740678021039a03fc0da8127031d008600c82b50d7a09ac17086d9069a063c010870f07ee56dc29e86a9019e006c26784dd09be159c36483a1070201f439587cd10a2227444d88a3246645a43ad918123ea016c2018121006e4f8c19b81b5080a078422f80b900c602cc14188d3029e0812010c03f003300840e7802f0d5200b40ec81d3006a033c364857905c2067c01281cd00320aac1d080552b16078422c80ef113e228c02288510eb64dfc03088550369009601081cf076200bc354802d03b213542b682b5275a353c9c0812d0262086411181b50c86318c20281e1018a196c0f18025092d00d6010955d039d00be0108231039d008617f86cb074600bc354926903b201640e9803503c215bc0109654806b00bc354805907461b2c01a91ce80b3190c32381b5236a0782017c059005a07642b681d305fe0e8c36581e10c8e00bcb2a4059805a07642b696bd006b226c8b4818f252a00d4067405582c205cc1b580ce805f008435484d511461d6c44e87e1113e215c0e783a30d960b840cf81e108b201fc0228161005e01540e681a521a64c7409192ed036a08349aa888510aa08e41e94055913645a40e7818f252a033c1c9800725f500be0e786cb0d5213541d181e100fe058422c889d2466227c40d84030a02122409080af037600bc00381cc805f073caa0818e804322743f0889f1036073c1d186cb0a5200840e682a921a64c741058121005e078422c859719fe144a017c52923ce40340da801b099e066a010c1890a52226c39286bd005e07842cb8021032500be8b491e1039e1164017804f819e4a540c7404b820a0e040c740418d52015c0ec40318062038a01ec10501be0e2c0fb4037807a1b5420184fb016d00160648004805b074c934808304a200b401b96330e1e05d49c681bf037a1a4c353869b0506079c020804f023e11c42cb804b0b31013e17880fa808305d4ac340378e1e020c0ba938d0d261a9c34d8037009e165c02081a0809f020c0169633008204dc025c18701850106005893a806f166c2cc844903420ec4047821d119100ce2ab8198804312dc25d81f2801f0214aae800185320004056928b010a05cc00891f0800702140038a4b03a6025400780170006) (q (ReplayFast.packedGroup 5 0x7c1408053001100768fc82770006007c014828900320ec407f93810516082c4cc8267002e574200cd1f904f6000c00f801d00360a241408029051a09dc35b8d4b0d92134450082670fbe226c01580ff00220062015d1f90512000c148802f0416039c14585a12aaa056a010d1f9014d0076001801f04f6008407f809b049200ac016801d119d00b62a78b1c803b09ec001801f004203fc04d824900561abc09a8323005a00740ac80ec805b0aac1d0952d12461b1c44d8ce5262631da015d1f905120a04014828d0516099c16182ab0d6e168436395ed2ca90086001801f06460084012828105220a34186926923f209ec35b86cb0006007c01482812bf20b0a012c199000100868fc8003003e0c8c1448bef171e2cac4a6839f003a046c0f493490faa1f648bf889114aa34d200ed1f91a060294934802a80330c6c59c828a802f000c05c80170032117cb7c85331a82054c0629672803300fc00bc0030186074c08040138006007a007c2d50d020b7a004c1ab02b5001e01684d722a20a3436b8176800747e400e801900060324016807523f2000c00e818d0072001c007955d0011003e31282990c7e0e84a3d82070702093423587f710de4d5c1e683d12be6022c0a380d90ed900268fc801d0006006401280c8800f006400191f9003a0634064802d03a60024134800f11461d6c44d9169113e21443e685970dda1b9c00982cb00b6001c15e87110341004e001800923f203240e985970dce1bb428e8019003a06340168269001e228c3ad889b22d22274919889f10a21f3426886c909fe016c0038121034213f43888050800f006400191f9003a0634064802d03a60024134800f11461d6c44f88510f9a226c8b4805b0072001c1d18613002e0082003c8a30eb6227c42887cd113645a402d82e305b205cc00381bf007a0e740a4400f8c7e555c0204009a3f2000c064802d003a063431f8019093a003caf9886f22aa555c004801300830b5c95382ce802700648fc801d031a18fc064802d093a57cc437915528f6557415892a70579002624e863f2be621bc8aa955728f600241d583b105b100260e9964704620b640b980070012070408f9586801f000c8fc80c9003a00640168074800700e400c8041001e0d640428013008e555c0018290808f0e841ac80390032011c15f82c102b6014c0a4404786b2000e068800280270e841ac863f003a00649bf804b0026011c18b91cf005a0e8401c801905e60be40be810f0291012e01c8019057e0b040ad805300ba0a2a023c3a10c7e004c18b91cf113e226c45187cd10ae21448b4875b008e48bc02d81ac808f228c3ad889b22d2) (ReplayFast.packedGroup 4 0x4d8c12793d6801f000c010801100360c44009800909e2001c00a85470236038c08e81e906fe1b2c497833f00f24c743ea9367001d004e00d8026802349a4004400b81260dfc0fa4009807e0004019802d01d600440c0800300221af401080070ace1b24016800900161c3c29a803d0b0e036c267802f05ba02fc05183a1006a227444d923322d200dcb658367008600a2008c0030026024c01080070ace00b402080bf074201f407f80111036042443f80a88083004c01ec021005a005c01a889b22d202fc01cc11d252a036a01ac7b5000d00be00180ed09ba53049d7402d806a001a012c0250559005600a80070a8e038c054811d022a5994323833f055226fc35a889d26ce1f6416d81ed01b500ae1588547017d002601f9633001100a605f810901b606a408a40258a8e042200ec61704aa077c03382e68033000c0224017860a005c8fc8048802f47e41324009807e000c0ba9269271a1504349869b02ae5a9437a4007a3f2000c00f80190592002404c80250522014c0ad8289050200a400386cb049a457416187ef2456228cb2a826701fa0a2c0b680008013006c8fc80190d7a000c00f8289050200a413b801d052200acb298267002e002436a80b7063648d2015c003003e0a0444d9169252a056a004d1f9003a0a2c14486430006))) (q (ReplayFast.packedGroup 3 0x68c47440058016002436b827d000a002404c800a800b0084003801700560014b32889b22d200e40038017004200ac0029665113645a42a382d7252a00ea005c02100260e8400d8007001e002c2a380e28017003c008801b0016004c00180070042151c07f8025024e036a007c0210022006c0078013000e07d41129665113645a40a293b50075003e005809b0011002e00180130022006c0048021000e002c07e800f002a151c08e4015800e00842b1885f113645a40188547276a036a007c1f5055a049c0be400b8026004400d800909e200840038311001e07d400582d7032e089464886cb00f24c7432381c919de) (q (ReplayFast.packedGroup 2 0x7c004800b00ae001c125800b0d7a00240028001069a0ad446287d123260bd44a980030a5614b436b813f003a00340078202801b000c296852b027e0644034823d2b660034011400f8006027405e80f48003000c004800b000a015c000801701fa00840a1800f0a9a114c05f96e10211003e15882d7055a) (ReplayFast.packedGroup 0 0x190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34473 : (runProg 6 (evenMask 217) (s34473,get4 s34473 0) p34473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h102 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34473 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7427,(R u1 Z4 1)⟩,⟨(R Z911 u86 86),Z4626,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5654 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2738 117),(R Z6486 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3841,Z7599,(R u68 Z173 68)⟩,⟨(R u87 Z1167 87),(R Z5109 u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1986,Z5739,Z1986,Z1986⟩,⟨(R u57 Z2918 57),Z6751,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R Z7753 u64 64),(R u65 Z422 65)⟩,⟨Z1346,(R Z5357 u102 102),Z1346,Z1346⟩,⟨Z2215,Z5839,Z2215,Z2215⟩,⟨Z3105,Z6940,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z639 79),(R Z4505 u102 102),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1502 32),Z5483,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2459,Z6178,Z2459,Z2459⟩,⟨Z3412,(R Z7162 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7460 u64 64),(R u65 Z25 65)⟩,⟨Z958,Z4665,Z958,Z958⟩,⟨Z1814,(R Z5672 u102 102),Z1814,Z1814⟩,⟨(R u53 Z2755 53),Z6546,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,Z3885,(R Z7650 u116 116),Z228⟩,⟨(R u87 Z1215 87),(R Z5142 u86 86),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2032,(R Z5764 u106 106),Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z6791 u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,Z4346,Z7797,Z493⟩,⟨Z1374,Z5393,Z1374,Z1374⟩,⟨Z2264,Z5871,Z2264,Z2264⟩,⟨(R Z3208 u110 110),(R Z6991 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4530,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1557 32),Z5508,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6262,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7232,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3750,Z7495,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4703,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R Z5692 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),(R Z6618 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4154 u86 86),(R Z7675 u111 111),(R u79 Z322 79)⟩,⟨(R u121 Z1277 121),(R Z5166 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2076,(R Z5788 u106 106),Z2076,Z2076⟩,⟨(R u121 Z2979 121),(R Z6836 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4389,(R (R Z7841 u64 64) u111 111),(R u4 Z557 4)⟩,⟨(R u32 Z1399 32),Z5423,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6022 u116 116),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3298,Z7038,Z3298,Z3298⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4567 u106 106),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨(R u32 Z1612 32),(R Z5542 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,(R Z6346 u64 64),Z2613,Z2613⟩,⟨Z3503,(R Z7263 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R Z7555 u116 116),(R u4 Z154 4)⟩,⟨Z1093,(R Z5080 u86 86),Z1093,Z1093⟩,⟨(R u117 Z1913 117),Z5717,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2880 u64 64),(R (R Z6702 u111 111) u116 116),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4184 u86 86),(R Z7709 u111 111),(R u68 Z366 68)⟩,⟨Z1315,(R Z5192 u86 86),Z1315,Z1315⟩,⟨(R Z2131 u106 106),Z5816,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3039 121),(R Z6872 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z599,(R (R Z4474 u102 102) u106 106),Z599,Z599⟩,⟨Z1464,Z5458,Z1464,Z1464⟩,⟨Z2403,(R Z6090 u111 111),Z2403,Z2403⟩,⟨Z3352,Z7107,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z845 65),Z4596,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5561,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z6412,Z2673,Z2673⟩,⟨Z3575,(R Z7342 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7433 u64 64),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),Z4634,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1788,(R Z5658 u102 102),Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R Z6492 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3868,(R Z7611 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1177 87),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2003,Z5746,Z2003,Z2003⟩,⟨(R u57 Z2928 57),Z6758,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R (R Z7767 u64 64) u111 111),(R u65 Z430 65)⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨Z2224,Z5846,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4509 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1509,Z5488,Z1509,Z1509⟩,⟨(R u46 Z2467 46),Z6202,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3418,Z7182,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7466 u116 116),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4670,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5676 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z6564 u116 116),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4128 u86 86),(R Z7658 u116 116),(R Z254 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5150 u86 86) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2040,(R Z5769 u106 106),Z2040,Z2040⟩,⟨(R u121 Z2945 121),(R Z6805 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z517,Z4361,(R Z7806 u116 116),Z517⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨(R u124 Z2274 124),Z5966,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3233 u64 64),(R Z7015 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4540,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u79 Z1591 79),(R Z5524 u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6294,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,Z7241,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3757,Z7507,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1018 u116 116),Z4708,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u68 Z1862 68),(R Z5698 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),Z6630,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u86 86),(R (R Z7685 u111 111) u116 116),(R u4 Z335 4)⟩,⟨Z1288,(R Z5172 u86 86),Z1288,Z1288⟩,⟨(R Z2080 u102 102),Z5795,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z3011 57),(R Z6847 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4398,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1422,Z5430,Z1422,Z1422⟩,⟨(R u46 Z2350 46),Z6034,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3314 u96 96),Z7071,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4574 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1620 32),(R Z5546 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2635,Z6362,Z2635,Z2635⟩,⟨Z3528,(R Z7275 u111 111),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3805,(R Z7576 u116 116),(R u68 Z161 68)⟩,⟨Z1101,(R Z5087 u86 86),Z1101,Z1101⟩,⟨(R u46 Z1926 46),Z5724,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2894,Z6716,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z373 68),Z4258,Z7718,(R u68 Z373 68)⟩,⟨Z1325,(R Z5328 u102 102),Z1325,Z1325⟩,⟨(R u46 Z2147 46),Z5821,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 Z3085 124),(R Z6900 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4480 u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1472,(R Z5466 u106 106),Z1472,Z1472⟩,⟨Z2409,Z6102,Z2409,Z2409⟩,⟨Z3359,Z7122,Z3359,Z3359⟩⟩,⟨⟨Z864,Z4604,Z864,Z864⟩,⟨Z1712,Z5567,Z1712,Z1712⟩,⟨(R Z2690 u60 60),Z6430,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3589,(R Z7361 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R Z7442 u116 116),(R u1 Z15 1)⟩,⟨(R Z940 u23 23),Z4643,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1796,(R (R Z5663 u102 102) u106 106),Z1796,Z1796⟩,⟨(R u117 Z2747 117),Z6506,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3876,Z7634,(R u65 Z206 65)⟩,⟨(R u87 Z1181 87),(R (R Z5132 u86 86) u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2024 u111 111),(R Z5753 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2932 121),Z6767,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z450,Z4314,(R Z7779 u111 111),Z450⟩,⟨Z1363,(R Z5375 u106 106),Z1363,Z1363⟩,⟨(R Z2236 u111 111),Z5855,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6971,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4514 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨Z2498,(R Z6222 u111 111),Z2498,Z2498⟩,⟨Z3425,(R Z7199 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R Z7472 u116 116),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4678,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z5681 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2763 53),Z6578,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4136 u86 86),(R Z7664 u111 111),(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1253 57),(R (R Z5155 u86 86) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2052,(R Z5775 u106 106),Z2052,Z2052⟩,⟨(R u57 Z2953 57),Z6823,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4368,(R Z7820 u111 111),(R u79 Z531 79)⟩,⟨Z1388,Z5407,Z1388,Z1388⟩,⟨(R u124 Z2287 124),Z5982,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3258 u111 111),(R Z7024 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z739 79),Z4552,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),(R Z5528 u102 102),(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2576,Z6310,Z2576,Z2576⟩,⟨Z3489,Z7250,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R Z7520 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4720,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u53 Z1877 53),(R Z5704 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2843 117),(R Z6650 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4166 u86 86),(R Z7696 u64 64),(R u4 Z345 4)⟩,⟨Z1302,(R Z5177 u86 86),Z1302,Z1302⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3015 57),Z6857,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4413,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1430 124),(R Z5446 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2356 46),Z6050,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3323,(R Z7080 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4583 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5551,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2660 u116 116),Z6382,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3547,(R (R Z7291 u64 64) u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3827,Z7582,(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),(R Z5096 u86 86),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u46 Z1938 46),Z5730,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨Z2901,Z6725,Z2901,Z2901⟩⟩,⟨⟨Z384,Z4270,(R (R Z7731 u64 64) u111 111),Z384⟩,⟨Z1331,Z5334,Z1331,Z1331⟩,⟨Z2189,Z5827,Z2189,Z2189⟩,⟨(R u124 Z3094 124),Z6910,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4484 u102 102),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1487,(R Z5471 u106 106),Z1487,Z1487⟩,⟨Z2418,Z6126,Z2418,Z2418⟩,⟨Z3376,Z7137,Z3376,Z3376⟩⟩,⟨⟨Z887,Z4615,Z887,Z887⟩,⟨Z1734,Z5573,Z1734,Z1734⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3595,(R Z7386 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7450 u111 111),(R u65 Z20 65)⟩,⟨(R u87 Z948 87),Z4650,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1803,(R (R Z5667 u102 102) u106 106),Z1803,Z1803⟩,⟨(R u117 Z2751 117),(R Z6530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3881,(R Z7642 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1197 32),(R (R Z5137 u86 86) u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2028 u111 111),(R Z5760 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),Z6781,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z464,(R Z4330 u106 106),(R Z7790 u64 64),Z464⟩,⟨Z1369,(R Z5381 u106 106),Z1369,Z1369⟩,⟨(R Z2240 u111 111),Z5862,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3199,(R Z6981 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z695 78),Z4522,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),Z5501,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2503 u110 110) u111 111),Z6238,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3441,Z7218,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R Z7478 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R Z5687 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6600 u64 64),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4148 u86 86),(R Z7670 u111 111),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 Z1270 121),(R Z5159 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2064,(R Z5781 u106 106),Z2064,Z2064⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6828 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4381 u106 106),(R (R Z7830 u111 111) u116 116),(R u4 Z548 4)⟩,⟨Z1392,Z5417,Z1392,Z1392⟩,⟨Z2321,Z6002,Z2321,Z2321⟩,⟨(R Z3263 u111 111),(R Z7030 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4560 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u32 Z1607 32),Z5534,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2607 u116 116),Z6326,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3496,(R Z7256 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3793,(R Z7538 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4732,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z5710 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6666 u116 116),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4174 u86 86),(R Z7702 u111 111),(R u4 Z352 4)⟩,⟨Z1311,(R Z5182 u86 86),Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z5807,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6863,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4418,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z5450 u102 102),Z1447,Z1447⟩,⟨(R u46 Z2365 46),Z6070,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R Z4587 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5557,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6400 u64 64),Z2665,Z2665⟩,⟨Z3566,(R Z7330 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,Z7588,(R u68 Z169 68)⟩,⟨(R u87 Z1163 87),(R (R Z5103 u86 86) u102 102),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1979,Z5734,Z1979,Z1979⟩,⟨(R Z2908 u116 116),Z6733,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4278,(R Z7740 u64 64),(R u1 Z398 1)⟩,⟨Z1338,(R (R Z5353 u102 102) u106 106),Z1338,Z1338⟩,⟨Z2207,Z5833,Z2207,Z2207⟩,⟨(R u124 Z3101 124),(R Z6916 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4488 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,Z5479,Z1498,Z1498⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3384,(R Z7150 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z892,Z4621,Z892,Z892⟩,⟨(R (R Z1760 u102 102) u106 106),Z5582,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2732 53),Z6466,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3615,Z7423,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z7428,(R u1 Z5 1)⟩,⟨(R Z913 u86 86),Z4628,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1765,(R Z5655 u102 102),Z1765,Z1765⟩,⟨(R u117 Z2739 117),(R Z6489 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3854,(R Z7602 u111 111),(R u68 Z174 68)⟩,⟨(R u87 Z1172 87),(R Z5113 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1995,Z5742,Z1995,Z1995⟩,⟨(R u57 Z2920 57),Z6752,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4294,(R Z7758 u64 64),(R u65 Z424 65)⟩,⟨Z1347,(R Z5359 u102 102),Z1347,Z1347⟩,⟨Z2217,Z5842,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6943 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4506 u102 102),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1504 32),Z5484,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2461,Z6186,Z2461,Z2461⟩,⟨Z3413,(R (R Z7170 u111 111) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7461,(R u65 Z26 65)⟩,⟨(R u87 Z961 87),Z4666,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1815,(R Z5673 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2756 53),Z6550,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3886,(R Z7651 u64 64),(R Z249 u14 14)⟩,⟨(R u87 Z1218 87),(R Z5146 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2033,(R Z5766 u106 106),Z2033,Z2033⟩,⟨(R u121 Z2942 121),(R Z6792 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z503,Z4350,(R Z7801 u116 116),Z503⟩,⟨Z1375,Z5395,Z1375,Z1375⟩,⟨(R Z2266 u60 60),Z5954,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3209 u110 110),(R Z7000 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4534,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1560 32),(R Z5521 u102 102),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6270,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,(R Z7235 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3753,Z7501,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4704,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z5694 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z6622 u116 116),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4156 u86 86),(R Z7676 u116 116),(R u87 Z323 87)⟩,⟨(R u121 Z1279 121),(R Z5168 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u102 102),Z5789,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2981 121),(R Z6837 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4390,(R (R Z7846 u111 111) u116 116),(R u4 Z560 4)⟩,⟨(R u32 Z1400 32),Z5424,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2346 u110 110),(R Z6026 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3301 124),Z7042,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4568 u106 106),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u32 Z1614 32),(R Z5543 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2622,Z6350,Z2622,Z2622⟩,⟨Z3505,(R Z7264 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3800,(R Z7556 u64 64),(R u4 Z156 4)⟩,⟨Z1097,(R Z5081 u86 86),Z1097,Z1097⟩,⟨(R u117 Z1914 117),Z5718,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2881 u64 64),(R (R Z6710 u64 64) u116 116),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4186 u86 86),(R Z7710 u116 116),(R u68 Z367 68)⟩,⟨Z1317,Z5322,Z1317,Z1317⟩,⟨(R u46 Z2141 46),Z5817,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3040 121),(R Z6873 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z618,(R (R Z4475 u102 102) u106 106),Z618,Z618⟩,⟨Z1469,Z5462,Z1469,Z1469⟩,⟨Z2404,(R Z6094 u116 116),Z2404,Z2404⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),Z4598,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z5562,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6418,Z2678,Z2678⟩,⟨Z3581,(R Z7350 u111 111),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7434,(R u1 Z12 1)⟩,⟨Z917,Z4636,Z917,Z917⟩,⟨Z1789,(R Z5659 u102 102),Z1789,Z1789⟩,⟨(R u117 Z2743 117),Z6494,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3873,(R Z7620 u111 111),(R u1 Z182 1)⟩,⟨(R u87 Z1178 87),(R (R Z5129 u86 86) u102 102),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2004,Z5748,Z2004,Z2004⟩,⟨(R u57 Z2929 57),(R Z6761 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4308,(R (R Z7768 u64 64) u116 116),(R u65 Z431 65)⟩,⟨Z1358,Z5369,Z1358,Z1358⟩,⟨Z2225,Z5848,Z2225,Z2225⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6964,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4510 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1511 32),Z5489,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 Z2469 46),Z6206,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3420,Z7190,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7467 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4672,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5678 u102 102),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2760 53),(R Z6566 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4130 u86 86),(R Z7659 u64 64),(R u78 Z256 78)⟩,⟨(R u57 Z1242 57),(R (R Z5151 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R Z5770 u106 106),Z2044,Z2044⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨(R Z518 u15 15),Z4362,(R Z7807 u64 64),(R Z518 u15 15)⟩,⟨Z1384,Z5402,Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z5970,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3234 u64 64),Z7016,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),Z4546,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5525 u102 102),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6298,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3477,Z7242,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R Z7510 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R Z1865 u116 116),(R Z5700 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2834 117),Z6634,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4163 u86 86),(R (R Z7686 u64 64) u111 111),(R u4 Z339 4)⟩,⟨Z1290,(R Z5173 u86 86),Z1290,Z1290⟩,⟨Z2081,Z5796,Z2081,Z2081⟩,⟨(R u57 Z3012 57),Z6848,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4402,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1423,(R Z5443 u102 102),Z1423,Z1423⟩,⟨(R u46 Z2351 46),Z6038,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3317,Z7075,Z3317,Z3317⟩⟩,⟨⟨(R u32 Z778 32),(R Z4576 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1623 32),(R Z5547 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2639,Z6370,Z2639,Z2639⟩,⟨Z3530,(R Z7280 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,(R Z7577 u64 64),(R u68 Z162 68)⟩,⟨Z1102,(R (R Z5090 u86 86) u102 102),Z1102,Z1102⟩,⟨Z1928,Z5725,Z1928,Z1928⟩,⟨Z2895,Z6718,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),Z4260,(R Z7720 u111 111),(R u68 Z377 68)⟩,⟨Z1326,(R Z5330 u106 106),Z1326,Z1326⟩,⟨(R u46 Z2149 46),Z5822,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 Z3088 124),Z6904,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4481 u102 102),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,(R Z5467 u106 106),Z1473,Z1473⟩,⟨Z2412,Z6110,Z2412,Z2412⟩,⟨Z3372,(R Z7125 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z875,Z4606,Z875,Z875⟩,⟨Z1720,Z5568,Z1720,Z1720⟩,⟨(R Z2691 u60 60),(R Z6442 u116 116),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3591,(R Z7369 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R Z7443 u64 64),(R u1 Z16 1)⟩,⟨Z941,Z4644,Z941,Z941⟩,⟨Z1797,(R (R Z5664 u102 102) u106 106),Z1797,Z1797⟩,⟨(R u117 Z2748 117),Z6510,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3877,Z7637,(R u65 Z207 65)⟩,⟨Z1182,(R (R Z5133 u86 86) u102 102),Z1182,Z1182⟩,⟨(R Z2025 u111 111),(R Z5754 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2933 121),Z6768,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z456,Z4316,(R Z7781 u64 64),Z456⟩,⟨Z1364,(R Z5376 u106 106),Z1364,Z1364⟩,⟨(R Z2237 u111 111),Z5856,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,Z6976,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z689 78),(R Z4516 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1532 78),Z5495,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,(R Z6226 u116 116),Z2499,Z2499⟩,⟨Z3427,(R Z7200 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,Z7474,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5683 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2780 117),(R Z6590 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4142 u86 86) u102 102),(R Z7665 u116 116),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5156 u86 86) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2053,(R Z5777 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2954 57),Z6824,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4374 u102 102),(R Z7821 u116 116),(R u79 Z532 79)⟩,⟨Z1389,Z5411,Z1389,Z1389⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3259,(R Z7025 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z742 79),(R Z4554 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u87 Z1597 87),(R Z5530 u102 102),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2581,Z6314,Z2581,Z2581⟩,⟨Z3491,Z7252,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,Z7526,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4729,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u53 Z1879 53),(R Z5707 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2844 117),(R Z6652 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4167 u86 86),Z7697,(R u4 Z346 4)⟩,⟨Z1305,(R Z5178 u86 86),Z1305,Z1305⟩,⟨(R u57 Z2089 57),Z5801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6860 u111 111),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4414,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),(R Z5447 u102 102),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2359 46),Z6054,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3325,Z7083,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4584 u106 106),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5552,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6390 u111 111),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R Z7585 u111 111),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),(R Z5097 u86 86),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u46 Z1939 46),Z5731,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2905,(R Z6728 u111 111),Z2905,Z2905⟩⟩,⟨⟨Z387,(R Z4274 u106 106),Z7733,Z387⟩,⟨Z1335,Z5338,Z1335,Z1335⟩,⟨Z2194,Z5828,Z2194,Z2194⟩,⟨(R u124 Z3097 124),Z6911,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4485 u102 102),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1495,(R Z5472 u106 106),Z1495,Z1495⟩,⟨(R Z2423 u15 15),Z6130,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3378,(R Z7143 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z888,Z4616,Z888,Z888⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨(R u53 Z2726 53),Z6454,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3596,(R Z7387 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7452 u64 64),(R u65 Z21 65)⟩,⟨(R u87 Z950 87),Z4652,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1805,(R (R Z5668 u102 102) u106 106),Z1805,Z1805⟩,⟨(R u117 Z2752 117),Z6534,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3882,Z7643,(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R (R Z5138 u86 86) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2029 u111 111),(R Z5761 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),Z6785,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4334,(R (R Z7794 u111 111) u116 116),(R Z466 u14 14)⟩,⟨Z1370,Z5389,Z1370,Z1370⟩,⟨(R Z2241 u111 111),Z5864,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3205 u110 110),Z6985,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z699 78),Z4524,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5502,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2504 u110 110) u111 111),Z6246,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3443,Z7220,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R Z7482 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4694,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R Z5688 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z6602,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4149 u86 86) u106 106),(R Z7671 u116 116),(R u79 Z316 79)⟩,⟨(R u121 Z1271 121),(R Z5163 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2065,(R Z5782 u106 106),Z2065,Z2065⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6831,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4382 u106 106),(R (R Z7831 u64 64) u111 111),(R u4 Z551 4)⟩,⟨Z1393,(R Z5419 u102 102),Z1393,Z1393⟩,⟨Z2339,Z6006,Z2339,Z2339⟩,⟨(R u124 Z3291 124),(R (R Z7034 u111 111) u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4562 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1608 32),Z5535,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2608 u116 116),Z6330,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3498,Z7258,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3794,Z7541,(R u4 Z147 4)⟩,⟨Z1087,(R Z5074 u86 86),Z1087,Z1087⟩,⟨(R u53 Z1887 53),(R Z5713 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6670 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4181 u86 86),(R Z7703 u116 116),(R u4 Z353 4)⟩,⟨Z1312,(R Z5185 u86 86),Z1312,Z1312⟩,⟨(R u121 Z2125 121),Z5809,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3036 121),(R Z6866 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,(R Z5452 u102 102),Z1450,Z1450⟩,⟨(R u46 (R Z2371 u14 14) 46),Z6074,(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨Z3339,Z7090,Z3339,Z3339⟩⟩,⟨⟨Z833,(R Z4588 u106 106),Z833,Z833⟩,⟨(R u65 Z1689 65),Z5558,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6402,Z2667,Z2667⟩,⟨Z3568,Z7334,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R Z7595 u116 116),(R u68 Z170 68)⟩,⟨(R u87 Z1164 87),(R (R Z5105 u86 86) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1982,Z5736,Z1982,Z1982⟩,⟨(R Z2910 u116 116),Z6734,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4286,(R Z7747 u64 64),(R u65 Z415 65)⟩,⟨Z1339,(R Z5354 u102 102),Z1339,Z1339⟩,⟨Z2210,Z5834,Z2210,Z2210⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6931 u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4490 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,Z5480,Z1499,Z1499⟩,⟨(R u46 Z2455 46),(R Z6162 u116 116),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3385,(R Z7151 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z894,Z4622,Z894,Z894⟩,⟨(R Z1761 u102 102),Z5583,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3616,Z7424,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7431 u111 111),(R u1 Z7 1)⟩,⟨Z914,Z4630,Z914,Z914⟩,⟨Z1782,(R Z5656 u102 102),Z1782,Z1782⟩,⟨(R u117 Z2740 117),(R Z6490 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,Z3861,(R Z7604 u64 64),Z175⟩,⟨(R u87 Z1174 87),(R Z5114 u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1998,Z5743,Z1998,Z1998⟩,⟨(R u57 Z2922 57),Z6756,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4296,(R Z7760 u111 111),(R u65 Z427 65)⟩,⟨Z1348,(R Z5361 u102 102),Z1348,Z1348⟩,⟨Z2219,Z5843,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6944 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4507 u102 102),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1505,Z5486,Z1505,Z1505⟩,⟨Z2463,Z6190,Z2463,Z2463⟩,⟨Z3415,(R (R Z7171 u64 64) u111 111),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,Z7462,(R u65 Z27 65)⟩,⟨Z967,Z4667,Z967,Z967⟩,⟨Z1816,(R Z5674 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2757 53),(R Z6558 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z3935 u106 106),Z7654,(R Z250 u14 14)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5148 u86 86) u106 106),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2034,(R Z5767 u106 106),Z2034,Z2034⟩,⟨(R u121 Z2943 121),Z6800,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4352,(R Z7802 u64 64),(R Z514 u15 15)⟩,⟨Z1377,Z5396,Z1377,Z1377⟩,⟨(R Z2267 u60 60),Z5958,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3211,(R Z7008 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4536,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1566,(R (R Z5522 u102 102) u106 106),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6274,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z7237 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3754,Z7503,Z88⟩,⟨(R u68 Z1010 68),Z4706,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5696 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z6626 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4158 u86 86),(R Z7677 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u121 Z1280 121),(R Z5170 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u102 102),Z5790,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2999,Z6839,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z561 4),Z4392,(R (R Z7847 u64 64) u111 111),(R u4 Z561 4)⟩,⟨(R u32 Z1406 32),Z5425,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2347 u111 111),(R Z6028 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3302 124),Z7047,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4570 u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u32 Z1617 32),(R Z5544 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z6354,Z2623,Z2623⟩,⟨Z3506,Z7266,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3801,(R Z7558 u111 111),(R u4 Z158 4)⟩,⟨Z1098,(R Z5082 u86 86),Z1098,Z1098⟩,⟨(R u117 Z1917 117),Z5721,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2883 u64 64),(R (R Z6712 u64 64) u116 116),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4188 u86 86),Z7712,(R u68 Z371 68)⟩,⟨Z1320,Z5325,Z1320,Z1320⟩,⟨(R u46 Z2143 46),Z5818,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3041 121),(R (R Z6881 u111 111) u116 116),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z619,(R (R Z4476 u102 102) u106 106),Z619,Z619⟩,⟨Z1470,Z5463,Z1470,Z1470⟩,⟨Z2406,(R Z6098 u64 64),Z2406,Z2406⟩,⟨Z3355,(R Z7115 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z854 65),Z4600,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z5564,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,Z6422,Z2679,Z2679⟩,⟨Z3583,Z7355,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,Z7435,(R u1 Z13 1)⟩,⟨Z926,Z4641,Z926,Z926⟩,⟨Z1790,(R Z5661 u102 102),Z1790,Z1790⟩,⟨(R u117 Z2744 117),Z6498,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3874,(R (R Z7631 u64 64) u111 111),(R u1 Z186 1)⟩,⟨(R u87 Z1179 87),(R (R Z5130 u86 86) u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2009,Z5749,Z2009,Z2009⟩,⟨(R u121 Z2930 121),(R Z6762 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z436,Z4310,(R Z7775 u64 64),Z436⟩,⟨Z1359,Z5372,Z1359,Z1359⟩,⟨Z2230,Z5849,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6968 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4511 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1513 32),Z5492,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2472,Z6210,Z2472,Z2472⟩,⟨Z3422,Z7191,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,Z7468,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4674,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5679 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2761 53),(R Z6568 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R Z4132 u86 86),Z7660,(R (R Z277 u86 86) u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z5152 u86 86) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2046,(R Z5772 u106 106),Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z6818,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4364,(R Z7809 u111 111),(R u79 Z525 79)⟩,⟨Z1386,Z5403,Z1386,Z1386⟩,⟨(R u124 Z2278 124),Z5974,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3235 u64 64),(R Z7020 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4548,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u87 Z1594 87),(R Z5526 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,⟨Z3481,(R Z7245 u111 111),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,(R Z7511 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),Z4716,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,(R Z5701 u102 102),Z1871,Z1871⟩,⟨(R u117 Z2835 117),(R Z6642 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4164 u86 86),(R (R Z7687 u64 64) u116 116),(R u4 Z340 4)⟩,⟨Z1299,(R Z5174 u86 86),Z1299,Z1299⟩,⟨(R Z2082 u102 102),Z5797,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z3013 57),(R Z6853 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4404,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1424 124),(R (R Z5444 u102 102) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2353 46),Z6042,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3318,Z7076,Z3318,Z3318⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4581 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5549 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2658,Z6374,Z2658,Z2658⟩,⟨Z3531,(R Z7282 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,Z7578,(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),(R (R Z5092 u86 86) u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u46 Z1935 46),Z5727,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2899,Z6719,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z378 68),(R Z4266 u102 102),(R Z7721 u116 116),(R u68 Z378 68)⟩,⟨Z1328,Z5332,Z1328,Z1328⟩,⟨Z2151,Z5824,Z2151,Z2151⟩,⟨(R u124 Z3090 124),Z6905,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4482 u102 102),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1474,(R Z5468 u106 106),Z1474,Z1474⟩,⟨Z2413,Z6114,Z2413,Z2413⟩,⟨Z3373,(R Z7126 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z882,Z4608,Z882,Z882⟩,⟨Z1726,Z5570,Z1726,Z1726⟩,⟨(R Z2692 u60 60),(R Z6446 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3593,Z7371,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,Z7444,(R u1 Z17 1)⟩,⟨(R Z942 u23 23),Z4646,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1799,(R (R Z5665 u102 102) u106 106),Z1799,Z1799⟩,⟨(R u117 Z2749 117),(R Z6522 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3879,(R Z7640 u111 111),(R u65 Z208 65)⟩,⟨(R u32 Z1193 32),(R (R Z5134 u86 86) u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2026,(R Z5757 u106 106),Z2026,Z2026⟩,⟨(R u121 Z2934 121),(R Z6776 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4322 u102 102),(R Z7784 u111 111),(R Z461 u14 14)⟩,⟨Z1367,(R Z5378 u106 106),Z1367,Z1367⟩,⟨(R Z2238 u111 111),Z5858,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3180 u64 64),(R Z6979 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4518,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1533,Z5497,Z1533,Z1533⟩,⟨Z2500,(R Z6230 u64 64),Z2500,Z2500⟩,⟨Z3428,Z7209,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R Z7476 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4690,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R Z5685 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),(R Z6594 u116 116),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4144 u86 86) u102 102),(R Z7666 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1265 121),(R Z5157 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,(R Z5778 u106 106),Z2055,Z2055⟩,⟨(R u57 Z2955 57),(R Z6826 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4376 u102 102),(R Z7822 u64 64),(R u79 Z538 79)⟩,⟨Z1390,Z5413,Z1390,Z1390⟩,⟨Z2295,Z5994,Z2295,Z2295⟩,⟨(R Z3260 u111 111),(R Z7026 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4556 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1598 79),(R Z5531 u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2582,Z6318,Z2582,Z2582⟩,⟨Z3493,(R Z7254 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,(R Z7530 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4730,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u53 Z1881 53),(R Z5708 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6654,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4168 u86 86),Z7698,(R u4 Z347 4)⟩,⟨Z1309,(R Z5179 u86 86),Z1309,Z1309⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6861 u116 116),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4415,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),(R Z5448 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2360 46),Z6058,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z799 78),(R Z4585 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5553,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2662 u116 116),(R Z6394 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3563,Z7301,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R Z7586 u116 116),(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),(R Z5100 u86 86),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u46 Z1942 46),Z5732,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2906 u116 116),(R Z6729 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),Z7735,(R u1 Z389 1)⟩,⟨Z1336,Z5339,Z1336,Z1336⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z6914 u111 111),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4486 u102 102),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1496,Z5475,Z1496,Z1496⟩,⟨(R Z2425 u15 15),Z6138,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3380,(R Z7144 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z889,Z4618,Z889,Z889⟩,⟨Z1736,Z5576,Z1736,Z1736⟩,⟨(R u53 Z2728 53),Z6458,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3613,Z7399,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7455,(R u65 Z23 65)⟩,⟨(R u87 Z954 87),Z4656,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1808,(R (R Z5670 u102 102) u106 106),Z1808,Z1808⟩,⟨Z2753,Z6538,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),Z3883,Z7644,(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),(R Z5140 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,(R Z5762 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2938 121),Z6787,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4338,(R (R Z7795 u64 64) u111 111),(R u78 Z472 78)⟩,⟨Z1372,Z5390,Z1372,Z1372⟩,⟨Z2242,Z5865,Z2242,Z2242⟩,⟨Z3206,Z6986,Z3206,Z3206⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4526,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨(R Z2506 u110 110),Z6250,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3445,Z7221,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R (R Z7486 u111 111) u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4696,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R Z5689 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z6606,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4150 u86 86) u106 106),(R Z7672 u64 64),(R u87 Z317 87)⟩,⟨(R u121 Z1274 121),(R Z5164 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2066,(R Z5784 u106 106),Z2066,Z2066⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6832,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4383 u106 106),(R Z7834 u111 111),(R u4 Z554 4)⟩,⟨Z1394,(R Z5421 u106 106),Z1394,Z1394⟩,⟨(R (R Z2342 u110 110) u111 111),Z6010,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u124 Z3295 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4564 u106 106),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u32 Z1609 32),Z5538,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2610 u116 116),(R Z6338 u111 111),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R Z7545 u64 64),(R u4 Z152 4)⟩,⟨Z1088,(R (R Z5076 u86 86) u102 102),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5715 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2859,(R Z6678 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),(R Z4182 u86 86),(R Z7704 u64 64),(R u68 Z361 68)⟩,⟨Z1313,(R Z5186 u86 86),Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z5810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3037 121),(R Z6868 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4470 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1455,(R Z5453 u102 102),Z1455,Z1455⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6078,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3341,(R Z7093 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),Z4590,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z5559,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6406,Z2669,Z2669⟩,⟨Z3570,Z7337,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R Z7596 u64 64),(R u68 Z171 68)⟩,⟨(R u87 Z1165 87),(R Z5107 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R Z2911 u116 116),Z6740,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4288,Z7749,(R u65 Z418 65)⟩,⟨Z1340,(R Z5355 u102 102),Z1340,Z1340⟩,⟨Z2212,Z5837,Z2212,Z2212⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6934,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4494 u102 102),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1500,Z5481,Z1500,Z1500⟩,⟨(R u46 Z2456 46),(R Z6166 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3386,(R Z7160 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z899,Z4623,Z899,Z899⟩,⟨(R Z1762 u106 106),Z5586,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3617,Z7425,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7432 u116 116),(R u1 Z9 1)⟩,⟨(R Z915 u86 86),Z4632,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1787,(R Z5657 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R Z6491 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,Z7606,(R u1 Z176 1)⟩,⟨(R u87 Z1176 87),(R (R Z5127 u86 86) u102 102),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2001,Z5745,Z2001,Z2001⟩,⟨(R u57 Z2927 57),Z6757,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4298,(R Z7762 u64 64),(R u65 Z428 65)⟩,⟨Z1349,(R Z5362 u102 102),Z1349,Z1349⟩,⟨Z2223,Z5845,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6945 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4508 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1507,Z5487,Z1507,Z1507⟩,⟨(R u46 Z2465 46),Z6194,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3417,(R (R Z7172 u64 64) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7465 u111 111),(R u65 Z28 65)⟩,⟨Z970,Z4668,Z970,Z970⟩,⟨Z1817,(R Z5675 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2758 53),(R Z6562 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4126 u86 86),(R Z7657 u111 111),(R Z253 u14 14)⟩,⟨Z1235,(R (R Z5149 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2038,(R Z5768 u106 106),Z2038,Z2038⟩,⟨(R u121 Z2944 121),Z6801,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4354,(R Z7805 u111 111),(R Z515 u15 15)⟩,⟨Z1378,Z5399,Z1378,Z1378⟩,⟨(R Z2268 u60 60),Z5962,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3232 u64 64),Z7010,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4538,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u87 Z1590 87),(R Z5523 u102 102),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6286 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7238,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3756,Z7504,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4707,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z5697 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2820 53),(R Z6628 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z4160 u86 86),(R Z7681 u64 64),Z334⟩,⟨Z1282,(R Z5171 u86 86),Z1282,Z1282⟩,⟨(R Z2079 u102 102),Z5792,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z3010 57),Z6843,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4396,(R (R (R Z7852 u64 64) u111 111) u116 116),(R u4 Z563 4)⟩,⟨(R Z1418 u60 60),Z5429,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2349 46),Z6030,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3307 124),Z7070,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z758,(R Z4572 u106 106),Z758,Z758⟩,⟨(R u32 Z1618 32),(R Z5545 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2634,Z6358,Z2634,Z2634⟩,⟨Z3527,Z7272,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,Z7567,(R u68 Z160 68)⟩,⟨Z1100,(R Z5086 u86 86),Z1100,Z1100⟩,⟨(R Z1919 u102 102),Z5723,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2893,Z6714,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z372 68),Z4254,(R Z7715 u111 111),(R u68 Z372 68)⟩,⟨Z1322,Z5326,Z1322,Z1322⟩,⟨Z2145,Z5819,Z2145,Z2145⟩,⟨(R u124 Z3084 124),Z6886,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4478 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1471,(R Z5465 u106 106),Z1471,Z1471⟩,⟨Z2407,(R Z6100 u64 64),Z2407,Z2407⟩,⟨Z3357,(R Z7117 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z859,Z4602,Z859,Z859⟩,⟨Z1706,Z5565,Z1706,Z1706⟩,⟨Z2689,Z6426,Z2689,Z2689⟩,⟨Z3586,(R Z7359 u111 111),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,Z7438,(R u1 Z14 1)⟩,⟨(R Z938 u23 23),Z4642,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1794,(R Z5662 u102 102),Z1794,Z1794⟩,⟨(R u117 Z2745 117),Z6502,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3875,Z7633,(R u65 Z202 65)⟩,⟨(R u87 Z1180 87),(R (R Z5131 u86 86) u102 102),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2010,Z5752,Z2010,Z2010⟩,⟨(R u121 Z2931 121),Z6766,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z440,Z4312,Z7776,Z440⟩,⟨Z1361,(R Z5374 u106 106),Z1361,Z1361⟩,⟨Z2235,Z5852,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4512 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1515 32),Z5493,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2497,Z6214,Z2497,Z2497⟩,⟨Z3424,Z7196,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7471 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4676,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R Z5680 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2762 53),Z6570,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,(R Z4134 u86 86),Z7661,Z281⟩,⟨(R u57 Z1248 57),(R (R Z5153 u86 86) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2050,(R Z5773 u106 106),Z2050,Z2050⟩,⟨(R u57 Z2952 57),Z6821,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4366,(R (R Z7817 u64 64) u116 116),(R u79 Z526 79)⟩,⟨Z1387,Z5406,Z1387,Z1387⟩,⟨(R u124 Z2285 124),Z5978,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3237,(R Z7021 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z737 79),Z4550,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u79 Z1595 79),(R Z5527 u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2575,Z6306,Z2575,Z2575⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,Z7514,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1043 53),Z4718,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),(R Z5703 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6646 u116 116),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4165 u86 86),Z7688,(R u4 Z341 4)⟩,⟨Z1300,(R Z5176 u86 86),Z1300,Z1300⟩,⟨Z2083,Z5798,Z2083,Z2083⟩,⟨(R u57 Z3014 57),(R Z6855 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4406,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1429 124),(R Z5445 u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2354 46),Z6046,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3321,(R Z7079 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4582 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5550 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2659,Z6378,Z2659,Z2659⟩,⟨Z3534,(R (R Z7290 u111 111) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3826,Z7581,(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),(R Z5094 u86 86),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1937,Z5728,Z1937,Z1937⟩,⟨Z2900,Z6724,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z379 68),(R Z4267 u102 102),(R (R Z7730 u111 111) u116 116),(R u68 Z379 68)⟩,⟨Z1330,Z5333,Z1330,Z1330⟩,⟨(R u46 Z2154 46),Z5826,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3091 124),Z6909,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4483 u102 102),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1476,(R Z5469 u106 106),Z1476,Z1476⟩,⟨Z2415,Z6122,Z2415,Z2415⟩,⟨Z3375,(R Z7136 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z885,Z4614,Z885,Z885⟩,⟨Z1729,Z5571,Z1729,Z1729⟩,⟨(R u53 Z2721 53),(R Z6448 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3594,(R Z7385 u111 111),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,Z7448,(R u1 Z18 1)⟩,⟨(R u87 Z944 87),Z4648,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1802,(R (R Z5666 u102 102) u106 106),Z1802,Z1802⟩,⟨(R u117 Z2750 117),(R Z6526 u116 116),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R Z7641 u116 116),(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),(R (R Z5136 u86 86) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2027 u111 111),(R Z5759 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6777 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4326,(R Z7786 u64 64),(R Z462 u14 14)⟩,⟨Z1368,(R Z5380 u106 106),Z1368,Z1368⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨Z3197,(R Z6980 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z692 78),Z4520,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1536 78),Z5498,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6234,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3430,Z7217,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3732,(R Z7477 u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4691,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R Z5686 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2784 117),(R Z6597 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4146 u86 86),Z7667,(R (R Z307 u15 15) u23 23)⟩,⟨(R u121 Z1268 121),(R Z5158 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2061,(R Z5779 u106 106),Z2061,Z2061⟩,⟨(R u57 Z2956 57),(R Z6827 u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z543,Z4380,(R Z7824 u111 111),Z543⟩,⟨Z1391,Z5414,Z1391,Z1391⟩,⟨(R u46 Z2299 46),Z5998,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3261 u111 111),(R Z7028 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4558 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),(R Z5532 u106 106),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2585,Z6322,Z2585,Z2585⟩,⟨Z3495,(R Z7255 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3789,(R Z7537 u116 116),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),Z4731,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1883 53),(R Z5709 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2846 117),(R Z6662 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4170 u86 86),Z7699,(R u4 Z351 4)⟩,⟨Z1310,(R Z5181 u86 86),Z1310,Z1310⟩,⟨(R u121 Z2121 121),Z5806,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6862 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4416,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z5449 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2362 46),Z6062,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3331,Z7087,Z3331,Z3331⟩⟩,⟨⟨Z811,(R Z4586 u106 106),Z811,Z811⟩,⟨Z1659,Z5555,Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z6398 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3564,(R Z7305 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,(R Z7587 u64 64),(R u68 Z168 68)⟩,⟨(R u87 Z1162 87),(R Z5101 u86 86),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1977,Z5733,Z1977,Z1977⟩,⟨(R Z2907 u116 116),(R Z6730 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4276 u106 106),Z7736,(R u1 Z392 1)⟩,⟨Z1337,(R Z5352 u102 102),Z1337,Z1337⟩,⟨Z2198,Z5831,Z2198,Z2198⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z6915 u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4487 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,Z5476,Z1497,Z1497⟩,⟨(R Z2426 u15 15),Z6146,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3382,Z7146,Z3382,Z3382⟩⟩,⟨⟨Z890,Z4620,Z890,Z890⟩,⟨Z1738,Z5579,Z1738,Z1738⟩,⟨(R u53 Z2729 53),Z6462,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3614,(R Z7410 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7459 u116 116),(R u65 Z24 65)⟩,⟨(R u87 Z956 87),Z4660,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1813,(R (R Z5671 u102 102) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2754 53),Z6544,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,Z3884,Z7647,Z225⟩,⟨(R Z1205 u23 23),(R Z5141 u86 86),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2031,(R Z5763 u106 106),Z2031,Z2031⟩,⟨(R u121 Z2939 121),(R Z6790 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4344,(R (R Z7796 u64 64) u116 116),(R Z490 u106 106)⟩,⟨Z1373,Z5391,Z1373,Z1373⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R Z3207 u110 110),(R Z6989 u111 111),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4528,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1554 32),Z5505,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6254,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,Z7230,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3749,(R (R Z7487 u64 64) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R Z5691 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),Z6610,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4152 u86 86) u106 106),Z7673,(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1276 121),(R Z5165 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2073,(R Z5785 u106 106),Z2073,Z2073⟩,⟨(R u121 Z2977 121),Z6833,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4386,(R (R Z7840 u111 111) u116 116),(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),Z5422,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6018 u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u124 Z3296 124),(R (R Z7036 u64 64) u116 116),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4566 u106 106),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨(R u32 Z1611 32),Z5541,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,(R Z6342 u116 116),Z2611,Z2611⟩,⟨Z3501,(R Z7262 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,(R Z7554 u111 111),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z5078 u86 86) u106 106),Z1090,Z1090⟩,⟨(R u117 Z1911 117),(R Z5716 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2878,(R Z6682 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z365 68),(R Z4183 u86 86),Z7706,(R u68 Z365 68)⟩,⟨Z1314,(R Z5189 u86 86),Z1314,Z1314⟩,⟨(R u121 Z2128 121),Z5812,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3038 121),(R Z6871 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4472 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1461,Z5457,Z1461,Z1461⟩,⟨Z2402,Z6082,Z2402,Z2402⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z843 65),Z4592,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5560,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6410,Z2672,Z2672⟩,⟨Z3574,(R Z7340 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,Z7598,(R u68 Z172 68)⟩,⟨(R u87 Z1166 87),(R Z5108 u86 86),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1985,Z5738,Z1985,Z1985⟩,⟨(R u57 Z2914 57),Z6749,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4290,(R Z7751 u111 111),(R u65 Z421 65)⟩,⟨Z1341,(R Z5356 u102 102),Z1341,Z1341⟩,⟨Z2213,Z5838,Z2213,Z2213⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6938,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4496 u102 102),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1501 32),Z5482,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2458 46),Z6174,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3390,(R Z7161 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z905,Z4624,Z905,Z905⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5653 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2737 117),(R Z6482 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3619,Z7426,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34473 ok34473)
