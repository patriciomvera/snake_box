import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s11768 : Store4 := (node (node (node (node (node (lf 155659) (lf 101167217803412) (lf 7449927727) (lf 113255738163278)) (node (lf 7600842263877932630150) (lf 13356277955) (lf 3211543) (lf 7010456380421731205134)) (node (lf 10403070090) (lf 1071971074416656526) (lf 3539315) (lf 107762474844186)) (node (lf 3825606697) (lf 123709823844560) (lf 123153758814236) (lf 3825606697))) (node (node (lf 1351813) (lf 94905178124558541550665770) (lf 679987) (lf 131949449314388)) (node (lf 14026940559) (lf 109964519030918) (lf 3440955) (lf 82473304375316)) (node (lf 10478020867438799912972) (lf 8855446076609772716176) (lf 3359103) (lf 114359947362336)) (node (lf 12550758563) (lf 13208364209916567371846) (lf 1026916380605972526) (lf 12550758563))) (node (node (lf 1384581) (lf 4094074909) (lf 1040507) (lf 123153356161114)) (node (lf 46732801187861) (lf 15638143177) (lf 3490125) (lf 14765162516)) (node (lf 516123) (lf 103972048137830297584074776) (lf 8456454149) (lf 103366441533496)) (node (lf 26941189316623) (lf 909411) (lf 98964100300852) (lf 26941189316623))) (node (node (lf 10403045515) (lf 8523341883) (lf 3547567) (lf 82472767504396)) (node (lf 5972959257) (lf 114912724082829) (lf 3539291) (lf 7969714100451206758426)) (node (lf 1351717) (lf 1040481) (lf 1080976068271767580) (lf 118760007204926)) (node (lf 16174686383) (lf 8389501005) (lf 1008908579568877626) (lf 16174686383)))) (node (node (node (lf 1335435) (lf 1564857) (lf 16040714415) (lf 1135020364117262414)) (node (lf 2214731791) (lf 46734412161093) (lf 3490077) (lf 990879888481452046)) (node (lf 18143888236557) (lf 62128917192781) (lf 3424633) (lf 14765211674)) (node (lf 11879653543) (lf 123709555343520) (lf 131949851967516) (lf 11879653543))) (node (node (lf 319495) (lf 105016045559963) (lf 8121131093) (lf 123151745499222)) (node (lf 11879587985) (lf 5436416069) (lf 3350935) (lf 7010456383720266088468)) (node (lf 270363) (lf 48933972369429) (lf 3539327) (lf 101166076067876)) (node (lf 12685025445) (lf 66527500755045) (lf 837768492777685044) (lf 12685025445))) (node (node (lf 1646737) (lf 12685107381) (lf 1711436586065756268) (lf 131949851967578)) (node (lf 810731505810817156) (lf 13893214411) (lf 3375445) (lf 990879889018322966)) (node (lf 516111) (lf 12765696388194831515674) (lf 95663551791132) (lf 118759604551736)) (node (lf 105015240155279) (lf 109412288176133264657432618) (lf 1080962875072053300) (lf 105015240155279))) (node (node (lf 42333143932939) (lf 4228325409) (lf 3260681) (lf 101164465455116)) (node (lf 10805780629) (lf 121510062301325) (lf 3391845) (lf 90170288537626)) (node (lf 10773348927599102173188) (lf 745551) (lf 113258154016796) (lf 14765654096)) (node (lf 3959857203) (lf 1974509) (lf 927853681880711244) (lf 3959857203)))) (node (node (node (lf 1597603) (lf 104465954029718) (lf 13577312605488510992432) (lf 1135020364251758670)) (node (lf 3288473613) (lf 97926090784102505085681668) (lf 3309861) (lf 7010591488410552565774)) (node (lf 33537051025421) (lf 123709085573325) (lf 3219847) (lf 96767761055776)) (node (lf 15637815465) (lf 1876069) (lf 810743598894448686) (lf 15637815465))) (node (node (lf 1368199) (lf 104466155389082) (lf 8389566517) (lf 8053801046)) (node (lf 10134659219) (lf 7047094345) (lf 3473729) (lf 990879888884105236)) (node (lf 4228128783) (lf 12544308434414017740820) (lf 112156226453509) (lf 103365233573926)) (node (lf 12684927117) (lf 131957033566408) (lf 918833288486420532) (lf 12684927117))) (node (node (lf 7379454317793767374980) (lf 1564735) (lf 16980476124) (lf 1080989263351119972)) (node (lf 1237015) (lf 13893197963) (lf 3178841) (lf 103364159832086)) (node (lf 794657) (lf 6510305367) (lf 1135006070465789980) (lf 107764756545596)) (node (lf 131403384938639) (lf 1958091) (lf 918836587021303866) (lf 131403384938639))) (node (node (lf 9887797112474236461060) (lf 4094042145) (lf 3244301) (lf 118756651761676)) (node (lf 14563942553) (lf 1695823) (lf 3457383) (lf 7010591495007622332442)) (node (lf 10846892702916925472774) (lf 1040471) (lf 8456405020) (lf 10846892702916925472774)) (node (lf 31339638464533) (lf 2072813) (lf 1026932871938129996) (lf 31339638464533)))) (node (node (node (lf 303109) (lf 8120639529) (lf 1085498367650955440) (lf 8456454228)) (node (lf 5436219409) (lf 1026932878448541828) (lf 3424565) (lf 990896381156114446)) (node (lf 33537050976269) (lf 132506252353737) (lf 3441021) (lf 990896382364074016)) (node (lf 3959775243) (lf 107598678076773038304280612) (lf 95665968021550) (lf 3959775243))) (node (node (lf 598057) (lf 8389107771) (lf 1693419988130267224) (lf 8456552534)) (node (lf 1220629) (lf 14027399365) (lf 3162439) (lf 103364025614356)) (node (lf 4228079639) (lf 66526963769429) (lf 8926216278) (lf 107763951239216)) (node (lf 1062952877965000844) (lf 1080992018976014504) (lf 98964502904884) (lf 1062952877965000844))) (node (node (lf 9597722763) (lf 516143) (lf 1720444884832075838) (lf 138546921832568)) (node (lf 1677910037) (lf 59928820162573) (lf 3359067) (lf 14765178902)) (node (lf 2617548835) (lf 8523620439) (lf 102262634922012) (lf 14765490236)) (node (lf 1450033) (lf 8389533805) (lf 102260621885498) (lf 1450033))) (node (node (lf 81605370723237347941498886) (lf 1441185969645944864) (lf 3244303) (lf 81373390077966)) (node (lf 6107144219) (lf 114912858267791) (lf 3482023) (lf 103364428267546)) (node (lf 3825541159) (lf 6510288929) (lf 123151745499164) (lf 3825541159)) (node (lf 93091568025196665124454420) (lf 8523751535) (lf 112158642733132) (lf 93091568025196665124454420))))) (node (node (node (node (lf 548875) (lf 103366241058964) (lf 8523735087) (lf 113258154082382)) (node (lf 927837190414786694) (lf 13624713411) (lf 3227927) (lf 990876589946519566)) (node (lf 12483518610) (lf 1071971074416623758) (lf 3252619) (lf 114359544709146)) (node (lf 7046832169) (lf 1013430876934635680) (lf 125352782102556) (lf 7046832169))) (node (node (lf 1613957) (lf 94905178124558541550665754) (lf 13651140117477859147826) (lf 131949851967572)) (node (lf 10805715085) (lf 1646665) (lf 3473723) (lf 5903651739295679725588)) (node (lf 2214813719) (lf 5839167571) (lf 3383707) (lf 118757993938976)) (node (lf 11879669925) (lf 13208364209916567371814) (lf 1080959575597563950) (lf 11879669925))) (node (node (lf 1646725) (lf 8389107765) (lf 1007707) (lf 123153758814298)) (node (lf 83417800140907063963435012) (lf 1663051) (lf 3211601) (lf 127553281785876)) (node (lf 4228046863) (lf 15034163400) (lf 8926511194) (lf 104465953177656)) (node (lf 34637904994319) (lf 909355) (lf 98964502954036) (lf 34637904994319))) (node (node (lf 11476787339) (lf 12819325103) (lf 3178761) (lf 84671790792716)) (node (lf 10268893333) (lf 121509793849485) (lf 3318163) (lf 990879889286758426)) (node (lf 55528894275619) (lf 8523571287) (lf 112158642372636) (lf 14765506622)) (node (lf 132503030849705) (lf 16175177957) (lf 1026922978078392378) (lf 132503030849705)))) (node (node (node (lf 1597579) (lf 12819161239) (lf 1974385) (lf 113258154115150)) (node (lf 3288473615) (lf 55530505183301) (lf 3522845) (lf 87970459942926)) (node (lf 33537319477275) (lf 101553310987325458780586000) (lf 3449251) (lf 127553684439066)) (node (lf 11879653541) (lf 1013430876934635680) (lf 8456699932) (lf 11879653541))) (node (node (lf 581639) (lf 103916399583387) (lf 8121131061) (lf 125351037190230)) (node (lf 14027071633) (lf 5973286981) (lf 3375425) (lf 990876590349172756)) (node (lf 2214780943) (lf 48933972254741) (lf 8455946247) (lf 103365099356196)) (node (lf 15906250917) (lf 66528037642343) (lf 9297996781644673400884) (lf 15906250917))) (node (node (lf 1384601) (lf 16980091067) (lf 14020088513050675347516) (lf 8456699994)) (node (lf 83572884127876) (lf 13758980291) (lf 3424597) (lf 87970996813846)) (node (lf 1318945) (lf 139103322218701) (lf 95665967710236) (lf 14765457464)) (node (lf 131404458762415) (lf 1958125) (lf 98964503199796) (lf 131404458762415))) (node (node (lf 42333143965709) (lf 4228259873) (lf 3293449) (lf 103363488743436)) (node (lf 12416393365) (lf 8707800064226900869260) (lf 3424613) (lf 91269800181786)) (node (lf 15369412773) (lf 1040475) (lf 6040485916) (lf 14765719640)) (node (lf 1482805) (lf 16980484325) (lf 112158642438220) (lf 1482805)))) (node (node (node (lf 7158066364012550996100) (lf 1515577) (lf 1085498367919587536) (lf 6040502356)) (node (lf 5435957261) (lf 918844288368394372) (lf 3227943) (lf 101164599672846)) (node (lf 18143888187405) (lf 132505178595533) (lf 3375485) (lf 101165807632416)) (node (lf 15637881001) (lf 59930430971941) (lf 7527109347266800336942) (lf 15637881001))) (node (node (lf 1630343) (lf 1548349) (lf 7852564565) (lf 138546787336278)) (node (lf 10403094675) (lf 7047159881) (lf 3522881) (lf 87970862596116)) (node (lf 270351) (lf 5973401623) (lf 112156226453511) (lf 101166881374256)) (node (lf 15906349221) (lf 131957033566376) (lf 927840485325258804) (lf 15906349221))) (node (node (lf 1006739467) (lf 4228341807) (lf 16980476092) (lf 138546921832550)) (node (lf 10256777027746147745798) (lf 927853687049044106) (lf 3211609) (lf 990896381692985366)) (node (lf 10805772432) (lf 6510305359) (lf 98964502642716) (lf 108864268189756)) (node (lf 8781505959783715651750) (lf 1958059) (lf 927843786276061242) (lf 8781505959783715651750))) (node (node (lf 13758472331) (lf 3825606689) (lf 3260685) (lf 14765096972)) (node (lf 14564139161) (lf 7449747535) (lf 3457387) (lf 990893083426488346)) (node (lf 783718705347707014) (lf 1040463) (lf 6040502300) (lf 783718705347707014)) (node (lf 33538661720085) (lf 1941709) (lf 112158239834188) (lf 33538661720085)))) (node (node (node (lf 565253) (lf 11511308765289616048152) (lf 1085497268139327664) (lf 123153758814292)) (node (lf 9731956877) (lf 1026932878649892996) (lf 3309881) (lf 104463134605326)) (node (lf 10478020867438799962132) (lf 132506252353681) (lf 3473789) (lf 104464342564896)) (node (lf 1433771) (lf 107598678076771388835266596) (lf 95665968070702) (lf 1433771))) (node (node (lf 79791760605869320014184452) (lf 33539064504349) (lf 1693419988130267192) (lf 131949851967574)) (node (lf 29139004465171) (lf 14564270277) (lf 3211591) (lf 104463537258516)) (node (lf 221207) (lf 66526426865737) (lf 9060434006) (lf 114361021104176)) (node (lf 1062952877562298508) (lf 909421) (lf 98962087002164) (lf 1062952877562298508))) (node (node (lf 10403029131) (lf 8523341871) (lf 3162371) (lf 990869992742436876)) (node (lf 3825410071) (lf 12249124497688531386436) (lf 3440987) (lf 127553416003606)) (node (lf 2885984291) (lf 794711) (lf 1135009369000722460) (lf 127555966140476)) (node (lf 7583703087) (lf 7584194637) (lf 1080966172667232314) (lf 7583703087))) (node (node (lf 113811198713999) (lf 1441184869865881632) (lf 3195157) (lf 6936651389728249266190)) (node (lf 50031738724379) (lf 131405666967695) (lf 3359091) (lf 7674701303260138422298)) (node (lf 3288670245) (lf 123709890961617) (lf 131948912263196) (lf 3288670245)) (node (lf 103916265447573) (lf 7584210991) (lf 1135019264740130892) (lf 103916265447573))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12819308711) (lf 16175194319) (lf 1008919572671840334)) (node (lf 1187857) (lf 1613893) (lf 3293463) (lf 84671925010446)) (node (lf 12483518602) (lf 1071970524325265550) (lf 3375481) (lf 990910675612794906)) (node (lf 7046897705) (lf 123709823844512) (lf 8053899292) (lf 7046897705))) (node (node (lf 122887) (lf 94905178124558541550600218) (lf 8389599349) (lf 8456699988)) (node (lf 11879456909) (lf 4899528773) (lf 3506491) (lf 6789095454835348815892)) (node (lf 2214813711) (lf 6107603027) (lf 3408255) (lf 14765260832)) (node (lf 11879669901) (lf 1908841) (lf 95665565515822) (lf 11879669901))) (node (node (lf 1253521) (lf 8389107741) (lf 1007675) (lf 125352782102618)) (node (lf 83418980732527781374738436) (lf 6107537483) (lf 3244369) (lf 990876590483390486)) (node (lf 188431) (lf 15034163352) (lf 8456454151) (lf 107764488110136)) (node (lf 97318524510351) (lf 811051) (lf 1008905281033994292) (lf 97318524510351))) (node (node (lf 13624270987) (lf 12819316910) (lf 3211529) (lf 87970325725196)) (node (lf 10805780631) (lf 121510062301381) (lf 3514795) (lf 87971265249306)) (node (lf 55528894308389) (lf 745559) (lf 113255738097692) (lf 127556100358206)) (node (lf 132503030849681) (lf 16980517101) (lf 1080966173606936634) (lf 132503030849681)))) (node (node (node (lf 1335443) (lf 1564823) (lf 62129856913489) (lf 1008919574685155406)) (node (lf 5435957263) (lf 55531042054213) (lf 3195173) (lf 91268994875406)) (node (lf 15944730714125) (lf 101553901350691461298454544) (lf 3473785) (lf 990882088712699936)) (node (lf 12416524453) (lf 827491) (lf 138546921832476) (lf 12416524453))) (node (node (lf 1171591) (lf 104466222637226) (lf 8389566565) (lf 6845841494)) (node (lf 14027202705) (lf 7047028805) (lf 3408193) (lf 84672327663636)) (node (lf 4228128791) (lf 12544308436063486623812) (lf 98964502642693) (lf 96768163708966)) (node (lf 12685025421) (lf 66528037642341) (lf 837768495193604148) (lf 12685025421))) (node (node (lf 1646745) (lf 16980091061) (lf 1711436586065756220) (lf 138546921832538)) (node (lf 98966046916740) (lf 13758980235) (lf 3473749) (lf 96767089967126)) (node (lf 2214830097) (lf 16913268957) (lf 837768490630152220) (lf 127555697705016)) (node (lf 131403519221903) (lf 1941707) (lf 1135006070600597556) (lf 131403519221903))) (node (node (lf 9887580933094851559428) (lf 4094107697) (lf 3326217) (lf 104463000387596)) (node (lf 14563877013) (lf 8707854109071898132620) (lf 3457381) (lf 990888685379911706)) (node (lf 8412526037914533249156) (lf 8523538511) (lf 131948912214044) (lf 15571058792)) (node (lf 31339638579221) (lf 1941733) (lf 112156226535500) (lf 31339638579221)))) (node (node (node (lf 106501) (lf 8120639541) (lf 8892402629997261095088) (lf 8456421460)) (node (lf 3288604689) (lf 8412634141899923931268) (lf 3309873) (lf 990895281644470286)) (node (lf 33537319477269) (lf 132506252353743) (lf 3391869) (lf 990895282852429856)) (node (lf 3959808043) (lf 57731139018789) (lf 837765196658720814) (lf 3959808043))) (node (node (lf 598033) (lf 4094124085) (lf 7852564533) (lf 8456454230)) (node (lf 10403111059) (lf 13490512069) (lf 3547567) (lf 96766955749396)) (node (lf 516129) (lf 1777753) (lf 8456404997) (lf 103365904662576)) (node (lf 846773498378748044) (lf 128108407095464) (lf 927840487741177908) (lf 846773498378748044))) (node (node (lf 1812045835) (lf 516155) (lf 139104060407996) (lf 131949852033136)) (node (lf 83573018345606) (lf 1679437) (lf 3227993) (lf 104463671476246)) (node (lf 15033704600) (lf 8523620443) (lf 102260621656092) (lf 114361826410556)) (node (lf 8781442908838841073806) (lf 130857723052202) (lf 102260621869114) (lf 8781442908838841073806))) (node (node (lf 13758505101) (lf 1441185969646010416) (lf 3162383) (lf 127552744914956)) (node (lf 1269787) (lf 5436465167) (lf 3285391) (lf 101165404979226)) (node (lf 1384489) (lf 1843297) (lf 123151745466396) (lf 1384489)) (node (lf 93091568025198314593337380) (lf 1957999) (lf 112158642487372) (lf 93091568025198314593337380)))) (node (node (node (lf 1155205) (lf 101716906541208) (lf 958515) (lf 125352782102612)) (node (lf 10805715087) (lf 56630687948871) (lf 3359035) (lf 107761669537806)) (node (lf 10478020867438799962124) (lf 8265082710607389065360) (lf 3506557) (lf 990899680899006496)) (node (lf 1532075) (lf 128108474179749) (lf 1026916379398012974) (lf 1532075))) (node (node (lf 1187973) (lf 68723570860085) (lf 1693419988130136120) (lf 8456699990)) (node (lf 29139004497941) (lf 15638012101) (lf 3375437) (lf 114359142055956)) (node (lf 4228079631) (lf 103971162662587912732344344) (lf 8926511190) (lf 118759067680816)) (node (lf 1062952877964951692) (lf 893003) (lf 98964502921268) (lf 1062952877964951692))) (node (node (lf 11476770955) (lf 1040447) (lf 3416479) (lf 78074720927756)) (node (lf 3825410069) (lf 12249124496039062568972) (lf 3473755) (lf 7010483408616565243930)) (node (lf 11208532131) (lf 8523620431) (lf 102263037575196) (lf 107764890763326)) (node (lf 11216124826914795094032) (lf 8389501029) (lf 102262635184186) (lf 11216124826914795094032))) (node (node (lf 783705509597364358) (lf 1597507) (lf 3277077) (lf 990874390923231246)) (node (lf 6107389979) (lf 1071971074416656582) (lf 3424627) (lf 104463939911706)) (node (lf 3825541157) (lf 123709890961569) (lf 8053800988) (lf 3825541157)) (node (lf 103366442524836) (lf 8523735143) (lf 113255738146894) (lf 103366442524836))))) (node (node (node (node (lf 1204363) (lf 12819308695) (lf 16175194287) (lf 113257751461966)) (node (lf 1140973581) (lf 55530505150531) (lf 3375389) (lf 7010483402019495477262)) (node (lf 18143888236565) (lf 1712209) (lf 3408249) (lf 118757591285786)) (node (lf 11342766245) (lf 123709823778976) (lf 8456552476) (lf 11342766245))) (node (node (lf 188423) (lf 94905178115550791936065562) (lf 8121131109) (lf 138546921832532)) (node (lf 14026940557) (lf 5973286983) (lf 3522875) (lf 6936669407425293664276)) (node (lf 4228128795) (lf 6107619411) (lf 3441023) (lf 127554087092256)) (node (lf 12684976293) (lf 62129454243941) (lf 1135002772065714222) (lf 12684976293))) (node (node (lf 1384593) (lf 68723570810909) (lf 2072701) (lf 131949449314394)) (node (lf 83418980840614172431630340) (lf 6107553867) (lf 3342673) (lf 84672461881366)) (node (lf 516119) (lf 14564262040) (lf 9060728922) (lf 114361557975096)) (node (lf 131403519221927) (lf 614443) (lf 1026919679543509044) (lf 131403519221927))) (node (node (lf 1155085) (lf 4228325425) (lf 3227913) (lf 96766418878476)) (node (lf 14563877015) (lf 114912724033677) (lf 3375461) (lf 990882088310046746)) (node (lf 10773132748219717271556) (lf 8523571279) (lf 1008919572671741980) (lf 14765555780)) (node (lf 1080961229026295952) (lf 16175177933) (lf 1135009369135480890) (lf 1080961229026295952)))) (node (node (node (lf 1597587) (lf 1368215) (lf 62129454063665) (lf 113258154360910)) (node (lf 2214731789) (lf 55531042086981) (lf 3227941) (lf 96766553096206)) (node (lf 33537051025429) (lf 101553901350691461164236816) (lf 3187075) (lf 990888685782564896)) (node (lf 15637749925) (lf 843875) (lf 810743596478529582) (lf 15637749925))) (node (node (lf 1237127) (lf 103366643761306) (lf 8389566549) (lf 131948912263254)) (node (lf 1543675923) (lf 5973352521) (lf 3440961) (lf 6051252713483388846100)) (node (lf 270359) (lf 12544308436063486623764) (lf 98964502642695) (lf 101166210285606)) (node (lf 15906250893) (lf 66527500738633) (lf 918833286070501428) (lf 15906250893))) (node (node (lf 1646761) (lf 138551150198964) (lf 1711436586065690684) (lf 123153759010912)) (node (lf 98966248267908) (lf 13893198019) (lf 3490133) (lf 990895282181341206)) (node (lf 270365) (lf 16913244364) (lf 98962086723612) (lf 104466221613116)) (node (lf 105015105904783) (lf 1941675) (lf 918836584605384762) (lf 105015105904783))) (node (node (lf 9887797105876965343236) (lf 4094107681) (lf 3195149) (lf 114358605185036)) (node (lf 12416458905) (lf 8707854107422429315212) (lf 3506533) (lf 96767358402586)) (node (lf 1368103) (lf 712783) (lf 8053751836) (lf 1368103)) (node (lf 29140480991253) (lf 16980484301) (lf 112158642454604) (lf 29140480991253)))) (node (node (node (lf 172037) (lf 66524279119913) (lf 1085498367919390896) (lf 131948912263252)) (node (lf 5436088337) (lf 1026930679425286276) (lf 3375413) (lf 103363622961166)) (node (lf 33537319477261) (lf 132506252353741) (lf 3416479) (lf 103364830920736)) (node (lf 3959775267) (lf 107598678076773038304280644) (lf 918829989951537198) (lf 3959775267))) (node (node (lf 598041) (lf 4094124061) (lf 7852433461) (lf 123153758814294)) (node (lf 84672462880915) (lf 14564270279) (lf 3227973) (lf 101165002326036)) (node (lf 1812127759) (lf 66526426882133) (lf 8456404999) (lf 104465416306736)) (node (lf 1062946280492531852) (lf 131957033337000) (lf 98964100251700) (lf 1062946280492531852))) (node (node (lf 2885787659) (lf 8523341883) (lf 139104060407996) (lf 1135039055949430896)) (node (lf 1253401) (lf 44535388872717) (lf 3277145) (lf 114359276273686)) (node (lf 15033704592) (lf 794715) (lf 1080966172666970140) (lf 118759872987196)) (node (lf 8781505959783715651726) (lf 7584194661) (lf 102263037788218) (lf 8781505959783715651726))) (node (node (lf 918813498284261508) (lf 1441185969646010400) (lf 3211535) (lf 990873291411587086)) (node (lf 3959660571) (lf 114912858300559) (lf 3457393) (lf 990895282449776666)) (node (lf 3288670247) (lf 6510288977) (lf 8456421404) (lf 3288670247)) (node (lf 93091568025198314593337364) (lf 7584211047) (lf 1080976069211586636) (lf 93091568025198314593337364)))) (node (node (node (lf 1220741) (lf 1531963) (lf 811059) (lf 8456552532)) (node (lf 11879456911) (lf 98530627489893313900199942) (lf 3391803) (lf 14765113358)) (node (lf 10478020865789331144716) (lf 8855446076609906933904) (lf 3539325) (lf 107762877497376)) (node (lf 12550791339) (lf 129757943210148) (lf 8855464071760653877294) (lf 12550791339))) (node (node (lf 1253509) (lf 68723570860061) (lf 1024123) (lf 138546921832534)) (node (lf 46731190542357) (lf 15638077641) (lf 3457357) (lf 118757188632596)) (node (lf 221199) (lf 103972048106303450790821912) (lf 9060728918) (lf 14765391920)) (node (lf 1433647) (lf 892971) (lf 1080962874132348980) (lf 1433647))) (node (node (lf 13624254603) (lf 69823216705583) (lf 3514795) (lf 81373255860236)) (node (lf 5972893717) (lf 114912724082885) (lf 3490139) (lf 7231844337501482516506)) (node (lf 11476967587) (lf 794703) (lf 112156226453532) (lf 114361960628286)) (node (lf 11879702673) (lf 7315693645) (lf 102263037837370) (lf 11879702673))) (node (node (lf 927820697673220230) (lf 4765294659) (lf 3162391) (lf 82472901722126)) (node (lf 102264984453258) (lf 936862535504150670) (lf 3473779) (lf 990899680496353306)) (node (lf 7046766629) (lf 123709890896033) (lf 8456454172) (lf 7046766629)) (node (lf 103366442524820) (lf 7449927759) (lf 113258154065998) (lf 103366442524820))))))
set_option maxRecDepth 524288 in
private def p11768 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11b40b440eb81d61f0a000c47b0001081604f81c903cd075e10281d68103016404044a38792128c11347df808e011410e47dd81d2033a111c2230236122425247db816603323ecc49d092d13de1ef828f09ed1f5e15c80228fab03dc2ee452581d6033a24fc525093e088a3e9c0fb0f4900a601380290cfd1a360738297856e0d1a107c281052d00a6014820f0d1906ee1f981ba803f03b400f454b813a142220dc28f0fa5106620d83cb08310a761c7829c8a93152c1b5854888730fb40dc43c3875a10e2110c78707860882194c499098e13cc0fb832908791ec63d887868fa70a7c16d87d1898213ba283c3d9048a0e6a25bc3ad073210ec25b85068f0b0fb43c247cf80b2026c03b87b900fa1f2616484090f911f3604e81528f9702bc0634491834208ba231c015012611221dac46f00dd0c0e1f183b485ff0bfc18141dd88c612440ee47a380961e8a3e4c3f30f291f1e1ba81548f8b1274065c4ab04ed02c605880ca89630f642188243089509ee13d8411099612c222bc3f108ad11a60be8019004e036c234446b893611aa241c4c50906034a061c39d07710006061800100d91f0e05980ca8f830e7414b47bf85ca0a4a3dec05b00ed1eee237847680f3014c03c47b980b2026c03f441f883e1ede3c387750441062e0c5802087770eec3c344fd89fa0e5a236c46d08c51ed6214842b0b71145e21885168f67016403e44df856a137a3d8c4c70a4d1ebe12082768f5b03b406747ab84da1c4a3d4c05b02011e9e212844c84070f7c10147a583d208d411147a3808a079a3d0c263033e08c216ec2c505b91e7e06083308f3b0d0c24344f187e2092c229430f81260c3c278806e8f3702d406a479987e2114a3cbc0c10b11075e0cd81d68f2b066c1ea479181fa089a101c28f054105ae0b582028a1f10c4287478f866e0cb23c2c16b073d1886212842f0c411e0e1148102836706cc1ea477783d2089a1d9c255076510fe1ee842d087d148e0ce822c8a43055438d45178182091c198844b099e14721d9c44b0766088a266c28f065a0b6c25f84cc89ff0d2c27f450f848e112a285c3eb08a11426030807c89c70f7c27141fd82d607f2281c78308951406069847f089113fe1f7845089f7018403f44f986220b2417e44f7853e0cb426784ee89eb0f8421f44e9829e1c8a272c4a909b5138e147829e85ff0f4417f44df850200ca032c337087100b60168064872f11142904225888a089214fc38d072d030e00b80c282cf00640b3429180360a42037c01500dd01b600a806c80e3005403840d3804e034a063c017018d01e6012807882e300a40b84169803205a2062c017018900ae015829e87470e3c1d144b78a2e13a2232c52308c911ce27a8472896b140c25b44938a06124a241c5030905122e25a848a899f139426744c189ca1302244c4e509110f2627c83c8899713e427b44c78a16142224cc50b093112a628584ca892b12a4263449189c61252236c4e309210016287800488471404211446b89fe108a232c4fb084500ee236803a88c711ac01d444f88ca00ea224c4630075058614783df08660b7403381bb02c20a82110c4450441088e2228222844f1114113443f887e11221cdc43f089d0d26221834887330e341cc42a1871a0e6a14ac02d0f1d071e189878483130f9c3bb41738336137a064c189038d007e00f80c882db00c40b9403380660a8203bc01d00ed033600f80cc8197007c0654081805a020206ac02f01a9020e016808280fb00b403e407f805a01fa067c01f019d0086010816c8047008c14a429380460a4a14cc02305310a5e01182968537008c14d445b805a1e42002c45b0009019603e806300ca0f523c9c7170e8209cc39a42d3801e001c169479181420bdc3c7c06500fd1e1620282c906011e0637186c9026e1a223bbc4050626105a210c43f0841112e21f844a8ee71cac35c81f10e8116de1d88276889b10fc2264521832a1dca28ac14f0d66199408686e48a23101418a84168843112c3c0842088b3097421f8459089513f63bb842289db13e42764467861a119c01d44eb89d6142c28c447f8a1e11fa23dc51108f50c6e18d805089e7142c27e842288eb143c23a44f1898611be288846e89c303c40548050891f02ac0284467891e119a26ac4d5091f140c26241058a06123a081c105000e040a26fc1e1080e075a253c4a7096a138226cc4b5094d126e27c84f0884314843c343b3893a144a1d0c44504aa03f41d08223078e10821d0c25507650a7614e83a088d311a401d445d89c6126a1e4c4f307910d1622e85148687148c26c42d1868601341a242cf880a0f52009c2d1059e004a22cc78507fb11041fe845888bf10bc2db42cd88be137a165c2cd0596004a3c6c00f020112fe27c84be8f170d2c1f784548eff0fcc3bf478987f21e1e22084588f0b1e0429040f381e608723c1c4d90f03148c289446989ea11a20e3c031038e05ca3bfc19d07a9032605980c88e4f03bc0a947218e4e103c39040ff845203fa3bec0a302a51236288848c8973143c25c442188420d223bdc3eb08a51de615f80508eef13f428584a0893b148c24e44b38a5209e4230c46109651dd6292849f8a2e127a3b9c1e904411dc60cf822c8edf10ac10a843c8767110c07e8224876312ac0abc5230a4105560aa804502ad013e1d8804f0765) (ReplayFast.packedGroup 6 0xf3a406c80d048e08ec2f3480d8b1a08f42ae41fb83f61492405c0ef01511fde25c802a85a30df40aa416b85a205aa200c4010c451fae2e6858d0182189a30dc5870b160eac2c442d185a2186a3d1c067023d195618882fe8c8f19bc381810d0d79190632a836b0c8d180e12087f68933144c1a1860286030b24180416b82d61902194c49906510f0619183c08eef08ec07d87768e2b0f7c216844a8c9f10dc06081f887c3076c38a41fd87c2143a0b5c36b0c9d03ae12486cf02d603ac0fe41678fd6157412285e682b7056c0b3463b86d21842305c3690c9913ae27584e280d70014035844888e711cc03644f58c760d94324435f86ae0d7c305414d829a01ac08e44eb89d613d2309c36b09cb0dc4309433986720b42088c28f07ba0b743d1844b0222046434a84e50ee9181e1b986068fcf0dac303443f887e1464254851b097e0c9414787e706ee0cb23bac325051e0cc2210c23f08411c5638a851e844b13643ba8224856f0adc01942bf82061c220c9c2bf03251f8e10a842b0875029e04f87e3014e020a391c73d0d6a0cac39c471f8e3e1c8c19586b284d709ac3a1447d88fa031a3e8c4e3051e1f421f3c3350656202a1e4c3e71019068616283c88013068400442038866080a27ac42f09e9138e21984e28773011c1dc41eb818207aa406c317082d202e16d830707111fae11b82390b191ede27985528f5f13cc2e147a589e616fa01bc1e1006d1e6611a81f48f2308dc11a854e8aa308dc11a855080470a04011407182ba01c2177c3d105dd0f0e21383c28f0f131c194476786e218ca288c1e103ab0f9428841ab81f6180a0cdc19b03a9068e0d181ab07a910e60ce8438893f10243ca4189880a06220e3c429038d097e02d87e0832b097c20181950f6d0ef607b8261093e1e1a110c44b077a107a0abc157093a0882321c3e9037118de24e879083770e3c0dd462981421422228c3e508a1149e15c82fc89b3096c26c44f3849a1e62274c2550fd5110614d86c10ed60cac3b343c188820f0226cc4030f0d0b4616884af86e20dac31442d185a218dc19b815509d21602211c3f907b210821e2c2150f5d09de12b844104ed0ca6250832887830f0421184f309b20ca6293822084ef08540f4823504ee0ca41e0c3c5078109de11a821504ae128425787a5025209da302c64306e60dac30246438c860da430648098d2e04cc38b47e582661a7a037c7570ea20cac35c405380a6021c037418b880e062a0c4c7e503111c562308714900f040c402c14f01f21b92401c7250d82044c3394801829e03dc37247ff8d2e05143684075862601d23fec19d04610bb61f3831305d91c6634c86d302561c62175c2c905d51fee15c829a8ff303f434a45238496148a3cac3f10f290aee15d829a805b0274016479781ee08920e3c3230f2d026e1c784f280eb0b2420283e705fa071c04d82eb00e601d403e47a38a260d0c34a83250a3212a428d84bf0f460b723fbc0c10fe50d2607d8348882303f407b857e8603102418043f787ee10423fac0f50f411fce0a780f902351fc60ae816c87470fdc1d583a28fdf0eac21d47ed81ee09543d247eb81fa1a5425387a4881b0a3c219838d058a0f6c27684bf0792138c20682da844b094c0ca82248fa31f4416e47bf846e094c0ca80fb0f7e129c11247c386861a52032c42900c9123e214848e8f1f0c8c3c74227878e089a1d0c343093a0e823dfc0fb0d291eee1a180f90d2907de0fb86948f4704341984797866e0cba194c42906511e3618882ed85920bb23b8c7df0e4d1c5612c814f04f119ee09781330cf51b3e0ce8249045d10461d584108d2b0c9430146178f4602a20b0c4ed097e058225bc3d7096d180e1628348895b1eec03c429980ba01da141c2830531128e34a871502561b3a24ac2630ee1002e005878c807700ec24a830a89230124026c04d02a5123e19b843c81ab039c06a40a98152054a20fc325069110063cb85c88013002411843ff87d2105a1ddc3ad07fd0d1621284ad09560d140ab83bb08950ffe1fd83fe8637002424841bb832a100422284a28317066c1f483d4801b0fcc0dd818b03710026004800d02010c6618c831a882b0dac30b43ff87b2180a1e0c3c1083d00be017848e831f0aec1a34071831e01c2061c18f01850ba615e87be853b0ffc14e4079810e01e2107c0e90f8500a6012802881370ad41074081813602020fbc4a7044d07ae11a81f683cf102428440a7880a079a038c39d004100de1f48414806b027c2844011814e0ba43de400188de063c1ce8037006a0a8c000807103d60b5401080110f7d0a4e1418292815b064405647e9880a0b243ecc3e707a907de0f483970fb207da3f3c3e1058a0b6a247c0e5091d1f961f382c9038e07143f1c09f0059180e0ed841086df0dbc30183690c690dbe1b783650c150f3e0748152837b027427d417185261f0414182fc82b305640b841b5836a0f3c0de4779801e1de23f0c0a300ed1f0614082b50525064e0c9805080b3016404d8076800311bc000405f8506008a02ec05d00be0f523dfc39d00451de615e87c088af039c3cd401d803a028c02842f785ee0bec1ea4397846a094c1cb41cd849a115a0e2c1c5039a0f52061c2bd01850e7e0c9818d073d02b605687788f670ae43df446d81361eca071c05500d902c607180b082d3)) (q (ReplayFast.packedGroup 6 0x1061b58389069e0c5c18882e5048a010428e8489068a053c3f980b90e3d141e40085d487c309141f08506808311340208620895f0dcc30444998f460baa22cc3a10bad10762ef84110dc90d161b485fe84f307640a7824504ba0d1413c436786d60d9c1dec3710c5d0d9e1ec861306e210bc12284590c590d1e12786f8806f101c01b425184a20d1a11fc23f06ce10741de435186d6157a1a3c63f06ca193216fc3710c010b26164857706ca15fa164c36b06e215ca128c36b0ecd06be03b81ad0a29049e09381af05921b720d7c12902661a02052c1af0149049e1288126819708d4065412d846a04b2149c2df0525094e33884990d7d04f609e821082ef149c2cb82530ba104f63f8820082630d1c0bb4127827a04c40938684833f1f7c0cf416d8cc21b1c08686a0821705b4108407780ee0d4408586b2820f1c6c35d81070df90c0e20c8303082d10f63d8843c80431dec01043ef86960fbc3c64011802212ba1a8c351021e1b92257c1b5095e199408c86b28217042c356404381b6010a0e5c01700321aba052c0a503960a62270c24109c10eae1d583ad0b3913f635b86f5021a19a2270c237048a16aa0f1c21503c5032e10a81e904ae055c0654499821a1c1a1e4c1070ced07f624c81fc83c3078420383c889b309042e6403b812600ea235c5b10f7e164200fc803003e042222fc6730eb204643604283840e09ba011c283004510de22281e9086e13f21ffc75706661b421e9c32703550c8e191846a87a3101c0f083fe80ef1ae438b81070df1001e003807702110ee61dc8758810f009404343cd879a0f4420942ef85de1cda1cec39d09c2117a1a3c17903021cb20c6c18d04210a4e15c829283cf0bf40f382fe827b1b94345813d0e3504ae09583470e310ee639281150d810c4e40685ad047e1732024c04907710bb639283790ed50b3e18987e905da0f4c0d283fe83cb0fa4167411382261a220f1c25b0b6e1362096c25703d21e1c3b740638142018a095c1e3025a04ac34c41e38da604c433e405183c60794028415182a214822a3c3cd07a2105a2a1c36b0b7d0b2609f868682871aec336810d0df904de09b8139828604e409e867e82871a140a186c6826f1a6c36a81370df90a56164829489c3043421240998132138229fc7e50e4914f605a87a88a7711fc15e436386c616021b0c35706c215fa210c0d90f950af606c82bc86cf0984210435f8e4a04a438442ef85de1d7a1aec1330d0509a6302836106bd096612c8594833f067c134873686ab0d9c1ae856906aa15921aec35306ba15fa1b3c5810ace0d9c2bc452784b6095c2c941a38f7211b402c82c9093d064e0c98581034615da0c9c3630346064a249c4930dca04ec36544938252124a084c7250ce604243844099826604bc33f408d811a026434744e18d96051434544b78122024c39d41b5836a1c5a257c117022a197a249c12f0d8d11e638486c1021a19ca23ac67b0e2d0d6623a86c086a3041c08a86f881a30d442128359020e0342134c71104d21cca23ac725020e1c22207c10d021e19aa1e5c6db0d9a103c36b42ef881e1d92138c3cb05dd020e041870884df09c43c9871104de1cca22fc6670cea103c337439d8d6a1b0c20786bc83671da439f840f0ed9034635a840f0d8501fe0d980d100fe1e021acc42506a2041c35e43518e421c421a3c6c902861a22089c1130ced0c860248045068d06ce06886c4834f069c0d941138226196a043c08708ea01e2173c0dd01be1d22138c1d90f2609c43d542cb85ce0ba215ec0af01a5048e050812283470d641a8857e82ef1cbc0bb873283270d542b9412385720c82064c4370f3d02ce07780ab032501f605987a880bf001c03e403182ba032401882bd073a068c165805e81a303443c0812302561a0a1b1c57506c615e21adc35b02d712bc0b540238046149c14d4433886610dc2e3443f86d60dcc2b244258dde1c0c1eac40f0e150d6e1b0835b06ae18d20e7c1cf08b60f52110c42f04410f0618a838885c710dc0f483c080f701ec0ef819a80bb0f341e882e300ba1f820d0c44303410c6611f87968037006400d8435054100f601e8318805f00f401740ad807a02b2009c03d00250b2e01e82ca881b08a41274111886604421e7c433087d0c7e214878e863b10cc3ba42a587be1f4213fc2a504fd0b060f4879884e7110c206426b884e12da0c8c03d058206442704125824a1c6c0a4868a824b04d4099869a81071b6409b869e80ff049433e406388b6020c03f831f063a018c20387d8832700f40c94087802a021c22441d3884a10c422f41b981560f3a0dac6b9022619aa0cfc19f0e36099c389419f84e609aa0afc19f03a500861f881b50372057c010415982f60bd40e0807908f2124c0ac4503885e140c20f41eb842a07aa0cac1e90329140606081c68737097435d4043804e1402020c3d9073500fe11c8550807b00fc01e8041008614e227bc43309ed14e615a805180a214ec2a183710a7114ee15a805106d60d9429e42b5856a151c1b2853e856b0dc41b5853a80470ad4011459584ba09542ca44b386d6155220dc3df083509fe13f802a813f027c25944d5855e0c2c26a833c9027028c07881528f3703943cd4811867a0ce41a044b3839214221fec09d0e4d0ea625983fc874f0ea41d386408097012c0a9480f813a) (q (ReplayFast.packedGroup 6 0x58c0b2806900d5008e06a80230ac600b42fd86030482121c1d084f10ba100b621a83dd048617e42258519098e1f8a011c32501aa10d4162828f054a138c27b841b09ce13bc15783770686133c34a80df0192015401180ff09ae0d94408402381aa138c27784cf063a139c1a18695051e0c9406484c109ee0b141ef8391080204141f383e501ea04fc02880ed080a008c3d0802d0d39041627587ea81ff024c23940d58b6216e406a84e309ce0d0c08240d58b6203542dc80ff09ba041634a80f90aa503fe1d283910b7210cc1ef828f058a14b429784ed097e080c16d82dd02fe024c15880ff00ae056c2468105089e11c406f806d0f76132207fc5b9051e0f7c25f82dd058a0b6c049830706ea0e44219852d0a5e0e340d0827307ea0bcc2e4830d08ce03fc26185cd08de044406f84c90686038c20f40df864a0a3c18e80df065903fe1f2841281ab16e407f85b10b8a0d4c2da8325072210cc13784f7060e03541d283cf0b9217341f28405082503fe2dc833902e103562e283090b6102d6154803a809b0dac026408d8f5a1f740204073811a1e2c12584f3016a0b54039800d01aa0dac09682250b51035606a80fe816b0b540068050811b0b54006826880e70034134800d09e201cc1a5808d057d01ee1b485c280e701ec125855d088a09342a981e9081601cc2b8407b8ad21e2c1b183530afd01ce2c584290ad215dc2c3861b052d003603d81270286092c0ce822f02aa13cc3bd831b001a01cc3e78101016a02620a1c07b024e1f24132825902a205aa093c78b07de06b4188834b0816142c02781b280f713cc278807b06a2158a03dc19507e2050c3e7807b04ca1f7c3de8727024d01ee204829903be075c03d4143832a14940a18409020605dc28a407b881201ea0bbc0ef0e4e02a404e81d70335050e13281770206050a0f3c4f306d616ba0cac19506e20a720cac5630bf213cc2d88241042a0654125836f0ba106562b184f30b6209043a0418d8816076c0f3418784ee176a0abc187031904b612e814f0f120ec41e240e18c2617aa065c42704ae08d40f48215019604b40ca815705820384255850502ca09d43f18095075e07721b7c21504aa053c3e287ec8653139430c42c183d2095c11a832905810ad60ed8002807b0ad401e40b3856a02ca0c8c2b50321007615a801c815b0ad40564013856a004a008c011077109be1ef826e86170dcc30543058e3604a437e412389be048a148c325086d08e60a78366807f00fc11c84e10ab508e6270824304721532137c325058a13320b8c5c106d6172a01dc2d7007504ce12e82550ba103fe303864a811b03e41824061855e118a028c43f0a4215fa001c0610e22000c0aa404d8b760dc42e140038e7e000c39e837d01fd000e00186cd066a01043cd833500821bbc00186cd01ca04fc3e6868e800703fc001813b0ddd000e39f80030e7209bc1ba837d0e7a0dbc10786b50e7602743e7854b037a199c20482f1096e014416a804d02e101461578333015e0364241830a80070a1410780030e460df439f4003841e1ad406c826f0e7604cc1ba838500061f3c33384b70e7e0df4028873c800709bc39d838502660aa41ba808d0616131426184b50522000c1da8382870b0bc40de82f50d1d0e0e33383830ef904ce16a82d7026509be1bf873e8267097c33340ff8e220186030812f0d9901860998129026a1a3c3778737016a081c030814b01fe09ba1c1c0e50d9a0dbe0a2868e83e302bc23481f108f9014619984d4807b101c01e8051082d0db61b285bc865701fc11484a28647116430c432186d217a2182c4110bbd0bf60208384844b153c3c880f7044a163c3e483730b65048e182812305f90a7614e85ee8603097421142df80820e0a14ec36b0bd90a5e1c7832305390a5610a843c83cf079c1d385a3075a16920f3c5a10756167a06ac36906d6183a02fc04106f6017c06a40ed8822157407c85de80bf0c8416481fb01da017c16f40ed8642102418084f9052e03b414a800b03cd0a563e7851481ab111c1a7405f86421a3406a805f05fd079e14a81e709f50b7e1b6849285a713d41b583bc85271c6c09786d483cf0adc0f341fb86de0b7c1b5836e83170f440b9c18b08b605ca03bc0fd085e07a411e844b0a06144c1e386368083010420e807703f60a4c1e0857e8527010420e807703f60d2c149836b095e158a149c36b0ab907ee40381030696141c27981fb01ee0984230814f0dba1b84169826506560f44203879505261b7a0fdc5d50b52053c06082410bba085438b86b303f61c4a169c4f302061b743518265019a144420382d30f29141e2ef861908221ebc11d81e90182053c12a822287830f0421f446186e60e2418a85fc883b010403b841d08c201041b585550ad613cc2a782770af9118620e810304ba053c40285070a4e1b9407b85dd0f1214a423084f3078a16a2293c14f0bb608dc07b83670f4910761a5841d0aba158c2bf84af8ae213a43db441d8206053c403841c86cf07a4060822280ef13c40204011802201da020c52706ce01041c4834f062212ba293c367008219321b6c50901310b7e1b982de86cf0e24293804107120d3c18883670ae615fc1b6856486cf0d9c1b745518c520262293c317069d01060208389069e0c4421f852186d215a2020c389069e0c44020836b0c75) (ReplayFast.packedGroup 6 0x33c0668045000d0186176816a80ab0fc422a824b0206052c1ac405381b607c2010c4f3004100361bd800c80a30644056838080971bf408786ba808f03e43ea40318f9e00c4084404381f203dc2ed403988fe0182018c80f08f100ae023804a8023004401580550e2d00ae01580690ffd00ae3e780110cd6024c3aa805102a90046015806908ea1f1c008402b80220dd4033875706ee1d5401582a3054e01ac031402b80ce1d5c00883770eaa02843ac83790e2e01a41ff83750da201d435c80d9002e009c015806f05720b943d9803100c61f0413e844905e21fdc3a9402b80ce1d5c00883770eaa116c3ac83790e2e01a41ff83750da2010c17882f905f61d4c01c802b04fe09f43a882e502461f5c09d83e301021be201cc06700d20ffc3ab86d100ea1ae405780d9002e009c25d84b908f6134406280c7067e00e43a082170891010e03486d1037a01da018c2b902ea00c407785388023019c03483ff002100e601c80888023004403680690072022423a403980d20ff43ff401180da004403486d100ea1ae405780170e82010c033875700d21b4403a86b901b200c4037833d0a761342008c0670eae01a436880750d7202bc06c8039055e0aac15980530eaa1d443ad801101661d0406984850902117423d808f0ee6108419d821a811f0ba416582e508bd01b600c806700d20ffa033c06700d9022603a87cf0369020603486d1037a152c17d81cf028e1d3a03ac0690da201d403bc13b0df101d6107806d80d21b44097871680ab023c02a866a80d301a438b8809026a04a43a786f9013e0a0a035c2f90ea501a63cd86f900d204fc34b406981621ae43cd86f905921f3c207406782aa0df43ac405781ca1f32018c74102fa00c43954055812e025404487550e6a1a5c02c83f305c2069417b81c5010100c63a081790302061439887350eb61de40184053854e0aac3a982810ea101461bf8758804712b4029401b8b0600142bf40198aee0dac2b9400d86fe0102002c051001a040c07c801b000a00640b3824f00aa0c5c011818900ae1a9a00cc00509fe001400c801a80ab059c1a6824f0ded00360288553000a006c0068325072210cc02a819303c201d202ac55d06aa07a422181e10a920e5c250809b0b0d014600d800500aa06743f4805080af0034060806680ab006c002819d0fd209a400d8005033a1fa4006840b072210cc16a84f1062e008c02b863b00aa019e1b485b480ab0f74225851d091214642548375064a030428b832f051a0cd41c4814b0242046c02a830f0d79015e12284d880471eb43ee83888037015c011800d0036019c1eb80690b4e19642c683fb03b60eb410a8241029e09ea034c4b10a36132c03485490776162a034c06b0961019e32b858907ba03fa00dc01b00ce13c42f2406780e6001202bc06700ae092c24a406780361794002807300af008c00d800d064a001402b85e50bce0f5c07683f30aba2034060850f0a2e140c1ab851d050a0b1c2f084890ba60c4424c4057804600341c88433000a015c03483dd0fea0c9403685690182143c123851706ae146428e8503050a1834254848905860cbc08f811b0efe0cd4033814b008209c2036c2c70f42125407a82330a0501a631d80578f920012011c023000a0da43e485b48047172400285910aa601cc1f085cc8037087c08180fd001a0014011801b06260d1a00dc01b00e6172200dc0fd03d208ec00d84870c05008e00680050aa616241eb807300ee163200dc343093a089c011400d800a0034313801b00e6188a00dc01906960b3c1a24019831209a2006c00d0bae16e411e83dd03d210d407e83b2801b13c43138005033a15c41b485ff0f921fa42cc83e10c45001600283650c290016006828f064a001406a80190aba032407687c309910066006828f058a0c9406a8435033a006426e84db059a13b4254851d0406015c19881f30e2a006c2c64019801a006434a401b84960fc40b0401981f20b22006c3650bdd001600680d5000a0e5400d84c9003217ac2b18057864a032200cc01b099212f40068005072a03540b28393003207a421a82c500d20c9416e80c9063a037c19682db012607cc159852b089e11bc071806d00ae07da034c5710fda00b625282cd07a61852011c32506910016002801b81aa07a421a801b071a110c19284648037087c2b8823b06450016011819703320efc06a81e9001a10d42738487092e00b4150801b04060a2c14385710a6e03ec11d81f903ea02f405d8185000a0534224402380460c94034402380460354273802d040615c40d584a70eed00b624b81e90bd6158c11d864e8047035424e87770ac6035424e877706861fe42b8400d805a158c2f5802307ae035400684f10bf603fe287806b8a3a1224301400d8bd6174403b85fb001a0c82016c36508860354011802d064a138c27384ef099e0c74035810503de03fa082c435071a119207fc1ed04d501ae19282a509ee10d4162841b01260c2415784e309ce0d0c34a84ef099e037c14780c900aa0d04269846f00d900b606a857100d6189c278802c80d715c407c81fd00d30c9c30a402381aa10d401180e107be01a431382430896146426387e30c4901a601180e101aa13c42b8802d8bae08ec07d81e907be14d429b843508b2053c12a84e7090e088c14f8399023a02f405d828b050e)))) (q (q (ReplayFast.packedGroup 6 0x13612282c880470554026805b06c20554011405b809a0d8c011c031004604fc02d40598936132c1d183f702de07640af403f80d218f201ec5510925004601f803d0021010e0218329048a15042a2864b0f4e004428c85130952131c24e8635066e071c2478065063e140405c80bf042608641d282ad0b8608043c28249036206a432285df020603b4331800307860c6404881dc80ab0adc17f402588f2016401240518d8e05143424005800a019a01fc005007d013e0028250809b00141a6404b800a1962024c0050b4d011e0028652808b00142fd4043800a1932020c0050b9900f6002824e80770c1409a81410dc900d6002834e8067081c05881fe804b1c2409f869e80471a240128103004604ac1958115022e19dc03e865a804702c401140258d1201fc34180b10791008e29e8112803714f40114019806a067a002c00506b5001e0aa8124800b001c1b584f3000e006427880050036171c120814f00a9001e27f84f1020613cc0198019000e02340208025007a00ec02181a3008a011c02780d0808f017424f81fa808b06b40ef80a5035e00440a9804b01ca04e2021c51506fa005412980e502da0ccc0224041800e00cc1e8803b89e6023419484f1004a00ec060804d0f5d00ee13281030d5a0e6c076400789e213cc00c8041004a102c003803a8067003401984f10083073400c803d00e6009400385f50be604b42d740258afe011c012403d865200f42df81870c8100ee29885f10bea16bc29985cf019617ca019c31503f500b61c383810a8e0f340788050803313cc019850b06961dec1258019005a00ec2e885df0b5a03b42eb86030f3a1a5201dc36b0b5204b42ee402d8966157200cc77b0a1608cc1a5802d004a00ec130836b06520b8c00c403b8afe158c2748570805b1dec12582330a160d2c01680e1026600ec02485b0807703dc0a7836703cd00b6034825500760ca42dc802d0fa500ee12a814f01ee1dec119836706da170a019c04100d600cc01d825d06d6176c02183288077142c1a585570ada15ec01284e90ac100ce03580410ef608cc285800d00760094019854904b6011c03685850ab215bc1c7829080db100c21581e3052a052c19a82de808f15f419482770aa900ee285877b007601ac020808d00660964132804d00da011c35480c10c2501b610a81070ee21d0a020c77b0082162c0b886250496142c046834b0ef600ec06080ed00da00cc2fb864909d21792036c26504b21aa2020c50b011a1dec1f5806d0c4617242c482150076092c076804080db1ed4285808d0ef608cc1a583eb00d600cc03683290b86177c2bf81eb0b3501b6006810301da0994036857101c216e4191861f0bae1664162848704aa07a40a7811d0df60b640dd406d80da009423585ac80db0854020855d09d2158a020c0c10d4a0e7c0798771008101ae125877a80d30dc41b580448093053c0244067861618241b5861080c7124401583b680c3051c09a86ca808708dc10f85bf008608e202dc03106ba1b8a02ac5e30c3a171c12a804981ee0d9a019c451001a0f42011c0b106b1008610281c907d2029a00ac033015212440158153003a02ac0678015004600841db804900760e72024c6410092100402d85c88093190420a80630a8500f632480050ca100ee3c185230205008e00a8153013a12440158155006602a41f2803d004600ec27882648077148c08182590d2204fc378402383aa008c1b9807b042a0da432540238046183c10a85b480471f9c10a836b0b6500560678153092200ac00e8033015202ac04e800300ce00543a586b700c21d1c349866905a20b9c20687490e860bd415781c30046021c16b8131030605ec3a2874d00e21ca200ac067013a01a40018055049e1034115801504ce1a6a00ac00301560054133875e802b000c0c0809d005202ac0aa837505ea099c35d80dd002a1d8c15782d10ec1005600a808508ce00ec20582ef00921d72034c00300d2015602a801080d31034133866c80cf027427e8067027e19e4086865c80cf000c0c080ab0c8e0274014808502aa0dd435686850cc6005c08c80dd002211e412782d1033a1c1c17a82af08ce00ec205839d0e02012602480c307da06da031c0c100b7085435b405580a61382019c02b0439003e0ce822f00a6097c0aa84910f9e016c080800f006619540fd405388720674321804f033a190c001801100aa10e40298495031a0b4a030c0110cd2046435b4055833a08241164053800609b43a6404580a6011431940538592091431a805305a60b24180863507f20f6411f85d9086210b402680eb0c55014e1ad81fb062a014c20282c90c6a00ac248830304f218c2029c05f070d011631a81fb06b6011416981d507ca076416480530466114a029c14f04ba0ea431640458c6213cc31a804d025a0b22012c55306d6153a003c1cd0a160b541f88455000e01543e781ad03620094022825f014612443b8881302a60a6c072832901f21a0c37686e70dfe1aac37987050d8a022c1558052808b0114392402587e2115402a81b1035a1f3c003804505aa142c03186b10d121c3c0e5870d017e0304012808b02f6019c38e87fb05760e2c0304067851e0a240b4406380aa001c16a850b0922204c220405587e21154125810308f2001e16a81cd0fba001a022c2d5039a052c02a80078fb6) (ReplayFast.packedGroup 4 0x124c106803a800b07ec1ad819d000a01ac033802c800b001413180090a92001c03882b4800f0d6c00282fd001e003400a80070016015200ac35b05fa003c006849301ce00d41f9868d05fe1f3c0c782ea801f00141af80070a7d00261ad800504c600cc0048311001a003c17e803d0036007a007c1b900e20094114800e8013001413180330012005403880e5001e1e0c031842502760f2a004c35b009e0e1a003c2290f9e0172002c033033a08c400281bf0012055400380190a110026004819d046200dc22b82fc806f016c004c005037e0b2401987710056005407280090215001603482c90066010c0248037000a012c01980410856085402387c90812011403787ef07b6016428640378592010c0ce822d046600cc0e9844d06ca146426385bd007e18e410a87ef087601b41d2803680931644024804d0b3100b60328035005900ce124803300a6202c05480e903fd014e124800f0067014c124819d0d9e08b404f803280a70674124822d00a6125423680338066026202fc3d500bd00de01b82d280e3102c30b40638816018a016c02d05a501be0c582d280db05cc169406b83ca0b4a033c7e905a5019618a82d280bf1064169404d809a03e4301848709160d0c28f8220809f017c0274061827a055c100405d813e014a02dc0610525)) (q (ReplayFast.packedGroup 2 0x1ba43808477055e0004383837d08f1002e02880070046003c1be800d001600ac3e7809d101e0ff4010815301ae1c1c00186c70cc61bd438186ad0666009c15e81810071003e04180310591002e00587fd0021002e003813707fa084440781ff040201840ae81d1016e069c00981fa80131c0c02f8002800f) (q (ReplayFast.packedGroup 1 0xac00580e5003a02a401780570162008c1ba868500521c0c35680030012198c0a482f5002e1bf4103820b0dea1bac09880dd0382056405a8079010e) (ReplayFast.packedGroup 0 0x4002810280030004164806901f2010a000c0070922)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11768 : (runProg 6 (evenMask 217) (s11768,get4 s11768 0) p11768).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s11768 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1338 u89 89) u122 122),(R u53 Z2819 53),(R (R Z5717 u107 107) u109 109)⟩,⟨Z330,(R u65 Z1689 65),Z3424,Z6923⟩,⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z2027 u111 111),Z3841,(R (R Z7376 u64 64) u128 128)⟩,⟨(R u4 Z987 4),(R (R Z2501 u111 111) u128 128),(R (R Z4888 u78 78) u127 127),(R u4 Z987 4)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1469,(R u57 Z2928 57),(R (R Z5783 u106 106) u124 124)⟩,⟨(R u68 Z367 68),(R (R Z1815 u107 107) u115 115),Z3593,(R (R Z7052 u64 64) u128 128)⟩,⟨(R Z678 u46 46),Z2082,Z3880,(R (R Z7478 u64 64) u128 128)⟩,⟨(R u117 Z1067 117),(R Z2634 u59 59),(R Z5300 u124 124),(R u117 Z1067 117)⟩⟩,⟨⟨(R u68 Z166 68),(R u32 Z1512 32),(R u57 (R u53 Z3116 53) 57),(R (R Z5820 u109 109) u124 124)⟩,⟨Z459,(R u68 Z1864 68),Z3677,(R (R (R Z7169 u46 46) u64 64) u128 128)⟩,⟨(R u47 (R u15 Z721 15) 47),Z2267,(R (R Z4645 u109 109) u127 127),(R (R Z7696 u64 64) u128 128)⟩,⟨Z1135,(R u53 Z2726 53),(R (R Z5394 u109 109) u124 124),Z1135⟩⟩,⟨⟨(R u65 Z212 65),(R u15 Z1569 15),Z3339,(R (R Z6763 u64 64) u128 128)⟩,⟨(R u4 Z564 4),Z1954,Z3741,Z7302⟩,⟨Z864,(R u47 (R u15 Z2411 15) 47),(R Z4845 u78 78),(R (R Z7790 u64 64) u128 128)⟩,⟨(R u86 Z1212 86),(R u53 Z2761 53),(R Z5571 u127 127),(R u86 Z1212 86)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u123 (R u91 Z1374 91) 123),(R u117 Z2848 117),(R Z5730 u109 109)⟩,⟨(R u4 Z339 4),Z1723,Z3456,(R Z6942 u46 46)⟩,⟨Z654,Z2044,Z3860,(R (R (R Z7394 u46 46) u64 64) u128 128)⟩,⟨(R u68 Z1002 68),(R (R Z2505 u111 111) u128 128),(R (R Z4900 u78 78) u127 127),(R u68 Z1002 68)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1476,(R u57 Z2949 57),(R (R Z5789 u107 107) u109 109)⟩,⟨(R u68 Z377 68),(R u4 Z1831 4),Z3613,Z7059⟩,⟨(R u47 (R u15 Z709 15) 47),Z2140,Z3886,(R (R Z7521 u64 64) u128 128)⟩,⟨(R u86 Z1113 86),Z2668,(R Z5332 u109 109),(R u86 Z1113 86)⟩⟩,⟨⟨(R u68 Z170 68),(R u86 Z1531 86),(R (R Z3179 u46 46) u64 64),(R (R Z5834 u109 109) u127 127)⟩,⟨(R Z487 u78 78),(R u117 Z1900 117),Z3707,(R Z7198 u46 46)⟩,⟨(R u47 (R u15 Z725 15) 47),(R Z2320 u46 46),(R (R Z4776 u78 78) u109 109),(R (R Z7726 u64 64) u128 128)⟩,⟨Z1163,(R u53 Z2736 53),(R Z5414 u127 127),Z1163⟩⟩,⟨⟨Z237,(R u32 Z1612 32),Z3355,(R (R Z6838 u64 64) u128 128)⟩,⟨(R u68 Z583 68),Z1965,Z3776,(R (R Z7319 u64 64) u128 128)⟩,⟨(R Z890 u22 22),(R u47 (R u15 Z2416 15) 47),(R (R Z4858 u78 78) u127 127),(R (R (R Z7839 u46 46) u64 64) u128 128)⟩,⟨(R u57 Z1242 57),(R u117 (R u86 Z2783 86) 117),(R Z5662 u127 127),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 (R Z1388 u89 89) 91),(R Z2881 u64 64),(R Z5752 u127 127)⟩,⟨(R u4 Z346 4),Z1734,Z3495,Z6983⟩,⟨Z660,Z2058,Z3868,(R (R Z7433 u64 64) u128 128)⟩,⟨(R u68 Z1015 68),Z2560,(R Z5207 u127 127),(R u68 Z1015 68)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z1499 u89 89) u125 125),(R u57 Z2953 57),(R (R (R Z5793 u107 107) u109 109) u124 124)⟩,⟨(R u65 Z415 65),(R u4 Z1837 4),Z3617,(R Z7078 u46 46)⟩,⟨(R u15 Z713 15),(R Z2161 u46 46),(R Z4481 u109 109),(R (R Z7596 u64 64) u128 128)⟩,⟨(R u86 Z1119 86),(R (R Z2713 u115 115) u124 124),(R Z5362 u127 127),(R u86 Z1119 86)⟩⟩,⟨⟨(R u68 Z174 68),Z1553,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z5859 u127 127)⟩,⟨Z493,(R u117 Z1913 117),Z3725,(R (R Z7256 u64 64) u128 128)⟩,⟨(R u32 (R u15 Z768 15) 32),(R u47 Z2402 47),(R Z4797 u78 78),(R (R Z7747 u64 64) u128 128)⟩,⟨Z1174,(R u117 Z2744 117),(R Z5531 u127 127),Z1174⟩⟩,⟨⟨(R Z254 u22 22),(R u32 Z1620 32),Z3375,(R (R Z6877 u64 64) u128 128)⟩,⟨(R u68 Z590 68),Z1977,Z3789,Z7344⟩,⟨(R Z938 u27 27),(R u47 (R u15 Z2420 15) 47),(R (R (R Z4867 u78 78) u106 106) u127 127),(R Z938 u27 27)⟩,⟨Z1302,(R u117 (R u86 Z2788 86) 117),(R Z5681 u109 109),Z1302⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u32 Z1412 32),(R Z2910 u128 128),(R (R (R Z5767 u106 106) u109 109) u127 127)⟩,⟨(R u4 Z353 4),(R Z1763 u106 106),Z3566,(R Z7005 u46 46)⟩,⟨Z669,Z2073,Z3876,(R Z7457 u46 46)⟩,⟨(R u53 Z1043 53),Z2582,(R (R Z5276 u106 106) u127 127),(R u53 Z1043 53)⟩⟩,⟨⟨(R u4 Z157 4),(R u32 Z1504 32),(R (R Z3073 u59 59) u64 64),(R (R (R Z5810 u107 107) u115 115) u127 127)⟩,⟨Z440,(R u68 Z1857 68),Z3642,(R (R Z7136 u64 64) u128 128)⟩,⟨(R u15 Z717 15),Z2254,(R (R Z4590 u107 107) u109 109),(R (R Z7666 u64 64) u128 128)⟩,⟨(R u86 Z1126 86),(R Z2718 u124 124),(R (R Z5381 u106 106) u127 127),(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z202 65),(R u32 (R u15 Z1561 15) 32),(R (R Z3233 u59 59) u64 64),(R (R Z5872 u124 124) u127 127)⟩,⟨(R u4 Z548 4),Z1940,Z3733,(R (R (R Z7289 u46 46) u64 64) u128 128)⟩,⟨(R u1 Z814 1),(R u47 Z2407 47),(R (R Z4823 u78 78) u124 124),(R (R (R Z7765 u46 46) u64 64) u128 128)⟩,⟨Z1182,(R u53 Z2755 53),(R (R Z5551 u107 107) u109 109),Z1182⟩⟩,⟨⟨Z304,(R (R u32 Z1630 32) u64 64),Z3385,(R (R Z6900 u64 64) u128 128)⟩,⟨(R u15 Z603 15),Z2010,Z3830,(R (R Z7361 u64 64) u128 128)⟩,⟨(R u4 Z978 4),(R u47 Z2461 47),(R (R Z4876 u78 78) u109 109),(R u4 Z978 4)⟩,⟨Z1313,(R u53 Z2808 53),(R (R Z5706 u124 124) u127 127),Z1313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1339 u89 89) u122 122),(R u53 Z2821 53),(R (R Z5724 u107 107) u127 127)⟩,⟨(R Z332 u79 79),(R u65 Z1692 65),Z3425,(R Z6928 u46 46)⟩,⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z2028 u111 111),Z3854,(R (R Z7387 u64 64) u128 128)⟩,⟨(R u4 Z989 4),(R Z2502 u111 111),(R (R Z4893 u78 78) u127 127),(R u4 Z989 4)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1470,(R (R u57 Z2929 57) u59 59),(R (R Z5785 u106 106) u127 127)⟩,⟨(R u68 Z371 68),Z1818,Z3594,Z7053⟩,⟨(R u15 Z706 15),(R u57 Z2086 57),Z3881,(R (R Z7482 u64 64) u128 128)⟩,⟨(R u86 Z1103 86),(R Z2635 u59 59),(R Z5303 u115 115),(R u86 Z1103 86)⟩⟩,⟨⟨(R u68 Z167 68),(R u32 Z1513 32),(R u57 (R u53 Z3122 53) 57),(R (R Z5822 u109 109) u127 127)⟩,⟨Z461,Z1871,Z3690,(R (R Z7172 u64 64) u128 128)⟩,⟨(R u15 Z722 15),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R Z4646 u109 109) u127 127),(R (R Z7704 u64 64) u128 128)⟩,⟨Z1137,(R u53 Z2729 53),(R (R Z5396 u109 109) u127 127),Z1137⟩⟩,⟨⟨(R u65 Z213 65),(R u91 Z1590 91),Z3351,(R (R Z6778 u64 64) u128 128)⟩,⟨(R u68 Z574 68),Z1959,Z3756,(R Z7303 u46 46)⟩,⟨Z873,(R u47 Z2413 47),(R (R Z4848 u78 78) u127 127),(R (R (R Z7793 u46 46) u64 64) u128 128)⟩,⟨Z1215,(R u117 Z2780 117),(R Z5576 u127 127),Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u91 Z1384 91),Z2859,(R (R Z5731 u109 109) u127 127)⟩,⟨(R u4 Z340 4),Z1724,Z3458,(R (R Z6945 u64 64) u128 128)⟩,⟨Z655,Z2052,Z3861,(R (R Z7397 u64 64) u128 128)⟩,⟨(R u68 Z1008 68),(R Z2506 u128 128),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u68 Z1008 68)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1481,(R u57 Z2950 57),(R (R Z5790 u107 107) u109 109)⟩,⟨(R u68 Z378 68),(R u4 Z1833 4),Z3614,(R Z7064 u46 46)⟩,⟨(R u15 Z710 15),Z2151,(R (R Z4047 u78 78) u127 127),(R (R Z7530 u64 64) u128 128)⟩,⟨(R u86 Z1115 86),Z2671,Z5338,(R u86 Z1115 86)⟩⟩,⟨⟨(R u68 Z171 68),(R u86 Z1535 86),(R Z3180 u64 64),(R (R (R Z5836 u109 109) u124 124) u127 127)⟩,⟨(R (R Z488 u78 78) u106 106),(R u117 Z1903 117),Z3710,(R (R Z7201 u64 64) u128 128)⟩,⟨Z758,Z2388,(R (R Z4783 u78 78) u127 127),(R (R (R Z7729 u46 46) u64 64) u128 128)⟩,⟨Z1164,(R u117 Z2737 117),(R (R Z5416 u124 124) u127 127),Z1164⟩⟩,⟨⟨Z243,(R u32 Z1614 32),Z3357,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u68 Z586 68),Z1973,Z3778,(R (R Z7331 u64 64) u128 128)⟩,⟨(R u86 Z908 86),(R u47 (R u15 Z2417 15) 47),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128)⟩,⟨Z1288,(R u117 Z2784 117),(R (R Z5671 u106 106) u127 127),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1394,(R Z2906 u128 128),(R (R (R Z5753 u106 106) u107 107) u109 109)⟩,⟨(R u4 Z347 4),(R Z1760 u106 106),Z3501,(R (R Z6991 u64 64) u128 128)⟩,⟨Z663,Z2059,Z3873,(R (R Z7443 u64 64) u128 128)⟩,⟨(R u68 Z1016 68),Z2573,Z5223,(R u68 Z1016 68)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z1500,(R u57 Z2954 57),(R (R Z5794 u107 107) u109 109)⟩,⟨(R u65 Z418 65),(R u4 Z1838 4),Z3619,(R (R Z7081 u64 64) u128 128)⟩,⟨(R u47 (R u15 Z714 15) 47),(R u47 Z2196 47),(R Z4483 u109 109),(R (R Z7642 u64 64) u128 128)⟩,⟨(R u86 Z1120 86),(R (R Z2714 u115 115) u124 124),(R Z5365 u109 109),(R u86 Z1120 86)⟩⟩,⟨⟨(R u1 Z176 1),(R u32 Z1555 32),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z5868 u115 115) u127 127)⟩,⟨(R Z517 u27 27),(R Z1919 u109 109),Z3726,(R Z7261 u46 46)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R u47 Z2403 47),(R (R Z4798 u78 78) u127 127),(R (R Z7753 u64 64) u128 128)⟩,⟨Z1177,(R u117 Z2745 117),(R Z5541 u127 127),Z1177⟩⟩,⟨⟨(R u86 Z264 86),(R u32 Z1623 32),Z3376,(R (R (R Z6880 u46 46) u64 64) u128 128)⟩,⟨(R u68 Z592 68),(R u47 Z1985 47),Z3806,(R Z7349 u46 46)⟩,⟨(R Z966 u115 115),(R u47 (R u15 Z2421 15) 47),(R (R (R Z4868 u78 78) u107 107) u109 109),(R Z966 u115 115)⟩,⟨Z1305,(R u117 (R u86 Z2789 86) 117),(R (R Z5684 u109 109) u124 124),Z1305⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z1418 u27 27),(R Z2911 u128 128),(R (R Z5773 u106 106) u127 127)⟩,⟨(R u68 Z361 68),(R Z1764 u106 106),Z3586,(R (R Z7008 u64 64) u128 128)⟩,⟨(R Z675 u46 46),Z2076,Z3877,(R (R Z7460 u64 64) u128 128)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z2585,(R (R Z5291 u109 109) u127 127),(R u117 (R u86 Z1053 86) 117)⟩⟩,⟨⟨(R u4 Z158 4),Z1506,(R (R Z3074 u59 59) u64 64),(R (R Z5813 u107 107) u127 127)⟩,⟨Z446,(R u68 Z1859 68),Z3644,(R (R Z7144 u64 64) u128 128)⟩,⟨(R u47 (R u15 Z718 15) 47),Z2256,(R (R Z4592 u107 107) u109 109),(R (R Z7677 u64 64) u128 128)⟩,⟨(R u86 Z1127 86),(R u53 Z2721 53),(R (R Z5382 u107 107) u109 109),(R u86 Z1127 86)⟩⟩,⟨⟨(R u65 Z206 65),(R u32 Z1562 32),Z3317,(R Z6727 u46 46)⟩,⟨(R u4 Z554 4),(R Z1945 u46 46),Z3737,(R (R Z7292 u64 64) u128 128)⟩,⟨(R u1 Z817 1),(R u47 (R u15 Z2408 15) 47),(R Z4824 u78 78),(R (R Z7768 u64 64) u128 128)⟩,⟨(R u32 Z1191 32),(R u53 Z2756 53),(R Z5562 u109 109),(R u32 Z1191 32)⟩⟩,⟨⟨Z317,(R (R u32 Z1632 32) u64 64),Z3413,Z6907⟩,⟨Z609,Z2013,Z3833,Z7364⟩,⟨(R u4 Z982 4),Z2491,(R (R Z4879 u78 78) u109 109),(R u4 Z982 4)⟩,⟨Z1326,(R u53 Z2810 53),(R Z5707 u127 127),Z1326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u91 Z1372 91),(R u117 Z2835 117),(R Z5725 u109 109)⟩,⟨Z334,Z1712,Z3428,(R (R Z6931 u64 64) u128 128)⟩,⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z2029 u111 111),Z3858,(R Z7388 u46 46)⟩,⟨(R u4 Z990 4),(R (R Z2503 u111 111) u128 128),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u4 Z990 4)⟩⟩,⟨⟨(R u4 (R u1 Z89 1) 4),Z1471,(R u57 Z2947 57),(R (R (R Z5787 u106 106) u124 124) u127 127)⟩,⟨(R u68 Z372 68),(R u4 Z1822 4),Z3595,Z7057⟩,⟨(R u15 Z707 15),(R u57 Z2089 57),Z3882,(R (R (R Z7485 u46 46) u64 64) u128 128)⟩,⟨(R u86 Z1105 86),Z2666,(R (R Z5304 u115 115) u124 124),(R u86 Z1105 86)⟩⟩,⟨⟨(R u68 Z168 68),(R u32 Z1516 32),(R u57 (R u53 Z3123 53) 57),(R (R Z5827 u109 109) u127 127)⟩,⟨Z462,(R u53 Z1879 53),Z3691,(R Z7184 u46 46)⟩,⟨(R u47 (R u15 Z723 15) 47),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R Z4647 u109 109) u127 127),(R (R Z7711 u64 64) u128 128)⟩,⟨Z1158,(R u53 Z2732 53),(R Z5402 u127 127),Z1158⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z1603 u79 79) u96 96) u127 127),Z3352,(R (R Z6792 u64 64) u128 128)⟩,⟨(R u68 Z577 68),Z1961,Z3763,(R (R Z7306 u64 64) u128 128)⟩,⟨Z879,(R u47 (R u15 Z2414 15) 47),(R (R Z4851 u78 78) u109 109),(R (R Z7796 u64 64) u128 128)⟩,⟨Z1218,(R u117 Z2781 117),(R Z5583 u127 127),Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u123 (R u91 Z1386 91) 123),Z2865,(R Z5737 u127 127)⟩,⟨(R u4 Z341 4),Z1726,Z3489,(R (R Z6970 u64 64) u128 128)⟩,⟨Z657,Z2055,Z3862,(R Z7407 u46 46)⟩,⟨(R u68 Z1010 68),(R u57 (R u53 Z2512 53) 57),(R (R Z4903 u78 78) u127 127),(R u68 Z1010 68)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z1495 u89 89) u125 125),(R u57 Z2951 57),(R (R (R Z5791 u107 107) u109 109) u115 115)⟩,⟨(R u68 Z379 68),(R u4 Z1834 4),Z3615,(R (R Z7067 u64 64) u128 128)⟩,⟨(R u15 Z711 15),(R Z2157 u46 46),(R Z4309 u127 127),(R (R Z7577 u64 64) u128 128)⟩,⟨(R u86 Z1116 86),Z2677,(R Z5339 u127 127),(R u86 Z1116 86)⟩⟩,⟨⟨(R u68 Z172 68),(R u86 Z1544 86),(R (R Z3181 u46 46) u64 64),(R (R Z5837 u109 109) u127 127)⟩,⟨(R (R Z491 u78 78) u106 106),(R u117 Z1907 117),Z3712,(R (R Z7237 u64 64) u128 128)⟩,⟨(R u15 Z760 15),(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z4785 u78 78),(R (R Z7732 u64 64) u128 128)⟩,⟨Z1165,(R u117 Z2740 117),(R Z5417 u127 127),Z1165⟩⟩,⟨⟨(R Z249 u22 22),(R u32 Z1617 32),Z3359,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u68 Z587 68),Z1974,Z3780,(R Z7339 u46 46)⟩,⟨Z914,(R u47 Z2418 47),(R (R Z4864 u78 78) u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128)⟩,⟨Z1291,(R u117 (R u86 Z2786 86) 117),(R (R Z5672 u107 107) u109 109),Z1291⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u32 Z1407 32),Z2908,(R (R (R Z5760 u106 106) u107 107) u127 127)⟩,⟨(R u4 Z351 4),Z1761,Z3550,(R Z6997 u46 46)⟩,⟨Z664,Z2064,Z3874,(R Z7449 u46 46)⟩,⟨(R u53 Z1038 53),Z2576,(R Z5234 u127 127),(R u53 Z1038 53)⟩⟩,⟨⟨(R u4 Z154 4),(R u32 Z1501 32),(R u57 Z2955 57),(R (R (R Z5795 u107 107) u109 109) u127 127)⟩,⟨(R u65 Z424 65),(R u68 Z1848 68),Z3620,(R (R Z7117 u64 64) u128 128)⟩,⟨(R u47 (R u15 Z715 15) 47),Z2242,(R (R Z4585 u106 106) u127 127),(R (R Z7651 u64 64) u128 128)⟩,⟨(R u86 Z1123 86),(R (R Z2716 u115 115) u124 124),(R Z5372 u127 127),(R u86 Z1123 86)⟩⟩,⟨⟨(R u1 Z180 1),(R u32 (R u15 Z1556 15) 32),(R (R Z3208 u125 125) u128 128),(R (R Z5870 u124 124) u127 127)⟩,⟨(R (R Z541 u79 79) u107 107),Z1924,Z3727,(R (R Z7264 u64 64) u128 128)⟩,⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R u47 Z2404 47),(R (R Z4818 u78 78) u109 109),(R (R Z7758 u64 64) u128 128)⟩,⟨Z1178,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z5543 u106 106) u109 109),Z1178⟩⟩,⟨⟨(R u86 Z270 86),(R (R u32 Z1628 32) u64 64),Z3382,(R (R Z6883 u64 64) u128 128)⟩,⟨Z599,(R u47 Z1986 47),Z3823,(R (R Z7352 u64 64) u128 128)⟩,⟨Z970,Z2454,(R (R Z4869 u78 78) u107 107),Z970⟩,⟨Z1310,Z2806,(R (R Z5686 u109 109) u127 127),Z1310⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z1446 u96 96) u124 124),(R u57 Z2918 57),(R (R Z5778 u106 106) u127 127)⟩,⟨(R u68 Z365 68),Z1782,Z3589,(R (R Z7015 u64 64) u128 128)⟩,⟨(R Z676 u46 46),Z2078,Z3878,(R Z7464 u46 46)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z2602,(R Z5298 u115 115),(R u117 (R u86 Z1058 86) 117)⟩⟩,⟨⟨(R u68 Z164 68),Z1507,(R (R Z3075 u59 59) u64 64),(R (R (R Z5815 u107 107) u124 124) u127 127)⟩,⟨Z452,(R u68 Z1860 68),Z3671,(R (R Z7162 u64 64) u128 128)⟩,⟨(R u15 Z719 15),Z2264,(R (R Z4618 u107 107) u127 127),(R (R Z7681 u64 64) u128 128)⟩,⟨(R u86 Z1128 86),(R u53 Z2724 53),(R (R Z5389 u107 107) u127 127),(R u86 Z1128 86)⟩⟩,⟨⟨(R u65 Z207 65),(R u32 (R u15 Z1563 15) 32),Z3331,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u4 Z560 4),(R Z1949 u46 46),Z3738,Z7298⟩,⟨(R u65 Z840 65),(R u47 Z2409 47),(R (R Z4825 u78 78) u127 127),(R (R Z7775 u64 64) u128 128)⟩,⟨(R Z1205 u22 22),(R u53 Z2758 53),(R (R Z5563 u109 109) u124 124),(R Z1205 u22 22)⟩⟩,⟨⟨(R Z328 u79 79),Z1659,Z3417,(R Z6913 u46 46)⟩,⟨(R u15 Z615 15),(R Z2024 u111 111),Z3837,(R (R Z7369 u64 64) u128 128)⟩,⟨(R u4 Z984 4),Z2493,(R (R (R Z4880 u78 78) u109 109) u124 124),(R u4 Z984 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u53 Z2817 53),(R (R Z5709 u106 106) u109 109),(R (R Z1336 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u91 Z1373 91),(R u117 Z2836 117),(R (R Z5729 u109 109) u124 124)⟩,⟨(R u4 Z335 4),Z1718,Z3451,Z6937⟩,⟨Z653,Z2030,Z3859,(R (R Z7391 u64 64) u128 128)⟩,⟨(R u68 Z999 68),(R (R Z2504 u111 111) u128 128),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u68 Z999 68)⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1472,(R u57 Z2948 57),(R (R Z5788 u106 106) u127 127)⟩,⟨(R u68 Z373 68),(R u4 Z1827 4),Z3596,Z7058⟩,⟨(R u15 Z708 15),(R u57 Z2095 57),Z3883,(R (R Z7488 u64 64) u128 128)⟩,⟨(R u86 Z1107 86),Z2667,(R Z5312 u127 127),(R u86 Z1107 86)⟩⟩,⟨⟨(R u68 Z169 68),Z1519,Z3158,(R (R Z5832 u109 109) u124 124)⟩,⟨Z464,(R u53 Z1885 53),Z3696,(R (R Z7187 u64 64) u128 128)⟩,⟨(R u47 (R u15 Z724 15) 47),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R Z4648 u109 109) u127 127),(R (R Z7722 u64 64) u128 128)⟩,⟨Z1162,(R u53 Z2735 53),(R Z5407 u127 127),Z1162⟩⟩,⟨⟨Z228,(R u32 Z1611 32),Z3353,(R (R Z6828 u64 64) u128 128)⟩,⟨(R u68 Z581 68),Z1963,Z3775,(R Z7316 u46 46)⟩,⟨(R Z885 u22 22),(R u47 Z2415 47),(R Z4852 u78 78),(R (R (R Z7814 u46 46) u64 64) u128 128)⟩,⟨(R Z1233 u96 96),(R u117 Z2782 117),(R Z5586 u127 127),(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u123 (R u91 Z1387 91) 123),Z2878,(R (R Z5751 u124 124) u127 127)⟩,⟨(R u4 Z345 4),Z1729,Z3491,(R (R Z6981 u64 64) u128 128)⟩,⟨Z658,Z2056,Z3866,(R Z7430 u46 46)⟩,⟨(R u68 Z1012 68),(R u57 (R u53 Z2518 53) 57),(R Z5200 u109 109),(R u68 Z1012 68)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z1498 u89 89) u125 125),(R u57 Z2952 57),(R (R Z5792 u107 107) u109 109)⟩,⟨(R u1 Z389 1),(R u4 Z1836 4),Z3616,Z7068⟩,⟨(R u47 (R u15 Z712 15) 47),(R Z2159 u46 46),(R Z4311 u127 127),(R (R Z7587 u64 64) u128 128)⟩,⟨(R u86 Z1118 86),Z2680,(R Z5355 u109 109),(R u86 Z1118 86)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z1549 u78 78) u96 96),(R (R Z3182 u46 46) u64 64),(R (R Z5851 u124 124) u127 127)⟩,⟨(R (R Z492 u78 78) u106 106),(R u117 Z1909 117),Z3713,(R Z7253 u46 46)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R Z4791 u78 78) u109 109),(R (R Z7740 u64 64) u128 128)⟩,⟨Z1169,(R u117 Z2741 117),(R Z5524 u109 109),Z1169⟩⟩,⟨⟨(R Z251 u22 22),(R u32 Z1618 32),Z3373,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u68 Z589 68),Z1975,Z3782,(R (R Z7342 u64 64) u128 128)⟩,⟨Z917,(R u47 (R u15 Z2419 15) 47),(R (R (R Z4865 u78 78) u106 106) u124 124),Z917⟩,⟨Z1296,(R u117 Z2787 117),(R (R Z5679 u107 107) u127 127),Z1296⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z1409,(R Z2909 u128 128),(R (R Z5764 u106 106) u109 109)⟩,⟨(R u4 Z352 4),(R Z1762 u106 106),Z3563,(R (R Z7000 u64 64) u128 128)⟩,⟨Z666,Z2070,Z3875,(R (R Z7452 u64 64) u128 128)⟩,⟨(R u53 Z1041 53),Z2581,(R Z5257 u127 127),(R u53 Z1041 53)⟩⟩,⟨⟨(R u4 Z156 4),(R u32 Z1503 32),(R u57 Z2956 57),(R (R Z5801 u107 107) u127 127)⟩,⟨(R (R Z436 u89 89) u105 105),(R u68 Z1853 68),Z3635,(R (R Z7127 u64 64) u128 128)⟩,⟨(R u15 Z716 15),Z2245,(R (R Z4587 u106 106) u127 127),(R (R Z7659 u64 64) u128 128)⟩,⟨(R u86 Z1125 86),(R (R Z2717 u115 115) u124 124),(R (R Z5379 u106 106) u124 124),(R u86 Z1125 86)⟩⟩,⟨⟨(R u1 Z181 1),(R u32 Z1557 32),(R (R Z3209 u122 122) u125 125),(R Z5871 u127 127)⟩,⟨Z546,Z1937,Z3729,(R (R Z7282 u64 64) u128 128)⟩,⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R u47 (R u15 Z2405 15) 47),(R Z4822 u78 78),(R (R Z7762 u64 64) u128 128)⟩,⟨Z1179,(R u53 Z2754 53),(R (R Z5550 u106 106) u127 127),Z1179⟩⟩,⟨⟨(R Z276 u78 78),(R (R u32 Z1629 32) u64 64),Z3384,(R Z6897 u46 46)⟩,⟨(R u15 Z602 15),Z2007,Z3829,(R Z7358 u46 46)⟩,⟨(R u4 Z976 4),(R u47 Z2459 47),(R (R (R Z4875 u78 78) u107 107) u127 127),(R u4 Z976 4)⟩,⟨Z1311,(R u53 Z2807 53),(R Z5704 u127 127),Z1311⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z1447,(R u57 Z2927 57),(R (R (R Z5782 u106 106) u115 115) u127 127)⟩,⟨(R u68 Z366 68),Z1787,Z3591,(R (R (R Z7033 u46 46) u64 64) u128 128)⟩,⟨(R Z677 u46 46),Z2081,Z3879,(R (R Z7467 u64 64) u128 128)⟩,⟨(R u117 Z1064 117),(R (R Z2608 u113 113) u122 122),Z5299,(R u117 Z1064 117)⟩⟩,⟨⟨(R u68 Z165 68),Z1510,(R u57 (R u53 Z3110 53) 57),(R (R Z5816 u107 107) u127 127)⟩,⟨Z453,(R u68 Z1863 68),Z3675,(R (R Z7166 u64 64) u128 128)⟩,⟨(R u47 (R u15 Z720 15) 47),Z2266,(R (R Z4620 u107 107) u127 127),(R (R (R Z7684 u46 46) u64 64) u128 128)⟩,⟨Z1129,(R u53 Z2725 53),(R Z5393 u109 109),Z1129⟩⟩,⟨⟨(R u65 Z208 65),Z1568,Z3337,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u4 Z561 4),Z1951,Z3739,Z7299⟩,⟨(R u65 Z843 65),(R u47 (R u15 Z2410 15) 47),(R (R Z4841 u78 78) u109 109),(R (R Z7786 u64 64) u128 128)⟩,⟨(R u86 Z1211 86),(R u53 Z2759 53),(R (R Z5565 u109 109) u127 127),(R u86 Z1211 86)⟩⟩,⟨⟨(R Z329 u79 79),(R u1 Z1663 1),Z3422,(R (R Z6916 u64 64) u128 128)⟩,⟨(R (R Z646 u78 78) u79 79),(R Z2025 u111 111),Z3839,(R Z7373 u46 46)⟩,⟨(R u4 Z986 4),Z2495,(R (R (R Z4882 u78 78) u109 109) u127 127),(R u4 Z986 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u53 Z2818 53),(R (R Z5716 u106 106) u127 127),(R (R Z1337 u89 89) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p11768 ok11768)
