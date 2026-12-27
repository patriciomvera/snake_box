import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27666 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 9371783753541599313964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 1022413882503069718) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 8191327237512327004198) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3473785) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 9371927873127721943092) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989003) (lf 855785090914435128) (lf 14966989003) (lf 14966989003)) (lf 7315497005)) (node (node (lf 12013707411) (lf 1080966172666970119) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 123158993305676) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 6936714439023520940044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7852564533)) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 126459138850916) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 8191048005539336503318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512069) (lf 1022420479841370138) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 7674701319752812838968) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7453250302387237781643) (lf 10603642887) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91276186993368266130636814) (lf 963872580610506806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071971074081079438) (lf 1130517868296405052) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1974511)) (node (node (lf 10256632912558071889926) (lf 125353386082388) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 1026940568519524436) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 8191246158425383026700) (lf 119311441649815) (lf 119311441649815)) (lf 139654554501334)) (node (node (lf 120958896734348) (lf 125354929586230) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819325103) (lf 1022408384273760268) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701911) (lf 8191246163922941165590) (lf 69825498701911) (lf 69825498701911)) (lf 3244321))) (node (node (node (lf 122887) (lf 3375457) (lf 122887) (lf 122887)) (node (lf 12416524453) (lf 95665565368366) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 855774095798157348) (lf 1794251) (lf 1794251)) (node (lf 8121098281) (lf 8191246184813662093372) (lf 8121098281) (lf 8121098281))) (node (node (lf 96217938927759) (lf 11543085061) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 125352379449398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 1022438074846249028) (lf 16174948557) (lf 16174948557)) (lf 16175177905)) (node (node (lf 5972893719) (lf 14630469639) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855638) (lf 17046683732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 7674638246268285353998) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544365527102)) (node (node (lf 158336117047312) (lf 14362591318) (lf 158336117047312) (lf 158336117047312)) (node (lf 1548473) (lf 1022398488803180558) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 6789194542823244169252) (lf 17114587351) (lf 17114587351)) (lf 3457325))) (node (node (node (lf 335897) (lf 3375473) (lf 335897) (lf 335897)) (node (lf 12550758539) (lf 1144013269854765108) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 1022435873809694758) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941707) (lf 7969930297422576746566) (lf 1941707) (lf 1941707))) (node (node (lf 663569) (lf 12080685108) (lf 663569) (lf 663569)) (node (lf 11879702673) (lf 123157785346106) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 1022438076188426328) (lf 6107586579) (lf 6107586579)) (lf 2056439)) (node (node (lf 50031738707979) (lf 15301910628) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576115739) (lf 123159932829786) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 8191029990041315360788) (lf 52232909905995) (lf 52232909905995)) (lf 3383707)) (node (node (lf 55528894308389) (lf 16107421808) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 1022408384810631188) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 8117360117232259432486) (lf 123710025179345) (lf 123710025179345)) (lf 3391803)))) (node (node (node (node (lf 286727) (lf 3440973) (lf 286727) (lf 286727)) (node (lf 30239724199971) (lf 94566053740588) (lf 30239724199971) (lf 30239724199971)) (node (lf 15503909063) (lf 1022425977131155478) (lf 15503909063) (lf 15503909063)) (node (lf 107598678076771388835266596) (lf 8191201142220318539824) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 8855464075059188760628) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 1022431476971077688) (lf 14027382927) (lf 14027382927)) (lf 15906676941)) (node (node (lf 14161207443) (lf 1144016568389681159) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 125358016593996) (lf 33538930286629) (lf 33538930286629)) (node (lf 65427317923927) (lf 6936768482219049484300) (lf 65427317923927) (lf 65427317923927)) (lf 8121147495)) (node (node (lf 14832328853) (lf 94568603631660) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 131956831289446) (lf 12685107381) (lf 12685107381)) (node (lf 53332555817045) (lf 8191102048734865047574) (lf 53332555817045) (lf 53332555817045)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3178841) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 8412526041208705155118) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022431474957811738) (lf 14564270277) (lf 14564270277)) (node (lf 9076870067985174806694) (lf 8117450199120411656248) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 126454441500774) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 12482723894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 1022439173821022268) (lf 1712209) (lf 1712209)) (lf 16040911023)) (node (node (lf 118207768879251) (lf 1089620) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 15033172052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 8117540246923703418892) (lf 135804653068439) (lf 135804653068439)) (lf 8120901689)) (node (node (lf 105014032031887) (lf 12483543098) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 1022420478901846028) (lf 17114325167) (lf 17114325167)) (node (lf 15101321435) (lf 8191327228716233981974) (lf 15101321435) (lf 15101321435)) (lf 3391779))) (node (node (node (lf 1171591) (lf 3375461) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 117659421818926) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1022431475628900388) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 8191327249606954909756) (lf 893027) (lf 893027))) (node (node (lf 10671480971) (lf 95661135872007) (lf 10671480971) (lf 10671480971)) (node (lf 62125695688745) (lf 1144040757645852726) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948497) (lf 1022435875957178438) (lf 16174948497) (lf 16174948497)) (lf 958563)) (node (node (lf 466969) (lf 1026943869403299936) (lf 466969) (lf 466969)) (node (lf 66524279136309) (lf 8486529212276024311894) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 7969822180245194080270) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089201)) (node (node (lf 158336117047312) (lf 1080983767940464730) (lf 158336117047312) (lf 158336117047312)) (node (lf 4765294659) (lf 1022408384407977998) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194654) (lf 6936804524210208047140) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244337))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 26941055082509) (lf 1008905279020630068) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1022418282294476848) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 8191345275000580702288) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 102258474139655) (lf 14026940559) (lf 14026940559)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1022439175968505948) (lf 14698569923) (lf 14698569923)) (lf 2056419)) (node (node (lf 10671579275) (lf 15436144742) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 131956025983066) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 8117306064141126238228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260681)) (node (node (lf 88255274414891845003001860) (lf 783720896786710572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 855765299705135124) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305049) (lf 8191183122324250886182) (lf 15101305049) (lf 15101305049)) (lf 3195197)))) (node (node (node (node (lf 548875) (lf 3244369) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 117659287601196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1022435872735952918) (lf 5436416071) (lf 5436416071)) (node (lf 1062975421309026468) (lf 8117504237917893689392) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486540) (lf 8855473082258443518004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966939847) (lf 1022438074040942648) (lf 14966939847) (lf 14966939847)) (lf 7584211047)) (node (node (lf 1220629) (lf 1035940073541779532) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 131955086458956) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 6936804511016068513804) (lf 52232641372183) (lf 52232641372183)) (lf 8523800663)) (node (node (lf 12684796045) (lf 11678236718) (lf 12684796045) (lf 12684796045)) (node (lf 1548461) (lf 139654083887216) (lf 1548461) (lf 1548461)) (node (lf 123709890977997) (lf 8117396137233185439766) (lf 123709890977997) (lf 123709890977997)) (lf 3277079))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 335909) (lf 1035923578652377134) (lf 335909) (lf 335909)) (node (lf 6107537483) (lf 1022438072027676698) (lf 6107537483) (lf 6107537483)) (node (lf 7584145481) (lf 8191291218610912624696) (lf 7584145481) (lf 7584145481))) (node (node (lf 13758505101) (lf 1294341) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155279) (lf 688182) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418129) (lf 1022431477373730878) (lf 62127843418129) (lf 62127843418129)) (lf 1974385)) (node (node (lf 7895918115861830975622) (lf 1035945571099918422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638441930803) (lf 125352379449428) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002144061571222) (lf 8117243010447808053262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007675)) (node (node (lf 122606218043535) (lf 123155906297940) (lf 122606218043535) (lf 122606218043535)) (node (lf 140200551866527) (lf 1022425976460066828) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114603743) (lf 8191210137324945391642) (lf 17114603743) (lf 17114603743)) (lf 3260709))) (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 8486529190285791756334) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 1022413883576811558) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 8117504245614475083838) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 981880385338818606) (lf 1140973581) (lf 1140973581)) (node (lf 11215841098488869093392) (lf 139646433427510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 1022435876628267088) (lf 132505178579089) (lf 132505178579089)) (lf 811091)) (node (node (lf 12416393367) (lf 15033475168) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1035945570093285462) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123159866687640) (lf 7305793436785970806798) (lf 123159866687640) (lf 123159866687640)) (lf 3162371)) (node (node (lf 11476967587) (lf 1026943870946803808) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1022424877082640398) (lf 14161584323) (lf 14161584323)) (node (lf 6510338137) (lf 8117396144929766834212) (lf 6510338137) (lf 6510338137)) (lf 3424565))) (node (node (node (lf 1384581) (lf 3473779) (lf 1384581) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 12080283700) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629901) (lf 1022424879364341808) (lf 130306960629901) (lf 130306960629901)) (lf 2056395)) (node (node (lf 936845489248256140) (lf 442373) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 963882476215369804) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 7969633027961332547596) (lf 51133264076869) (lf 51133264076869)) (lf 1859763)) (node (node (lf 14698111123) (lf 16107233392) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 8855464099248444571744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 7969822183543728963604) (lf 122610379350227) (lf 122610379350227)) (lf 3195149)) (node (node (lf 125906229436579) (lf 7527082324569524437036) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 1130517865612050452) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859683) (lf 7969849215037097885734) (lf 1859683) (lf 1859683)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 783718705347707014) (lf 123156845821996) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 598085) (lf 1022407285701640218) (lf 598085) (lf 598085)) (node (lf 6912794663) (lf 7231970454783723536440) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 126452897726469) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 131953475846196) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040648847) (lf 855787289937690684) (lf 16040648847) (lf 16040648847)) (lf 7449927727)) (node (node (lf 12147925139) (lf 13691297868) (lf 12147925139) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 1035945568885194836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110882003) (lf 7969840193544191967244) (lf 122610110882003) (lf 122610110882003)) (lf 7986667575)) (node (node (lf 103364428988556) (lf 981883685417205812) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216705591) (lf 1022398488668962828) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160135155916) (lf 7674701301061115166742) (lf 123160135155916) (lf 123160135155916)) (lf 3195163))) (node (node (node (lf 1220741) (lf 3490139) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 837765196256067630) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 792723701014855716) (lf 13758980291) (lf 13758980291)) (node (lf 8121098341) (lf 7674701321951836094524) (lf 8121098341) (lf 8121098341))) (node (node (lf 1215980696489771014) (lf 1026915279751708679) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7010555477762724118670) (lf 1144031961552699446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716465226405969936) (lf 999903577525436478) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 65425170178103) (lf 15435874388) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 8117306060842591354894) (lf 1777753) (lf 1777753)) (lf 2089087)) (node (node (lf 999903581552459926) (lf 981902377114878038) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819308721) (lf 1022435872064864268) (lf 12819308721) (lf 12819308721)) (node (lf 122610245099679) (lf 8191327230915257237530) (lf 122610245099679) (lf 122610245099679)) (lf 3309863))) (node (node (node (lf 598023) (lf 3391851) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 11677925422) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947084) (lf 1022424878693253158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 8191345265104976052286) (lf 614443) (lf 614443))) (node (node (lf 139277) (lf 11678048302) (lf 139277) (lf 139277)) (node (lf 97318524526761) (lf 12482936890) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1130524466708447312) (lf 6107603027) (lf 6107603027)) (lf 2056437)) (node (node (lf 14564139161) (lf 1035953267681312868) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 14362280022) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794139) (lf 8117504219226196017166) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 12013887651) (lf 125354929750116) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1022438071222370318) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510288977) (lf 8191210142822503530532) (lf 6510288977) (lf 6510288977)) (lf 3211577))) (node (node (node (lf 1646737) (lf 3375481) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 117659824472116) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1022435874480783408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194637)) (node (node (lf 1812127763) (lf 139646903238710) (lf 1812127763) (lf 1812127763)) (node (lf 3959840787) (lf 13690896460) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 7969669056758351577100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121131109)) (node (node (lf 102815008776339) (lf 983047) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 122610245066907) (lf 8191210134026410508308) (lf 122610245066907) (lf 122610245066907)) (lf 3162383)) (node (node (lf 125906229502117) (lf 1144008871808253996) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1130525562193559572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811043) (lf 8191246172719034187814) (lf 811043) (lf 811043)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 8412526040113757855876) (lf 112161729380396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430036163) (lf 1022418280549646358) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 8191345251910836518950) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 130304812916909) (lf 123157382692916) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415695) (lf 1022421581366280248) (lf 14027415695) (lf 14027415695)) (lf 16175177957)) (node (node (lf 14161191059) (lf 12482723845) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8486529206778466173004) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8191093036038052151308) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 8043618172539877081226) (lf 17046683655) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 131956697071716) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 8191093041535610290198) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 1022421579353014298) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365720846502) (lf 8117423177522647384120) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 10604290132) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169894) (lf 981886979388424246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065159822) (lf 972880880249536572) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194287)) (node (node (lf 10256777027746147745798) (lf 126452897726548) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 14630469716) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976631447) (lf 7969930265536739541004) (lf 122609976631447) (lf 122609976631447)) (lf 8121147481)) (node (node (lf 87421577519247) (lf 131951999451190) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 1022413881831981068) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451415) (lf 8117504223624242528278) (lf 69825364451415) (lf 69825364451415)) (lf 3277089))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 11677630510) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 1022421580024102948) (lf 1663115) (lf 1663115)) (node (lf 13282196226605658472488) (lf 7969930291925018607676) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10671497359) (lf 11543814188) (lf 10671497359) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 15301640246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 1022439174357893188) (lf 15101206729) (lf 15101206729)) (lf 132507057660081)) (node (node (lf 204821) (lf 14630838362) (lf 204821) (lf 204821)) (node (lf 93696104730989123407757334) (lf 8265123247394833252438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 8117360104038119899150) (lf 53332287332377) (lf 53332287332377)) (lf 115457101795695841518534718)) (node (node (lf 19328139288) (lf 1144031963700510806) (lf 19328139288) (lf 19328139288)) (node (lf 1548465) (lf 1022399588314824718) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 6936768495413189017636) (lf 14967038111) (lf 14967038111)) (lf 3457327))) (node (node (node (lf 598057) (lf 3408241) (lf 598057) (lf 598057)) (node (lf 6862972516324592599178) (lf 102266661453876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 1022438072832983078) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 8191345269503022563398) (lf 1941675) (lf 1941675))) (node (node (lf 5436219409) (lf 12080021511) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8486529196882861523002) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 1130524467245318232) (lf 14698602707) (lf 14698602707)) (lf 2023651)) (node (node (lf 1270046982567772170) (lf 15301640199) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 8486529214475047567450) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909840411) (lf 6493992585651732906004) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 55528894341157) (lf 1294456) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 1022413882368851988) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101321433) (lf 8191147093527231856678) (lf 15101321433) (lf 15101321433)) (lf 3440955)))) (node (node (node (node (lf 548871) (lf 3457357) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 11543412780) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 1022431474689376278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307497435301) (lf 8117423173124600873008) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1026919679140855860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 1130517868027969592) (lf 16040845521) (lf 16040845521)) (lf 15906676909)) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 8855473095452583051340) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 7010555458514021908492) (lf 52232775720983) (lf 52232775720983)) (lf 8121147479)) (node (node (lf 12684845197) (lf 11544018988) (lf 12684845197) (lf 12684845197)) (node (lf 12685107373) (lf 15436021862) (lf 12685107373) (lf 12685107373)) (node (lf 53332555817037) (lf 8191147084731138834454) (lf 53332555817037) (lf 53332555817037)) (lf 3162391))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 335911) (lf 98967723868206) (lf 335911) (lf 335911)) (node (lf 14564335817) (lf 1130517866014703642) (lf 14564335817) (lf 14564335817)) (node (lf 7584145509) (lf 8191246182614638837816) (lf 7584145509) (lf 7584145509))) (node (node (lf 9887797121270329483268) (lf 131951999451143) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 1144016568389681206) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395977) (lf 1130525564877914172) (lf 53331750395977) (lf 53331750395977)) (lf 2089199)) (node (node (lf 118208171548823) (lf 1106004) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 1144037459110920276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 8191345237617185357836) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466033208)) (node (node (lf 122606218076303) (lf 1008918477321011276) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 855760901658624012) (lf 17114325151) (lf 17114325151)) (node (lf 123710025195679) (lf 8191345243114743496726) (lf 123710025195679) (lf 123710025195679)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 119858445107246) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 1022435873675477028) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 8191345264005464424508) (lf 892971) (lf 892971))) (node (node (lf 11745353871) (lf 95666571755566) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688721) (lf 16107044918) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556937) (lf 1022438074980466758) (lf 123709085556937) (lf 123709085556937)) (lf 958547)) (node (node (lf 729113) (lf 1035951068658057312) (lf 729113) (lf 729113)) (node (lf 66524279136297) (lf 1026938370838528086) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 8117396132835138928654) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2089185)) (node (node (lf 2617548835) (lf 119857371611226) (lf 2617548835) (lf 2617548835)) (node (lf 97322144410151951708749891) (lf 1022413881966198798) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1843297) (lf 7231952429390097743908) (lf 1843297) (lf 1843297)) (lf 3260721))) (node (node (node (lf 1646727) (lf 3359091) (lf 1646727) (lf 1646727)) (node (lf 33538393350157) (lf 1026919677798547508) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 1022420481317765168) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 8191345279398627213400) (lf 1958059) (lf 1958059))) (node (node (lf 11879456909) (lf 117656804573238) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 12483231802) (lf 16174686377) (lf 16174686377)) (node (lf 14698569875) (lf 1130525567025397852) (lf 14698569875) (lf 14698569875)) (lf 2056403)) (node (node (lf 12550660251) (lf 16107044869) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 14630715482) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 8191102047635353419796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 88255274414894044227608580) (lf 6862972516317008347180) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412634141899923931268) (lf 1022424877485293588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305041) (lf 8117414160427787976742) (lf 15101305041) (lf 15101305041)) (lf 3244349)))) (node (node (node (node (lf 286739) (lf 3260753) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 9371909854331165917228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 598087) (lf 1022438071759241238) (lf 598087) (lf 598087)) (node (lf 1099004218327990436) (lf 8117540266714912718896) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1035926878395613236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 999900278990553144) (lf 13624729743) (lf 13624729743)) (lf 8523751535)) (node (node (lf 10182836929063844724740) (lf 1080976068271767559) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 13691191372) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 7231952416195958210572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800631)) (node (node (lf 14832279693) (lf 98966650142772) (lf 14832279693) (lf 14832279693)) (node (lf 12685058221) (lf 17046683768) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 8191183113528157863958) (lf 15101305051) (lf 15101305051)) (lf 3293463))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 95665565122606) (lf 3825606697) (lf 3825606697)) (node (lf 5167996939) (lf 1022439171539320858) (lf 5167996939) (lf 5167996939)) (node (lf 7584145449) (lf 8117540271112959230008) (lf 7584145449) (lf 7584145449))) (node (node (lf 13758734477) (lf 1294469) (lf 13758734477) (lf 13758734477)) (node (lf 96218744414351) (lf 1035945568885194806) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 972881979761164350) (lf 62128917192777) (lf 62128917192777)) (lf 7584211025)) (node (node (lf 963853893275631750) (lf 1080981565829988359) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772796951) (lf 15301640276) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 8191029986742780477454) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 122608365592719) (lf 10604183636) (lf 122608365592719) (lf 122608365592719)) (node (lf 1144019321196232862) (lf 1022431474018287628) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15101321375) (lf 7969930273233320935450) (lf 15101321375) (lf 15101321375)) (lf 3309861))) (node (node (node (lf 139271) (lf 3309929) (lf 139271) (lf 139271)) (node (lf 11611234467) (lf 125356003328046) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140365) (lf 1022418281623388198) (lf 51132727140365) (lf 51132727140365)) (node (lf 909355) (lf 8191291221909447508030) (lf 909355) (lf 909355))) (node (node (lf 139279) (lf 1080959575597105159) (lf 139279) (lf 139279)) (node (lf 91882494582086001678942224) (lf 17046683702) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609772716176) (lf 1130522267685158992) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 811059)) (node (node (lf 14563877015) (lf 15033171975) (lf 14563877015) (lf 14563877015)) (node (lf 11511308765289616048152) (lf 126458199326806) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311374549144) (lf 7969885230639977381902) (lf 119311374549144) (lf 119311374549144)) (lf 3195139)) (node (node (lf 12013838499) (lf 15033679968) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1022425976594284558) (lf 14161600707) (lf 14161600707)) (node (lf 6510338129) (lf 7674692301558441803812) (lf 6510338129) (lf 6510338129)) (lf 3473717))) (node (node (node (lf 1646725) (lf 3506547) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 1144013269855010868) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1022425978875985968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056363)) (node (node (lf 1204243) (lf 1089590) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1026932871938080844) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 6493920523659648335884) (lf 51133264076821) (lf 51133264076821)) (lf 1728691)) (node (node (lf 12550627467) (lf 1144046255204073479) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 125359358771296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350219) (lf 8117396136133673811988) (lf 122610379350219) (lf 122610379350219)) (lf 3244301)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1022435872601735188) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 8117423167627042734118) (lf 827491) (lf 827491)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 125355869110316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 1022408385213284378) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563297027211302) (lf 7674692312553558081592) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 1089543) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 12080578612) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 1022424880169648188) (lf 16040845455) (lf 16040845455)) (lf 8523735087)) (node (node (lf 12147957909) (lf 13690830855) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740197) (lf 117655797940308) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 8191201122429109239820) (lf 122610110881991) (lf 122610110881991)) (lf 17114783975)) (node (node (lf 120956615032972) (lf 1080962877219536948) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823216705583) (lf 1022399588180606988) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 8117423158830949711894) (lf 1826911) (lf 1826911)) (lf 3244315))) (node (node (node (lf 1351813) (lf 3539291) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 102266258800686) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1022413883442593828) (lf 14698520779) (lf 14698520779)) (node (lf 8121000009) (lf 7969849227131725791292) (lf 8121000009) (lf 8121000009))) (node (node (lf 9961448974183116652550) (lf 1035922479140667399) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 14630469686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 1022425980218163268) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175194321)) (node (node (lf 1677910037) (lf 1144031962022789206) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 16107044948) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 7674593210272011567118) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529118)) (node (node (lf 999903581552459918) (lf 1008923974879150166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564857) (lf 1022438071088152588) (lf 1564857) (lf 1564857)) (node (lf 17114587355) (lf 8191345245313766752282) (lf 17114587355) (lf 17114587355)) (lf 3326247))) (node (node (node (lf 204817) (lf 3441003) (lf 204817) (lf 204817)) (node (lf 12550791339) (lf 1144009971320422446) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 1022425978204897318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7969930296323065118788) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 1144009971319816199) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1144016568389894202) (lf 11879702701) (lf 11879702701)) (node (lf 5704933443) (lf 1022439175163199568) (lf 5704933443) (lf 5704933443)) (lf 2007267)) (node (node (lf 972878684850667668) (lf 1080989262411497479) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1531963) (lf 1144031961552978006) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 8117540248023215046670) (lf 52233044189211) (lf 52233044189211)) (lf 3326211)) (node (node (lf 8338730055520019054755) (lf 15302115428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1022439170734014478) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 8191246171619522560036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227961))) (node (node (node (lf 1384601) (lf 3408249) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 9371909858729212428340) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1022438073504071728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194605)) (node (node (lf 5570256915) (lf 139646432886791) (lf 5570256915) (lf 5570256915)) (node (lf 12550840499) (lf 963882478497087564) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 8191029985643268849676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8121131093)) (node (node (lf 102815008776331) (lf 1106040) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 15033368672) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245001371) (lf 8191246162823429537812) (lf 122610245001371) (lf 122610245001371)) (lf 3211535)) (node (node (lf 6641602578041397330052) (lf 7527109346167288709164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504451858438) (lf 1022401787874983958) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1876195) (lf 7969930279830390702118) (lf 1876195) (lf 1876195)) (lf 3162439))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 963864884029325356) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 1022420479572934678) (lf 15503777987) (lf 15503777987)) (node (lf 7315693605) (lf 8117396151526836600880) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 9371954894725486215220) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 1022424879901212728) (lf 14966988999) (lf 14966988999)) (lf 16175177933)) (node (node (lf 10403111059) (lf 12483338298) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8855464088253328293964) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 7969741114352389636108) (lf 48934106587159) (lf 48934106587159)) (lf 16443547829)) (node (node (lf 10403094669) (lf 17046757502) (lf 10403094669) (lf 10403094669)) (node (lf 1548475) (lf 15301804132) (lf 1548475) (lf 1548475)) (node (lf 9224371956382669815962) (lf 7674593214670058078230) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 11543707692) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022424877887946778) (lf 14564270279) (lf 14564270279)) (node (lf 1071983720075411622) (lf 8191210153817619808312) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217707533) (lf 117658348478550) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 1008908577555300406) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978771065127054) (lf 1022435875286089788) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 17114718439)) (node (node (lf 84023517546404981246148614) (lf 9060679764) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6936804533563976614036) (lf 1026943867054456916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 8117504218126684389388) (lf 135804653068487) (lf 135804653068487)) (lf 8121131097)) (node (node (lf 105014032031895) (lf 1294390) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325179) (lf 828739303894351884) (lf 17114325179) (lf 17114325179)) (node (lf 1576329145255452758) (lf 8191291199919214952470) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3293473))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8265105211006091182126) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 1022424878559035428) (lf 14698504387) (lf 14698504387)) (node (lf 13282196226605524254760) (lf 8117504244514963456060) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 11745239183) (lf 11543085063) (lf 11745239183) (lf 11745239183)) (node (lf 1450033) (lf 126451891093558) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1130525565414785092) (lf 16174948553) (lf 16174948553)) (lf 16174948529)) (node (node (lf 3825410069) (lf 1144034161046044762) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 119861129461846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865689) (lf 8191147080333092323342) (lf 66526426865689) (lf 66526426865689)) (lf 17114587327)) (node (node (lf 19328139280) (lf 1008926173902405722) (lf 19328139280) (lf 19328139280)) (node (lf 1515697) (lf 1022401787338113038) (lf 1515697) (lf 1515697)) (node (lf 140202699579551) (lf 7010555471708161441828) (lf 140202699579551) (lf 140202699579551)) (lf 3178801))) (node (node (node (lf 79791760605869320014184452) (lf 3441009) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 9371783757939645825076) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1022439172344627238) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 8117540284307098763344) (lf 1958115) (lf 1958115))) (node (node (lf 9731956877) (lf 12080701492) (lf 9731956877) (lf 9731956877)) (node (lf 11879686313) (lf 125356808634426) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 1022439175700070488) (lf 14430134467) (lf 14430134467)) (lf 2023635)) (node (node (lf 1270064574753816586) (lf 15435874309) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124558541550665754) (lf 125358956118106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 6789140490831622602772) (lf 50033349713947) (lf 50033349713947)) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 139648580960376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1022418280415428628) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 7674674288259443916838) (lf 15101321425) (lf 15101321425)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 8043744281021662281772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 1130517865746268182) (lf 1646665) (lf 1646665)) (node (lf 1099008066820260036) (lf 8191210149419573297200) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 972878681226281016) (lf 14966988943) (lf 14966988943)) (lf 15906480301)) (node (node (lf 14161240211) (lf 1026932871938015239) (lf 14161240211) (lf 14161240211)) (node (lf 64325524332597) (lf 1035940072535146572) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106488855) (lf 8117360102938608271372) (lf 48934106488855) (lf 48934106488855)) (lf 8121147447)) (node (node (lf 14832328845) (lf 1144008873956327468) (lf 14832328845) (lf 14832328845)) (node (lf 12685058221) (lf 139653412798566) (lf 12685058221) (lf 12685058221)) (node (lf 51133398294605) (lf 7674674279463350894614) (lf 51133398294605) (lf 51133398294605)) (lf 3211543))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 95663149203502) (lf 3288670245) (lf 3288670245)) (node (lf 972891882211819716) (lf 972862188551864346) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8121016421) (lf 7969930289725995352120) (lf 8121016421) (lf 8121016421))) (node (node (lf 11610988683) (lf 131951999639664) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 13690830902) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 1022424880303865918) (lf 62127843418185) (lf 62127843418185)) (lf 17114718383)) (node (node (lf 118208171532435) (lf 139646903238740) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 1035953265466703956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 6124994650483552600078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 122608365592731) (lf 13691502668) (lf 122608365592731) (lf 122608365592731)) (node (lf 105015911243935) (lf 1022421578413490188) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101321431) (lf 8191102050933888303130) (lf 15101321431) (lf 15101321431)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 3959775267) (lf 8486511175887282241582) (lf 3959775267) (lf 3959775267)) (node (lf 42336231399437) (lf 1022438072698765348) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 8191246185913173721150) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 837765192095219719) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695672361) (lf 1144046255204073526) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579145) (lf 1022439174492110918) (lf 132505178579145) (lf 132505178579145)) (lf 974947)) (node (node (lf 5973155865) (lf 1080987064797626464) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136281) (lf 125358687682646) (lf 66524279136281) (lf 66524279136281)) (node (lf 123159866687688) (lf 8117414147233648443406) (lf 123159866687688) (lf 123159866687688)) (lf 1974497)) (node (node (lf 87650737709102135901454371) (lf 14631026778) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13356277955) (lf 1022418280012775438) (lf 13356277955) (lf 13356277955)) (node (lf 6510338141) (lf 7674674287159932289060) (lf 6510338141) (lf 6510338141)) (lf 3309873))) (node (node (node (lf 1187973) (lf 3391859) (lf 1187973) (lf 1187973)) (node (lf 33538124849165) (lf 1080962874132299828) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 855780692867924016) (lf 121509793800333) (lf 121509793800333)) (lf 1859787)) (node (node (lf 14026940557) (lf 119855827861558) (lf 14026940557) (lf 14026940557)) (node (lf 16174686353) (lf 1144016568390189114) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 6493893502061884063756) (lf 48933972369429) (lf 48933972369429)) (lf 2056371)) (node (node (lf 14698143899) (lf 16107217008) (lf 14698143899) (lf 14698143899)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 7231952420594004721684) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326217)) (node (node (lf 99517413499043) (lf 95669054717996) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1022425976996937748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272273) (lf 8191201136722760400934) (lf 15101272273) (lf 15101272273)) (lf 3309885)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 119858310889516) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416069) (lf 1022439171270885398) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 8191327243009885143088) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966939791) (lf 1022439173552586808) (lf 14966939791) (lf 14966939791)) (lf 7584210991)) (node (node (lf 10182981044251920580612) (lf 112159246712908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93091568025198314593337380) (lf 139651667968076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 7969822179145682452492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679)) (node (node (lf 14832607381) (lf 837768497341087796) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 138003205611608) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8117414151631694954518) (lf 14832853197) (lf 14832853197)) (lf 3326231))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 401449) (lf 11677384750) (lf 401449) (lf 401449)) (node (lf 6107521091) (lf 1130525562596212762) (lf 6107521091) (lf 6107521091)) (node (lf 8121016393) (lf 8191327247407931654200) (lf 8121016393) (lf 8121016393))) (node (node (lf 7527046280383705464964) (lf 1294343) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105904783) (lf 117655797940278) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192721) (lf 1022435875420307518) (lf 62128917192721) (lf 62128917192721)) (lf 7584210993)) (node (node (lf 963857191877664902) (lf 14362001413) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 34638441930791) (lf 1080990361923141716) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 8117261024846317568014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 855771350710796430) (lf 1294420) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819341489) (lf 1130517865075179532) (lf 12819341489) (lf 12819341489)) (node (lf 14967070935) (lf 8117504225823265783834) (lf 14967070935) (lf 14967070935)) (lf 3227943))) (node (node (node (lf 204807) (lf 3342697) (lf 204807) (lf 204807)) (node (lf 12550774955) (lf 126455514972206) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1130504672680280102) (lf 51132458639373) (lf 51132458639373)) (node (lf 811083) (lf 8117540274411494113342) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 11677319173) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 112162668904506) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 990906273875329104) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 12416393365) (lf 15033491552) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 1080981566367072342) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 8117459183229922230286) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3227907)) (node (node (lf 11476983971) (lf 1144037461258649696) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1022431474152505358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321753) (lf 8117414159328276348964) (lf 6510321753) (lf 6510321753)) (lf 3408183))) (node (node (node (lf 1253521) (lf 3539315) (lf 1253521) (lf 1253521)) (node (lf 103915728511147) (lf 8043744285419708792884) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1022431476434206768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1663147)) (node (node (lf 1543675923) (lf 442375) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1035940071327039564) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 6789068428839538032652) (lf 48933972254741) (lf 48933972254741)) (lf 9224480056518695862450)) (node (node (lf 14698111115) (lf 983045) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 8855473106447699329120) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 7674692292762348781588) (lf 122610379350171) (lf 122610379350171)) (lf 3260685)) (node (node (lf 125905692598437) (lf 837764092583657516) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664485213765386246) (lf 1022438071625023508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843875) (lf 8191210143922015158310) (lf 843875) (lf 843875)) (lf 3359043)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 8855473077860397006892) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 663625) (lf 1022413882771505178) (lf 663625) (lf 663625)) (node (lf 131407143297191) (lf 7969840217733447778360) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476885643) (lf 95668115193863) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 139650057355316) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159878) (lf 1022425979681292348) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16175194343)) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 14362001492) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 8191210129628363997196) (lf 135804653084887) (lf 135804653084887)) (lf 17114783959)) (node (node (lf 120958896783508) (lf 12080889908) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216672815) (lf 1022401787203895308) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 8191210135125922136086) (lf 53332690034775) (lf 53332690034775)) (lf 3178785))) (node (node (node (lf 1613957) (lf 3162463) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022418281489170468) (lf 13758980235) (lf 13758980235)) (node (lf 8120999977) (lf 8117423179721670639676) (lf 8120999977) (lf 8120999977))) (node (node (lf 1215997189231337478) (lf 1080958476085460999) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 8781442908838841073806) (lf 15033172022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901350691461164236816) (lf 1022431477776384068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194289)) (node (node (lf 204823) (lf 14630469637) (lf 204823) (lf 204823)) (node (lf 34638307581975) (lf 983124) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 7969741115451901263886) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902529086)) (node (node (lf 999903581552427150) (lf 1026938373388664918) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564849) (lf 1022439170599796748) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 7969741127546529169444) (lf 14967070879) (lf 14967070879)) (lf 3375405))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 11745452171) (lf 139649654702126) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1022431475763118118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 8191327254005001420868) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 1008905279020367879) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 117660227125306) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 1130525566220091472) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 1269787) (lf 125352379449351) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133398278171) (lf 8191345238716696985614) (lf 51133398278171) (lf 51133398278171)) (lf 3416479)) (node (node (lf 1351717) (lf 126454441377894) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1022399588717477908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212121) (lf 8191327236412815376420) (lf 123710025212121) (lf 123710025212121)) (lf 3277113))) (node (node (node (lf 1646745) (lf 3424633) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 8265123228703135580212) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1022439173015715888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315693645)) (node (node (lf 10134659219) (lf 963872583899070522) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 117661435084876) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 6493992581253686394892) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8121131061)) (node (node (lf 120409073901723) (lf 139646903238776) (lf 120409073901723) (lf 120409073901723)) (node (lf 1423171021246464044) (lf 1144037459111116896) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029675210) (lf 8191327227616722354196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244303)) (node (node (lf 8412490009117514285188) (lf 7896044227642150830124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 1022407285433204758) (lf 14430052551) (lf 14430052551)) (node (lf 1892579) (lf 8191291208715307974694) (lf 1892579) (lf 1892579)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3375437) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 1008900880974118956) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 1022424877619511318) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778560549) (lf 8117414165925346115632) (lf 6778560549) (lf 6778560549))) (node (node (lf 1812045835) (lf 3219847) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 8486529193584326639668) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730823) (lf 1022425979412856888) (lf 16040730823) (lf 16040730823)) (lf 16175177901)) (node (node (lf 12013723795) (lf 12483354682) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834773) (lf 1026932873280389196) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721031) (lf 8191102043237306908684) (lf 52232775721031) (lf 52232775721031)) (lf 8523817079)) (node (node (lf 12684845205) (lf 783720903766032428) (lf 12684845205) (lf 12684845205)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810525) (lf 8117315072439892623382) (lf 1810525) (lf 1810525)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 139649520484396) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022425977399590938) (lf 14027399365) (lf 14027399365)) (node (lf 1108012517094375590) (lf 7969876246530466807864) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887652990688889487364) (lf 119857371734106) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 102262634922038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978770662473870) (lf 990895278759051324) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1958119)) (node (node (lf 10256777044238889312262) (lf 688133) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759972) (lf 1035951066443415636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 8191291194421656813580) (lf 122609976533143) (lf 122609976533143)) (lf 8121131065)) (node (node (lf 122606218076311) (lf 139648580960310) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 1022418279878557708) (lf 12819226783) (lf 12819226783)) (node (lf 123710025195735) (lf 8117540252421261557782) (lf 123710025195735) (lf 123710025195735)) (lf 3326241))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 963865985822670894) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 1022425978070679588) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 8117540273311982485564) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 11543830572) (lf 96217938911371) (lf 96217938911371)) (node (lf 62125695688749) (lf 15435874358) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079633) (lf 1022431477910601798) (lf 16175079633) (lf 16175079633)) (lf 1085498367919390896)) (node (node (lf 5972893717) (lf 1026943869269082208) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 7305739393590442262542) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9408965512754617893054)) (node (node (lf 158336117047312) (lf 1026940572411920474) (lf 158336117047312) (lf 158336117047312)) (node (lf 104466222612656) (lf 1022407284896333838) (lf 104466222612656) (lf 104466222612656)) (node (lf 17114587295) (lf 8191147092427720228900) (lf 17114587295) (lf 17114587295)) (lf 3211569))) (node (node (node (lf 1253511) (lf 3457393) (lf 1253511) (lf 1253511)) (node (lf 33538393350181) (lf 112162266251316) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1130525563401519142) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 8191327260602071187536) (lf 2056431) (lf 2056431))) (node (node (lf 11879456911) (lf 1144013270325116980) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 126456320278586) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 1130525566756962392) (lf 14430134419) (lf 14430134419)) (lf 2023603)) (node (node (lf 10671579283) (lf 15436128358) (lf 10671579283) (lf 10671579283)) (node (lf 94905178115550791936065562) (lf 126458467762266) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 7674584206371291693076) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 17046945918) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1022420479438716948) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 8117396146029278461990) (lf 123709890961617) (lf 123709890961617)) (lf 3178813)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 963864886311043116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 972859989528608790) (lf 4899528773) (lf 4899528773)) (node (lf 1099008066820260004) (lf 7969930285327948841008) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 9371972909123995729972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 1022435875017654328) (lf 16040730767) (lf 16040730767)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 1026932874287022156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 126457528238156) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 8191147079233580695564) (lf 65427317907527) (lf 65427317907527)) (lf 8523800679)) (node (node (lf 14832607387) (lf 810743601041932334) (lf 14832607387) (lf 14832607387)) (node (lf 1548469) (lf 16107110512) (lf 1548469) (lf 1548469)) (node (lf 53332555767885) (lf 7969822184643240591382) (lf 53332555767885) (lf 53332555767885)) (lf 3227927))) (node (node (node (lf 106501) (lf 3342681) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 981880382318624814) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022435873004388378) (lf 1663051) (lf 1663051)) (node (lf 8121098343) (lf 8117504242315940200504) (lf 8121098343) (lf 8121098343))) (node (node (lf 13758472331) (lf 10604183557) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 123151745450038) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 1022425979815510078) (lf 62128917192781) (lf 62128917192781)) (lf 1958063)) (node (node (lf 711652314142883974) (lf 1026938371845161046) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424645268) (lf 1080989262411497556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 7305586271203111387150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007707)) (node (node (lf 105014031999119) (lf 117658348077140) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200551866543) (lf 1022424876948422668) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025162911) (lf 8117396139432208695322) (lf 123710025162911) (lf 123710025162911)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 3959775243) (lf 123156980039726) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140421) (lf 1022439172210409508) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007727) (lf 7969930293024530235454) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 963865986829303854) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 983094) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 972891875365814352) (lf 123709085556881) (lf 123709085556881)) (lf 974931)) (node (node (lf 10268893333) (lf 15033171973) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119897) (lf 8855473100950141190230) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008925627905540248) (lf 8117423154432903200782) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17047617760)) (node (node (lf 11208532131) (lf 1144034162723766362) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 1022420479036063758) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7969822192339821985828) (lf 53332690018385) (lf 53332690018385)) (lf 3326257))) (node (node (node (lf 1253509) (lf 3424627) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 98964100251700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 882802290632196144) (lf 130305886822541) (lf 130305886822541)) (lf 1859755)) (node (node (lf 14027202705) (lf 131948911968263) (lf 14027202705) (lf 14027202705)) (node (lf 8855234388183685070992) (lf 139650460008506) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 46734814781461) (lf 7674485122781442850828) (lf 46734814781461) (lf 46734814781461)) (lf 1859795)) (node (node (lf 12550627475) (lf 16107044871) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8486529217773582450784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 7674674278363839266836) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178765)) (node (node (lf 125905692565667) (lf 9371729710346070769708) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878448541828) (lf 1022431474555158548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 7674701309857208188966) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 9371927868729675431980) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286981) (lf 1130525562327777302) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 8191345257408394657840) (lf 7986798663) (lf 7986798663))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1080962874669400116) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1130525564609478712) (lf 14966907023) (lf 14966907023)) (lf 8523735143)) (node (node (lf 10268876947) (lf 13690830853) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 1026938369496236116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8117396131735627300876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986798647)) (node (node (lf 14832607373) (lf 98966650388532) (lf 14832607373) (lf 14832607373)) (node (lf 34638576148527) (lf 1022395190134030348) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 8191201127926667378710) (lf 15101305037) (lf 15101305037)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3473755) (lf 1155205) (lf 1155205)) (node (lf 466985) (lf 837765193840148526) (lf 466985) (lf 466985)) (node (lf 1679563) (lf 1022408385884373028) (lf 1679563) (lf 1679563)) (node (lf 8121016361) (lf 8191345261806441168952) (lf 8121016361) (lf 8121016361))) (node (node (lf 1171471) (lf 1294471) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 14362001462) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 990896378270679102) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7583965233)) (node (node (lf 963857191810515078) (lf 14362386518) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638441930775) (lf 126451891093588) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 7305649321597894688782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 999886538786652302) (lf 139648580960340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564861) (lf 972854491970469900) (lf 1564861) (lf 1564861)) (node (lf 140202699612375) (lf 8117540254620284813338) (lf 140202699612375) (lf 140202699612375)) (lf 3260711))) (node (node (node (lf 335879) (lf 3359083) (lf 335879) (lf 335879)) (node (lf 11611234443) (lf 131953073193006) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1022420480646676518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 8191327250706466537534) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 11678031918) (lf 5435957263) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1008908577555513402) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1022438075651555408) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 131955757547606) (lf 12416622745) (lf 12416622745)) (node (lf 123159866572952) (lf 7969930266636251168782) (lf 123159866572952) (lf 123159866572952)) (lf 3260675)) (node (node (lf 12013854883) (lf 1035953269224816740) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1022435872199081998) (lf 1613893) (lf 1613893)) (node (lf 6510321745) (lf 8191201135623248773156) (lf 6510321745) (lf 6510321745)) (lf 3424567))) (node (node (node (lf 1384593) (lf 3252619) (lf 1384593) (lf 1384593)) (node (lf 97318390292621) (lf 8265105214304626065460) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 972874283179769904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224444023323630321834)) (node (node (lf 1812111379) (lf 1105974) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 112158239785036) (lf 3959873587) (lf 3959873587)) (node (lf 51132995510293) (lf 6936642381429482881036) (lf 51132995510293) (lf 51132995510293)) (lf 2007157)) (node (node (lf 14698373275) (lf 1089656) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733373595) (lf 8117414150532183326740) (lf 121510733373595) (lf 121510733373595)) (lf 3326221)) (node (node (lf 125906229469349) (lf 11543167020) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 1022439171136667668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811075) (lf 8191237165519779430438) (lf 811075) (lf 811075)) (lf 3195205)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 1035923583082487942) (lf 1035922480349102124) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 729161) (lf 1022418280818081818) (lf 729161) (lf 729161)) (node (lf 135805189808295) (lf 8117414170323392626744) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624369291) (lf 98966650789940) (lf 13624369291) (lf 13624369291)) (node (lf 34637770711055) (lf 102260219002934) (lf 34637770711055) (lf 34637770711055)) (node (lf 999913480043151502) (lf 1022431477239513148) (lf 999913480043151502) (lf 999913480043151502)) (lf 17114734831)) (node (node (lf 1237015) (lf 117656804573268) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1144031961552699476) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881943) (lf 7969876222341210996748) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 120958896783500) (lf 1144013272002838580) (lf 120958896783500) (lf 120958896783500)) (node (lf 1432179320012849198) (lf 1022407284762116108) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 69825498701915) (lf 8191237156723686408214) (lf 69825498701915) (lf 69825498701915)) (lf 3211553))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 11879653541) (lf 963865983540953134) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 1022420480512458788) (lf 1663171) (lf 1663171)) (node (lf 8121098313) (lf 8191210156016643063868) (lf 8121098313) (lf 8121098313))) (node (node (lf 96216999387275) (lf 94566053412871) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 1035953265466703926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 1022435875822960708) (lf 15101206733) (lf 15101206733)) (lf 16175177937)) (node (node (lf 3825410071) (lf 14630821978) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 139646433427540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 8117315068041846112270) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902398014)) (node (node (lf 19327549456) (lf 117658348355670) (lf 19327549456) (lf 19327549456)) (node (lf 12685090993) (lf 1130525561656688652) (lf 12685090993) (lf 12685090993)) (node (lf 140202699612319) (lf 8191102056431446442020) (lf 140202699612319) (lf 140202699612319)) (lf 3440941))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 12080037940) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 972868785621631014) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 8191345268403510935620) (lf 1941731) (lf 1941731))) (node (node (lf 401425) (lf 12080021509) (lf 401425) (lf 401425)) (node (lf 11879702697) (lf 119859250413626) (lf 11879702697) (lf 11879702697)) (node (lf 6107586627) (lf 990910671921840216) (lf 6107586627) (lf 6107586627)) (lf 2007219)) (node (node (lf 50031738707987) (lf 15301640197) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064422427) (lf 8412724223781565628506) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 7969669061156398088212) (lf 51133398212635) (lf 51133398212635)) (lf 3514795)) (node (node (lf 55528894275619) (lf 15436333158) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1022407285298987028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321437) (lf 6789194543922755797030) (lf 15101321437) (lf 15101321437)) (lf 3309881))) (node (node (node (lf 1646761) (lf 3449251) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 119858847760436) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 1022420481854636088) (lf 14027415751) (lf 14027415751)) (lf 7315693613)) (node (node (lf 10403094675) (lf 981886982408585274) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 119860458373196) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 6789140486433576091660) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7852564565)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (node (lf 173726931255340) (lf 139653010145376) (lf 173726931255340) (lf 173726931255340)) (node (lf 9224371956933029675162) (lf 8191345242015231868948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260687)) (node (node (lf 8412526037914533249156) (lf 102266124582956) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503794375) (lf 1022408384944848918) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 8117540261217354580006) (lf 1859779) (lf 1859779)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p27666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3afa75dc7371d753ad611c8eb48433013410c421b809a086a10ec04d0439088602682208817013c20547478e661d1a10fc04d043d07f601d81fc9ceb013473a45818e6a16022bfc7350afd0dde39b83768b0b1cd42c2457d8e6a15f22c1c7350b05076e30081da87ab17fc1ea46298bfa18a2098c04b026104ce0258132826f012c09b4135809604d2066c049019902d601b80b4823b00e408e412f809604ba307c5fb0c1d184e2fd86128c4f17f431346258bfa1892311c5fd0c4518862fe862083f700ec0fd42038076080a0ffc03b03fd080601d820087d700f41f543e9807a0fa21f7c03d07dd0fb601e83ec87e300f41f8436f8e6e0dba1b8c73706e10dce39b837286eb1cdc1ba46118bf6184230ac5fb0c29007601d801c9e3f1cd478f4ef9809a3be23a8c7510029026e0668099013619da7cec40b0bfe0f4c37a4f9b8dea043c7cb4f998cde098412f86f509cf1394273802a9f2f19bc33680a11ddd3e560d0819d012202d215ec049009a0af27c9c72f0e622b7a137c67f03c609ba7c8c9d30b3e27327c7c72f0e5a2db2795c5fd1e553e362f985f517013e2e387871116a53e2634d869714a93e1e22180c901413e16350843709450076034801d03fd3e0e17482949f030ba412a828e8f8321a43e04f7f8f2e058a7bec4dd0b4615a27bdc5a30e753de6398824b072e0d8a426c03900760bec1c4832c8fa7213443487d29ec73d8c0324f7780ca3d8c0554f758d3a188a418c831111a21042ed4f7390d221323bcc041110a1de405c4f718f4e12ea7b7c81310be1e8a3b3c8770ece01923d3c81503821fc43d34f6d89763cfe79f80649ed7054404042ad855a086a7b4c51b0a4206f2414c8290f1722143c5486d911221b436a47698ed201927b3c1c11e973d2c3c74f6590561e0e44387829ec73d1c3b24f618f4207227afc0f502453d767ae8f5f160216345944f5f8b12162c57c4f5d96c22bfc2c78b229eb7054c0974ec1837e1dc676087709eb30e7451d4f4395523d0c5694f578e1e1c5c5694f5585ea0bdc52f4f5391221f5e43f87d69ea31c04437c87f10de1b527a7c79d1e9b22143bc4f4b90ee1e827a4c39715a53d1e44387709e8b0e647a1c39b14693d0640b84fa8ed31da408a885f0f0d3cfe3b3887710211ebe43b87ae9e7b03a40404f3b82b2020279cc2ed05d6020279bc6a3057d3cd678f85830cee13ac27482571e67094c0154e9182d63a423f9c30306023bca3f2c7e50fe620ea798c73107322112412c87f10493cbe07780809e5b1fcc3f2485190d2214276ac73107323b52795c4090c413ca626e859d0acd3c9e77786769e4b0e140bb8f129e470e147894f218e1e1a5c39d4f1f8cda1bbc2c14f1d888219da78dc6af0ced39ce21b84729cdf1cdc73783751ce60c041818ef68f2f22143cb4f198f463b2676480649cdf1cdc33a825f04c239ba3edc8770fb51f7e41f87de9e2f137428a4f158d261cea42ec85d0cb53bd639b86f306020c0c77a85849e271cdc12d83a106e53c4606584a29e1f12fc2f74f039e062092785c68d1e153c3612a838b1e1702cc1484f09911a20c23a0c72d0e812116389873e8ebf1d7c4224ecb80ca3b2c1a94551820a04da2a6c54d00fa1542783c73707621d1a29ac73702fa3bb2297c5350dca14ba39ec69b0e5a1c4c1ce873c9e0b1a8433b4f0390fe2242780c443087e00aa77fc72d0e1e1a5c39e461b8bea186a77ec5fd0d4e102438f86289df708e43074ef98bfa180410d48579cee1cea3b0c76110ae196a41cc75f107120ce44488329def111c77ac44500553bce21e843900553bc639d875d8eba20ca777c5ff0c0200aa776c4e30b721612405c86910153bae44588609dd31a347564ee789b216342b34ee58e5a1cf20ebc1d704413b8e065825b075a0afa770c5fb0d163ab276fc247058e0a8a42cc8590cb53b763a18ecf05453b6e32d883710d2217276cc2e905193b5e05982929dab0bdc1b14ed384960bdc1b44ed189ae144a39dc72d0e751f0e43487c29d9f1f0c43488929d9b03f408e4ecb8fba3b2642f8768865f00ec11c81cf03fd0c9619286df065d3b1e026823b055a0862762c14301ee044c0e18ec38f063b06443879e9d7f138c2bf410381b206fa080c10302021bd275ec005000e058a75dc2fb06dd3ae637386f30a593ade01c815501013ad60e781fc9d6708ec11c828c9d6307541314eaf89223abc2058485079a11ca757c421084611ca756c73704aa19da755c6a7086e19da754c04d047a02022bdc57b0ced3a9e21d86769d4b17f4399871b0de91eb644387ac9d4708e402681cf04393a86026823b043d3a7e0088005000201941fa87630ff722143fd44cb8996020274ec3a31d253a6e26b853b0a253a6635784a69d2f1cb417b871306d23a0c39e4e8b9d16176a3aec75d111d39b673685849d2b100c0154e938e6e3a4612a838306e53a062f987010cfe3a02747c2fb065918362fd860c9d1b032c0dd4e8b91162102744c3e500553a1e39a84e30b6a11042be4e858e6a138c2da84410b093a0e44787e191121f82740c1e30c1139fe1a4872a9cfb1de4442880e9cf71cb439f888f0eba20cc21886811cf21b442b34e798e5a1a6c123873d1cef196c44788599112216273ac3010439222e446888a9ce7160c37983749ce3163c27c4e6f8b0639b627484eb0055) (q (ReplayFast.packedGroup 6 0x28242a0853f14092826504853b141d427e3158b508ef3022c3bc509d88261d9a84dc6610cea0a3284cc355078d425e22f846b0ced42560a380f50a1a0492849c43708f14246072906e8217042c37a508f81ea0452846c1d303fd422e11c8218a113044c00680a6a10f17b42ab50858f5e420e3b980a6a10303dc08a507f879a0fa2108c33b039608423bdcf470ef5414e0899053024541f604280ba8f3703e40b281230f1e1e6a83dc087014e05943cb876ea0f31b3436990779dca3a0c1b15075888216f42c2505d89ce4174296812d1d2941ce11f81fea0e309040fe4f6d883617640708f6ca0df023c05a506d886e165c7ee4a6f8dfe1c0437c8a6ea0d7137426b8b22a0d31c2c29f859d0a25419e2d085a316bd419604580b8a0c7332430c8c60a0c31d9441e8644a0bf384c2ec8e10a0bb139c29848898842222282dc84b112141660e581e4a0af09f40fe505589ae13ea829c7830f19414634d8742a09f08c4764504d8cfa40ca3bac7750f0d412e218845a8a933b242a450498e0e1cfa2a4c82d0a91411e0828130a08b1b3c328856690ff1a6c43f50438d4e3cae38f8f2aa0830bcc437503f87063fb281ec37f0fda1d6281dc251057d40e606c80aaa06f078c18a503589b215a2356c6ad075e1d1a819c3db0c1140c61c490169f330bec7cc8ebaa05f10245c4502d9e0219da7d1c7051f4540ae40c888ea05300ec01c8324a04f12fc21b8fe58d4e3f92812c68920471c1430650218caa159a7fbc6ad1fed40461d090108a2b14f428a501f8a7a13e280ec14f025d406e0fc860ea0331c7c311501785f60dc280ac26106e5404e1238760a023096c7f1500f81661a3412882db0521403609b8551020e0dc2805cf19037d402603f807b0aad401e08d8080a00b19d41484f27847a087a1b6c18102fe0db479350038c9a1cea800c6ab0e8d3ffe03a84d29ffb0bec1944ffb888215f27d6c38b1f593fe61de87469fef0ea43a34ff583f21a2c30a4ff380ea155a7f8c43b1fb93fbe0bb8fea9fdb09541b74feb887616542c14fe985f61bd279fcf3f09713f9e0f6828c9dbb10ec76e4fe5881212727f1c3811d753f861e883e89fbf0e847d34fdd8d1a02cc23c4fdb8e0621ba7ecc88b0ace194439d4fd787e6144a7eac6ff09ae13e440b88211fa7144c1f986209fa320e42b44fcf82ee0dd27e4c6210c4e19743548efb9df63f2410c4fcd8d5218827e5c177070a39ba7e4c1cf0c1d3f1e1ed84f908ae202c40e4fc5816202027e1c6f909ba14f47db4fc19066159a1eec3dd1f7f1fc40324fbd813612821f3c68907ce18327ddc86d111d3ee612d82c29f6f0f6c7694fb5812e03327d9c1051f6305440974faf82b2155a7d6c25506e93eae1c483749f5321ec3954fa784b60dba7d2c7650f9a0b52769c58d1da6211a7d1c1f9064d3e0e4478833108d39c61ed853b09ae1bfc7384f81824a3df63c5875a85c30b8416f80809eef162c21888669ebf162c76f4f3589f23ca640f884e9daf110476b4ee78a8216242ed4edf8862159a76ec5910af93b5e2c9857c85cf0b9c17280809da713e440d88349d5f04140974e978eca1f3416b4e6d89c615f2446c5fb0c1a184436c8705047e19dc13981fa893f19a424f4889879a102a423c431108d221e0178f76910b1cd479a487f8e5a3b7204dc049013521f639a8e6c90ef013c757487587323a5a439c0431ebd21c63438f8290d71a1c7c042ad809a0ab2434c72d1ef9219e3978f2890bf1a5476f485d8d1a3b5a42dc3971da521163968844908f1cbc77341138062044a0f3c03303cd07a601981e883cb00cc0f243df806a0f7a1eec03507b90f8601a83e0814f00bc05340a9805e02a2055c02f0155049602181248247010c09141278086049a090c043024102ee02080ba8173010405c40bd808202f2107c045041d08460228210841b011410641eb806607aa109c04504250456018811487ef011c1fb43f9808e0fe21fac04707e90fee02383fa8e7f1cb439f41cd9112073240cc88910311dae446876a879722341e54821911a20823abc85f0ead1ede42f87b68f63217c3d8477590be1dd23e5c85f0f951dfe42f877e9027217c409480190be20023aac8770ea91ed643b87b48f1f21dc3c7478590ee1e123ffc8770ffd209e4238826903f211c40f480d908e203242ac86910b9214e4348866909721fc43e47d190fe1f4240dc87f10351fe643f884a8fe31fc43fc483f8fe22152417c7f1105d20563f88814900b1fc4402483d907e214a3f7c83f0fdd1fb641f87ec8f9b20fc3e647b9907e1ee23d9c83f0f651d4e44387528fef221c3fb47e9910e1fa23ccc8870f311d4644287508feb221441e46d590ea1b523d4c8730da91db643886d48ed721ac36a465b90b6196a1e5c7f5079507363d481cc80cb1db403247658ed601923b1c76500c91d6e3b18064802b1d6c00a47578eae00523acc75900291d563aa80148ea71d4c00a4fa187b619f437f845b01460a4c7cfc1dd0c110d8e398836286d31cc41b443658e620d921b3c73106cd1d0e39687428ad71cbc2b5456f8e5e15ba2b3c72f0acd15a639785688adb1cbc2b646098be618227adc04b1eb53dd62fe8f749f0b13047c24f0d8d1a3c32748c7371d21075e02681d69df717ec77d4ecd80723b32771c6af1dc5154602585509ddb1cd47764ebf8e6a) (ReplayFast.packedGroup 6 0x189e38f8626a38b07ec81181fca38708ac30381cb03cd470635784a0829b08dc0a68766a37f1a1c36351bd81ce3ed273ec0d1010a174c05c8e7d096d46ee3358675094d46e63b881029d8713dc76151b78f961e8a04fc09f013a19da8dac2fd0055422e0e7908aa3671a8421b86850ced46c60bf802a9fd31cdc7f44ead9f5a3ab48d7c17302de3bba8d6c0e70135428e7a6878b0172003409042c180f2428a15cc2c10cd60ae28d5c695054946a61258874a34f05943cb8780a11f04ec847482d9d9220b42a551a59e8e4602233c6830c1d043623383e88217043408551a3810a034405451a18d12183a13cc2790ced1de60e087790f39467e00d801702ae10ac0405113a22602a23d3c5d70f4d46762128080a33700bc07083dd827a0f728ccc4492301465e02390d4a32b1ddc8c9c815096d0a5622480a885170a2c3318294a323179c2ab518f8f2a0fe28c6c79110020fd287dc5d921f5462e2398f5ca3130f241fa510583f644140ff4b7596ea06fa8bcd1790225461e1e6842107d146163cb8164a307037422880a8a303021c054517f8e3a1704800517d88220fd27b3c13d1ece048a8bdc08501a202e28bcc78322ef1e7c0df51758f3e07228b9c0fd035e04c284ec047213945c620884b6a1133d1c84443dd8086402a191c04707920f7218dc31b03fd0c7608e831d06461bd2840c6a70c4502560a190808127024c04a8676a1eb10ac0a9851f0a9d08e611c90f4a2df1e840df476980621da21fbc3c90c320fda837c1a91f6911ae235906ea2db120c24786768d5b170435644938926126433b5047834e411a8b5c50d0245117e076845f012a02d28a5c0f7061e044a10dc029080a086a114c229229545a6014802507da01f408e5167827a03e47b381209ecb04547b28546a2cb04147ad5163844a072c0f4516181be4352761c1c11d8604528afc08b017545765d985d9177132d665a85d91961456e04b8eeea2b330bc2ec8c28a2a719bc8a951578bb2323a89fd13f187a31fc1898be4a2ab034c5ea515385262d5414851518ff60fda596c62f1659453e22880dd0155453618581450225452e19a8350961b18ac5864a898bf617f45438a8b0c5e2a2282cc31320b145260a5814317e5451e33785fd0c023ace759821ca28b039404780cca28700ec01b82928fbb3b2439487dd06a5450606c909f810e029a5aac5fb0c0241ca5a5c1570aad2a5e2fd85fd16aa427c5a54a93952e2a4a89fd13f17ce0c245ef513f86160c3c61f513d993e1764652513b846208ac61b5139883a106465e513781b203845d950898f06422258dc46d07dd2c5e58b8b1aa26b0c845b85133808a01045e447cd8d6e1f32898c2350456314288dc4252235336e8988cd10ba2336a898c5d90ba63392897cbf30bb22fba896d1190f3d44ae4058458969f17ec2fe8b4916a218e45a74b378ab6304a57acb310c562cda579caf715ea18b45794829824620a42a34a978c562a5a548c62d152144a606c8087224f029c889c77103812dd6854879c96e317ec300911296df2dc45b7863916e92dc6316862f16e144966448c8508a22e9a891c13d02454486023804318112c6606f8e96962f17ec2fe8b190c5a2c5a88fc6e30dde14cc2428530a23b44742ec85d719c1447666b85d519a115a62ce84dd0ad120f62fd85ff07d91d9641e8764a23717f42ff851b08151f3614d87cca2333d1c053511788c6109c1f5510f8072443a850c0ed2141445619782ba857b0af47775113848207fa888cccd19ca143460a510f81fe0244777510d82ea05c4015510b8d261c1c772501b8e0a406a884c65d0cc60afa883c32f21ea4416345860ca207054c2908132a20310942a9495d8e52181c4ae50ff879a0fb287ec441094543ee0e3879f0f06044a87cc23d043943de07e814f02653b360a78ecca1eb073c0fd506989ba41a2879c30104be0dba878c68907ca1852704c68d0525375e0c090149a37346c6eb82691c1143be34284cd07c611da876c6c5078d39be0bb85951cdd43a60be8ef521d143ae87383748b2310ec2c88580a1d305f487383769deb1bcc77a50e78cea097c130887ca1cb1c4c7724fe5886e13047f250e3887615f2870c8790e55437e35585c71e0d43762db8746a1b7054409a50d980ea04ba77ac585088e3bd286bc4090e3e14b27bdc7111ef515e62bc8e6ea1ab1d9c7b050d38d160a4229ac53502fa19d41bb50d182fa0dc2755c5fd1d553afe79688971dc9169e2d38ebe85a7029c1698f470f8d433e772865306c513b63e8884b10de0c5c276872aa19b1c7c31050cb872a0d8a864c8550ed9431e7b98836a18b203442750c385e61daa860c3d708ad42fe1248362a17b1b9c19350bb83f21a2c14650b985fe046419450b78d121832775ceeb0e753e7e1eb8f9ea16b138c7f5501b8d16406a7ccc7371f3142ce06981be821304cc083c109020e1bd223ec1530a4204c223ac47d0cc211d2238c47108c219da3d3c0e10f4e12da858c30104be0dd2857c11306a21f7c3c450ad8c32083a855c151047a0d62854c78b02413686190811c8f2b20143ca44a582220c3c27a832b14d5127e24f84a491b7011c0218da0919b1a943a347cd8eca1f3416948c991b623341cc88c8a14f01ec2aa50a581de134a851c0750aa9428623484d2941f0484009820c941319743348478940b))) (q (q (ReplayFast.packedGroup 6 0x4ad60f1867f0c114ace06581bca19f1f8c86746d5a0f21b544378f2d219f224486752459dfe491444750798cae41e28a3c6a3228d4ac62148556a55f1a1401e803725514ab60bb90309e0f2a0c8208abc8b8b1c742e28f06a55748d47c252618b7e05b48e944e989d213ac9308676a1271a142609092a5531304953c43708ed4a96122824b1e160b7452752a3898210dc7ee4ead87260bec12a8ead10ba07b43f943f1884e0fc2707c5d71c1d3df67be8122a543171c800529f880e188294ed23b08f5430e38690c2a5371a943105255a4aa048a94cc59b11994a5e2e388cca49713649254615807a00ec30a529587623c62949c11b03314a46145819306493ede26c8fb6a483135c920528f887611e2946c15502394a2e4058456a51306ec7669287a1220662942c53d250749bc27c52818dd61bbc8d94f1982d640c21a1c0df0e1a48243958f67083e08d42a283430382011478c527fa30e183293ec66d0de93bde17e8ef6a4f705b493cc59324c5484e2d99212a493135c92447518ea21dba93bc21723ed49d620e90d49f570bec7d55273883a1d9a938c6af094549be1eb860ca42712fc909526d808a0104153525d87b64972935c5ef033a14e492c47b7809a013c314420d841a1edc3c844ed8e1a0bcc27652698416217a2d3c59302ee169a258c4b101b21ae4328845888bb00d4017845ca227021c06c9112a4cf03dc089480f806200d427f47f58d1218422d2c5a50fea203a924c5f5249149960ae9263888216a42c0526184ba0964015525f88823c42794cf290c11497627f904b0222496e0518198a00f401c1925259822213ea92bc70507cd030605880c101e149563ab8790a18b431482547a989f2207c3d4525382da16ac2bf504b8b1a412a928c3e50c19478e35784410b5247b412c91e2a4131bec904501f89ae407a922c6fb24893c763578f1ca49f03847b3516781c2459a3f7c7ef0f2549362d5816d0b211f963f29228833706e40dd8ecd2122066a925d22b2451492638a886ea48f047c29b51438b2e02cc9029142a48b17d438491fc9db7165c8f946d38f661d62366c4d90d2a092c398867924523b6c36686d32455490e352871b0c45490629e84faa47f091442a523d81fe0472915c731106a20ec4378f2d0cae0da2276c6fb09d948a62c69218a40b0e4c08d92289c4f389c91592049db716342188edaa2871a343358a091c12450c0f984ca8b6316c4800523b8cc219d41495239a0862b9a91bc03b006e0a2a91ac0b1015e0332919c2050c4514563858514a41f3d949075231804e060a753c6851d4d48562c69214a0831c348204f758e3e3dd2917c0eb01693b6e76d9218a45b07b41494e27a40a13cc27b8e26a45735b42788d70a453165c05981a0a44f096c1b950e7a1ce3bd41ba4e898e0a3a22912cb8f24472e0c3168b88a44318e45c5521f93be26941058990a43b214c35c52158dfe0f6c90a921989b2486290dcf7310163e8290cc4310ad9485e3b58848a42b431c3045213886e3c42908c42907d9483e0f88326a41b06840758f949d131a243068e890c1d0f3e1e783e8a327464c032520b8c1e184c21083cd0d120fa2904c70b0a7a1caa903c1570239101e027840700553ef6335866f0cea3ef28f1d1e30af948167198d7309ea38a2901c04b009206f27adceb91eb614da900c1fb0c1d47fe0b5837088eb11d423c803d1de547f639784d910d947ee8738ef506ed47e62d98e8c9d1307c47444f118d5e3c427e0cf7b09ba168c7e0888ea17b1b5c85e4fe784a63f9a8fbc6a90c4543ae0be90eaa3eb03f409851f38166067a77bc6f305fe3bdc2c251f18b5647be2c991eda3d644342bf858109d6111c01551eb89d211142be51e9887602cc346847aa3cf00ac8f2c04f2369248e2fe89231ddd478e3778676a3c305ac267c2fb1f59132e26784caa3bf0c9484d828b030a160a8eec6f91679476e351825105ba1a1c15d832f0519451e12886870ced41b625f906ca0e71a347049073052142fe17a837b217d2cb631c8b2ca0bb170c82e436d8e6e0db273bc72d1ced3b0e0a18ec28647103c191431d82aa0c72859c65f228d42be0a290ae9edb052c7b64f9d809e3e7275fc7131d7d07e61c981f8829b107c0a64f6781f23d9a2bcc149216515c62b88578a0f3193483c4ed389b23b4a7dbc6ff1f6d3b160188ec486c70bdc1b151b58d4a46d2872c69321c9452e0a2914aa3b3035c83243f788320fda8b5c14122d541661129058a3af050c08a50ad845642b21e5c5f7079507362fc81cca39b1c6c8e6446b81ca11aa18dc241063545ce0a79172a1eb178487a46ad8e3a1ab2877c43921dd454e32f91529b4305546d05057847e415a807c391201d21ce09d8872855b08ec156485b8e62216a87fc42121fd4756214883c919b1c6c4664ff58e0a3fd275ac03b1d693b5635780cb05853afe1cc8ebf1da90d8e124839906c546d638d86209cef17d473b8efe9ecb0bfc8da47f39de61fcc0b783749e67051c7b24885816617ec21d888508f619dc0b8817507ca3cca0fcc70503f22174878825704a600ac17f81190659474e21d85950b0147468c386208fcb1f941b3456b8ad61d743a151cf82d63c4a8e6c5c511993cee1218f3aa3971aa431251c9847e07ea3eac86d0faa0cfa8d0c3e923420fb28e3c07f00f209f482b80210169) (ReplayFast.packedGroup 6 0x223c1bd84d710da2a0c2f98b731d8a1a0c382930296bf32045bb4a45a522477a4a6c5fb0d163c724a3cec5092117162ca91f286870d0c55e452586e619ac2e244918df649021a1c343070a14943a48b79092223347f244918686291474981730a4a40fc3a48b79060643cc7f286a5236a12442028ee123ce251c31c894c948b0d0c5af8a4521360dcc1b886630dbe1b9c5bc863916e618bc7e48b7696bf32e41a18f07213643cc1b9837104c21b7c1818b5e9e0f2914783509ba3a20d0a783d31316f132e61a18525252a274a522c7490a49255603a82ee8c4f20cc26c856d0caa47f21f1c4cd07c611ca292cb7f148a1bec39784d9213648042ac85250b323d743868a4f073a4c2c65b86268a4b14943a746279e0e2242292d2012136291426c872f0e1a1bec5418a4f06920bcc1ce930b248a22445bb87d7109621bc34e8955067e482465c8205168e188c2928626a4030d0c1c28f1323a305ac4e9509b86860bec8ff89d29fdf100c1ea4b5f8d121854900925100d200aa5a1c04b009206d2526c683213529169678b4316c21d3c3418343070a05dc1b983711e2619ac36f86e70de63fbc96891d10b0e2dfc36f82f10a9a1c34396930d148a293426b85f525e92d0e1a186fb261e3e3c5af8b4321ae17cc9728a7d0692430c43c9208a5cb0bec972530f86860e140bb83711e260bc45bf854d0e1a1cb4527930d873a4c2c4488e3d168d4c2e1ce92b6a59f0d0c9678b60a5a305dc9688372a5eb14f4941c6fb25051f5616d87d49f9318348c38fc8a54b4b2442d527f8146116283cd2f5221513b61a4839905ee1c1c39890cf20f213b2915c39905ee15f42c1859b02ba4c2c39f51cd84923afa86bc4d909ae2d0a84dd27f0c49320627185b521ae3a121a1c34315c2426c5bc8fe513a64a5c64041c58eae071285dc38f0651426e3a48c80838b1e8c0e1c1c300b607127f2c62f16ed3f160b6907499032af41cc8b7e92a705b47424951820e04da1a1c34315c1253e86190e08c532af43148c9916ed18a634b8fc486870d0c3148731157a1c344a88b7f129e2d1c2a68e3d11223b9434d89d325e6293a4a7cc9912a22dfc4a789530e9e1ac455e870d0c521cd45bb86971dfe224c44887c30fae3f1450c839105d218b45b985fb1902293c125820b067e0aa415186370c6a0d3406a8e969f8b092496488749c7b1bec9864c9989c616d4742816d21ad3206351914704a2426c75182ba92a31d245bc862f16ee23342df89d28fab094485d462985ee2af21a1cf93157a0d0c9878b6115c213643a7870d0df625445418b7f0692491436a8b7706f61a7450c8bab17d2168c4aa8b470b32102438f8cb70c5208143ea495189b21d3c38686fb071e2dfc9228b7712a22fa42d19043168d2fa679892bd11221934437495596fe166c2d18fe5168d25467ae8951254a092450c49518d0a161c4a88955060a32042f9864d16e621d4762870507ce05745f4860f033e046c0fb8fc4990313648fe886f111e1f8c798855b06d12eae2c392a31eb90d0e55e870d1f261bec3a4930f16c213645708e3d1756253c5bc8a830692473464085f50caa0f145bb8c6d119a166c2b3883524561f5c425834297571d2471e858d1eba2de45418349239a32041e083c5193231b41bd80df14320714059879f17563d1c05551cd8692136438686fb0faa0814317924316ed38f626c931116f238f42fa865516ee2334352871b0b36159c41a89d31fa647345a34e3d871e0c1426c870d0df621bc41a931714324c5458085990862492c33c88471c7a0d7c2cd90c9119a1a445bb531592a2255498a531789b21bec43787e304920da48bf8b471d8a3d02988c70d1eba2de498885f516ee274c8e68b470a9a14f4659531192a2255426c86fb2622286498ac1f9262718e45b9531190de1f8c124867b06d2157c4e990c90d224a5c5bb530f85ee2b82986c4d70a7a32cc437530b9d060da286bc71f0812435c8b285368a6b05f42dc8ef50a694c263838f1490d321a4983c75d1ef54c163498f7aa57b1cbc39d8891257a223a942c4d7250949be40d86fb24de1402941c76b102e4a0a385c70b1e814c0e29e84d70df6206c93784fca0ef0e6c34d824b20ed3d0637d84d70a7a1dac7a0530182ba067a97fc86f106a159a97ec0cb0d5e3c4433a82bea5f71cb42fa869721914be62e181b8a5ef0b1c63b52f5911e1f8485f52f382da3d2e2de8e8c824f3d2c09352f18cd60a42871c59521c54bbe0b692d8a5db0f941ea45458df615141a7872aa5d705d42238584a5d31a1c14852e78b0e3a1a8ffc38523fd186e34b861aa5cb0e141b8816b13894b8e2d189ba9f3f11ec7cf88709fa71c2c29e84d7104a3f4a970cecd03314b7e11d82ee8cd343740b68668a5bb109c36352db8cfa4b1a334c66925a54b6622085bd0b014b5e01e80391c4d4b562be818f0b094b4e27185b70b094b4633a8582a59f05dc74252cd807600e419652cb8b76400286ec71d21b94b260ae8e84a58f0d1c1ed86fb0ff2206c81981dd0e520c940888500a3eb053c8fa52c58d2e39da961cf830e7d48fe37387469f43202c7b985f30cfa48fc7d04ef19de2211a7e1c5a31f8547468e8860ca58320e442352bf8416186a95ec86f204320cc81052bb8d424ae626086c68dab1cb436a40bd9e9a02f295bc69b1dc913a678f84e90b05)) (q (ReplayFast.packedGroup 6 0x223c3f083690cae46a4448884b0fae1c3439883490dfa18e4820862f06820cfc3958a531702141410285e51699076e18a835b03b607bc5918edd23c6282a948ca7114160c548d48a430faa499631c8b32a3c7164c31c8b330d1649942c98735125224ac8d491e314853b7618a835b03b62c8c2c98edd03dd49fe18b89daa48b0c5c4ce4f2b85ee1cc498591a911263cac448523982da067284dc5f30cfa1402819c39905ee1cc491c930a9e5721bc2b2850083df40cc84d831507320bdc55e924524f22e247958a2324fe2c448078edb03de295a93fc70d2586168c8218b569e572af484d839905ee1c3437d927913c225bc4b584d90e6209247958b1124fe2244447886f0fc20da4942c16102be2d7a93fc70d2616484c52b52798e9a2af2935c62d167149062fe8f1ca47339e48d488910aca21ba84dc31506b6076c819cb290e9a2cea440c70d0df6426a280c7310d36092c42a44ed87b619f437c870d069213b4395888110f63dcc40c9033062614028fbc541258e1caa8f9c70d067e0d0439582090282495225ac70d0bb612d425991f1067e0d0411583dca3e30d341a5900aa3df1b442b290cf8e62092433d8854a1370bdc39885890b3e13645f4503b8da6079a7c1cf830e853cae3408249086225bc4b587310df61364925815d02c2057c8e88a570d3638f65af90c88ad70da432986590ad527b650a90bf14fd1ea617b836910b609244f6468fa12248bc22184a2862f032c1d382db0d5e40ea18ac68f06f20e6417b870d219e1f5c3e890770f5238f41a486fd062e0c541a0833f045625043c4908e9283072c4a0493d8a7e176a44bd09b16891a3e3d4893d06f2092475f869706c63cb444b8f310b421a3c59c8f2b16393cce20f87669c7b0e3c1c889f296e7094435182dd057524f63d48379127a2ca43a68b3b0d263afc1248393141524f63d48a710dfa24f24a3c59f1ebd25063dc87b3041e18b40f3493d86f21c341cc82f70daa433c42587d70fa21ea41a483170e560d0407a841f0a0a3cca304c03311be182480d895e8f530e3c3d448e58d421a1426083c30d8d1ea638686fb06f20e6417b86d509ae13642768a7f14f20e441bc89f304923afc34b8c991529179638f91f68b5701dc03a83588b23135c5a6444f81fe481a223c69d0c491006095811b06ae056a199c71f0d3a100431041db8e722af43a683330732076c2238b692216113c448884b09232d145b98a7e889f0e6488588911096206c449885305ee18e434983050e5a1c3437d8b4516ca135c29e92090e0a21bc320863f069a195c43a815d0b2206740888491260613f43448649127a250457f844f22c21ae22c8c587128d16068f98b68888f47cc223457fa3ce477a223c74d16d107be0ae91a883b71ce41998abd1f92111c1cc874d0b02442c44787e11122212c3eb82f70c721a4c396870d0df6164c2d585910bca076c9048349133a23844728a8d13e605b48f8868b0afe07bc36e860e83b7164c3868a79126e24e44e08b4d14220d248f7816d067e094c0f7857f040a076a2f2c39904ca092485f8875133a05740cf819d21223b340db458187320bdc396870d0df62a645ab834909ae482443d887910da222c3268ee4888f2af439c83331f92111a22fc5f307b61ea2223c39905ee1d34396870d0df6164c93586930c72442c44885ab0b22111c9209238888f164c132824910ea05740cf819d0b02046c223845f016a17bc03c85528b571bec2d585e30bca270471e84d70a7a0ef44378ccf0d6e31da935c59313c249060b692628b230bdc39685909dbb1a4c124926510e9164676e859109aa0574437865710e948e64ed901b131532e61a38cb8a3531a6c8d451f38c5e426e8218b66a04f16b48134333a1362af43a691f315de1c3437d8ae90d262b7c26c8907120a2b7429e85a31ef63bc44488ad5104a212c4d48f1724120ccc1a383490c724af45318ae50b0e1c1485c91e71d1147e60ae91f8a46705a406381baa41f059c09681b8a3e747cc55e5201a4d6067c254927ea3e71d34574862f2471076e37981daa3cf02bc0b4819ea3bf1a24382860d07ca183c0f88e8909ce3d9408c8167025a043a21ec0af087a11e2770c6891de63b8401551d1874e47e284dcabd219a426a869c25521a5435e6408b80a19b05dc93c509b957a164c97789a89fcb1c1485c868908f211cc05783e5241e00aa7e4c5931d0d3b861f284729d8b1bec9424abd86862af25d5c6a921992dce1a492088c531c7c9194343868618a41d189d296bf17dc2fc81c4968f1e740e14a4f8b0e4b62314c34316be1d3c57086291dc22dfc17b873121ae1c341a183950df61b545b09245168e274c5bb85a3074e1a74961884517d2293c58088911756092c34d868510de3f4c50c88750be61b5c1bd8b731d8a4c0a783c11d00f607fa770c62915c20bdc1a1839516fe2d84922904316ed18a61a1862916bf0eac4e946298e9e18a438683430df62b845bf873105ee2d7c5a384d713a60e9c527930b1122212c43792090be60d245b9901b15052d7e2718fc50c520ba434383910e6a0d0c1ca86fb07660944807828d160207745af88931ee641345b985fb1e3932e6102833e96bf2dfc77f8b5e8c530d0c4e983ab0e9e274c1a183a707561c3437d8ae114322dfc527873105ee0924314869b261641dc5a388751122) (ReplayFast.packedGroup 6 0x7340ed839903d649fc0fc83199e623bfc2d08317049f277c64c89c083f317cc80781cd03b6172c18a83990e721c3417b873111221f5c437824f03f219f431c83190a03163c21a431984a21cd459d86870c5a490459c41f995f2135c57e862d19022c3a0f5c315151a18e454c91db074e26720e6c1db039a1bdc36586f90df61bf4591859f1e62223c4198f5f16661a2c30a8a7115f224ac0fc41cd83b60e6438682f70a02141441488910fae212c0e68a4b203629fc1a4833f0e56082c29f8896839b1c340ed85051052223c3f0889110961f5c3e885010c061eec132839905ee1cc42cf88810ad62fa40b0815f09be137418c901b05ee1c341cc8edd1456237c125907723e60dfc1a587eb0f5e1d540f581cc8a0b076c2e587b30a020c543ea87bb04ca076c2e583990e720bdc448888f0fa21f5c42587e1049e3e444e681db07321c3417b8731110215ac5f4899d02c2057c26f84dd0631082652b8f7514a9073610481cc86331c3476e834906820cfc3958141024608ac3c9878d0f06045418c803323e62502280c7bb0a02076c18a83990e1a0bdc398856516ca2bfc2f9867d12c620a444887d7109621bc3168b6711aa1c341a483410e5614145b9d0431689258e2808aff0f76076c2e587b3105f19f42f981db062a0e6438682f70e6222443eb884b10de20bc46aca7f086a2c8a417c70d06920d0419f872b0c5a14141028b670bca2d122b2c1db0b960c541cc87390e1a0bdc398859f11023cc45f488931122223c3eb87e10ad6159457c8b33136a426c521824f8e1a093c3a747bb8a02076c2e58f5c8f673cc418b8f908a03076c386900f1052224444787d710961f8428087b30f760bdc38683991dba403c0ed87310b3e22042b58be91256249c4948a4302c2057c26f84dd03f247cc1a48a708f67140438681db201e20a444787e11122212c3eb80b3062a0bdc39887b316ca17cc316863910de2d9c5b4906b10e22d148458f748f670bdc38683991dba1a34059900f03b60c54398859f110215ac5f489271252290c599815d02c2057c26f84dd24d618e458e91f31676066438f834905d21a745388f0b1fce046412b929e8a031c340ed900f1052224442580b30b0e14043d987bb927e250c59181f90a8239fc53f47b383b60c5444087b3148514062c3870d03b6403c414888f0fc222441cc82f70e621404325864906d221bc2ae8b650c724a8c5b445018b0e1c340ed900f1052224c7b9868d01660c543dd8b65149617cc31c850116d210bc7cf48299e624c2c2cf8a4a8f77161c059900f2546161c18a870d0f7617cc31c8f2b14ad1eee52987b3a60246a23acc69d0d8d1d5e38685470e551b4e2e586098e721d3a2a3c7290bb6038420e91f08a8b4b248d444e1a36e06fa21ac84b23ed0d96350902c849f0ba41d38b7319720f1a107c4410b0907be39a8f1c83b7076c1a18b2883b70bdc386839903de442c44887d71dba212c3e883150e62076c2a2820f02ba05840af824f06ca0d2437e863920f20d0439586410c7e138426e85a320822fa42fb85f90b0e23043ac819d0f6604440f3831886cb093c0ed820f02be05842a282f70e1a0e640f7910b11221f5c76e88930f861f0434983650d921be450589b5049219ec867843508622be49098a430da6082442f4365849e076c107815f02c2151417b870d073207bc88588910fae3b7444986930e62282c49391ef16be21ba127c54506ca1bf4127436584ca076c107815f02c205742a282f70e1a0e640f7910b11221f5c76e884b0fa20c543988365069218e41a0872b0c8218fc27084dd0b4641045f485f70bf2161c0ce8111063200cc81d44e1828220a21b2c545049f1d5c126d01b14e1083e8d488d5041e1be437e824d20364914515424da4fe294a107c8d505ee0e640f7910b111e1f841b48249049a093c32b864b06ca46a42a281db0e1a22443eb8edd10961cc443784e109be137430483490c5e0d0419f872b0c8218fc0a0820f0a8e20bc3dd4609a216224c7b9837f0fd61d5401a860891ab07bc2a282f70732442c44787e106d20924505454583b60bdc386839903de442c44887d71dba212c3e8888f0d261bec31c84d923fa1b5432b85f70bf221d40b0815f11aa09944b183490a8a0d04904864102461e4c3c687b30ea6079c018831892c709941bf87e91db523560ed81ef0d260e64885888f05ee1c3437d91fd0cae21d40af816102ba17e42fb84d90daa18e444887d71dba212c40d88930f861f0418a903d11aa0d2483c854506824824460925491ab17e42fb86490cae1bec4b186d316be00cc017880f11be235445882710b0e0e9c162819d078e310408c8da092c723044b146d3858e217c8d586d304e200bc3a891a28da700cc3699162a07b442c447870d0df647f426c88910fae3b7440d858d101e2d7a76ec04500860d1276dc79f0385258e462903c8eaf478c13281db03de3b740ae816102be499413283992216224442587d7111e1a4c18a870d05ee1bec31c84d923fa257c4b186d50caa17dc2fc8edb0eaa1d5c58487eb0f2216341bf8fc10692151409183409dbb0e64885888f0fc21c3417b83691dba195c94886fb23f9478e0ed81ef07321c3417b91e302c2057c932910b111e1bec31c91fd12be258c5af51e38732442c44787e105ee0da4124863914353b7617b83992216)))) (q (q (q (ReplayFast.packedGroup 6 0x76c15e8aff11022be215ec2f70e1a0e6444887d71dba22543af888f1066212c40d816503b60af41e888811eee2c721e8cb4503d62c8a15ec16503b60bdc1cc888f0fc205c4124836902ba0af41bfc881063307344da42bd8b963d740ae88950ebe2d9459185410d5e07342c08f9105c61a0c2ed84a90d8d093e06581b484131b447af41cd874e170c746417182ca03ec0ed8a151102282a0b2c1db0e1a05c4282839901f605c444787e10f521cc417b889102ca1be438685f310de1354301815d03b60c541048feb039a19fc7429075049a135c4da424d8df22bf453c8501163907361cc80fb02e2223c3f087a902ba1cc417b889102ca1be438685f310de13547f5837e82eb3bec2234165873203ec0b8888f0fc21ea40ae8891104a1cd40ed85cb062a1ce438681650b2a3fac8e986dd09aa13ac271859b02ea42fc96c874f0d0a4abc2609093250210f405881cd1f7a14fc7eb41cd969a24e47448a7882eb165450d8a0b1422262c3449303022248e20b2c39901f605c444787e10f520574448881b03b6059412490bf1d0a1b4c35081751612299c57c8afd0d061c147628a4f135905d617b870d073222443eb8edd112a1d7c425881b02e2076c0ba869b149207ac5214175873203ec0b8888f0fc21ea417b870d11221f5c76e88950ebe212c40d81db062a1cc40ba85a103d6290c0e68b39041621fc162831883d714fc2d086fb0b1e135c4078756839b223c3f088930f8605c407d839914860c642a282c5230e0a8c102844682eb0574448884b1036224c428870d14922d3453c8b1d0d061c1437d85410b1e1cac9378347069a1834307811101ee044c1eb918721160ca43c084f9088e1bcc3fd83d109b62d4c8be92be82cb0e6407d8171111e1f843d4815d05ee1c3444887d71dba22543af884b03b623047428a110b42282c0b28547241105c60ed839902e23cc477f85a1049e05b41d38f4a82e31cc417b8891049a17cc38686f910de135444787e10e6a073435182e303d6165421d8feb24564abc0ba8171048a0af475341eb911e1f8417b870d073222443eb824d0e6217cc37c886f039a212c07d81db062a07ac325824914060fa44f9850114150fa637c870d06920cfc395862d040a14fc5108f75142107ae44787e1049a1cc417b88910be61c3437c886f06fe0e641b4815d03d6093433f8399111e1f8485f82f706d2057439888910be61c3437c886f09aa076c18a9075136a14044ce437f8e1a1be407d81db062a280c33e8a0b02ca150421a84ed13e5073607d839905ee18e4511824906d205740e6431996661a0c57c82f70732223c3f0836902ba22543af80fb03b61c342b584330d8e161c254837f08b9093618c824d0d0a1a8c17192b88633223c3f0873501f6076c1cc870d05ee093435182e30632161c0b28249217e0da40ae84330b1e2c2448c891d14ce1a0c38286c709d20fa4306443387322ccc2a2856b0d0648ac36383e9888a109c1f4416582ca280a18cc24d05c61a8c44a875f111e1f84448884b01f6076c18a83990e1a0bdc18c836902ba16442198a031612246448e8af9217e1a0c37d854114ce1b1c395870509520d1c93785db0222166c77b83288b230b8c351888f0fc22244425881b01f6076c2e5831507321c3417b87310dba135437984e30a9a15ac37d854110de13ec3958cb302220d1c1a483a7065226722b5cb330a8a1a0c96e8fe088670c540ed80fb05ee0e6444787e106d2057438684330ad612a4363868320ea276a2b5c8950ebe224440d889310161cc41bf845d0df6150443784fb0c92044492d845888bb223c3f088931016282c2a28681218110ce17b8399111e1f841b4815d0e1a22443eb8edd112a1d7c4258893101603ec0ed87310d9610cc1bf83d10c8e117422c845707ae10642a285410e560d341a5856581b2402a2a2cb3314161a0c85f860d0e0a29c2219c4a90d8e1a0c5998e850b210f4636888950ebe224c1bf88550d02282c26b8e8514210dfe21785850b36176c2a0853f1d0a2c7218cc73501f609141248a1b0bf61a0c78e424d8da6076a0fcc679140507ae57c84d71d0a2bf20e6cb3b09ae3a145ab41658b1e282a07dc0fb0df21bec59980fb0dfa1bec12640fb839a1cd40ed870d03d614140fc80fb0b2a1a3421d91e91fe2109c41e83ed07a247ac9158245091619da07dc70d03b607340f585051126224442588950ebe0bdc1cc87d71dba07e410483190ab2099418a87310a8a41dc8d4837f02ba1f9c2b285f30c5a21bc26a80fb0a8218e426b872b068e05945878b1115fa0ba47ba908b148905962c792da81f703ec3cb8af9213610cc0b2456592be2c24599858f0a821d5c2d08e85169915165298a43147a163c33e843484131c340ed85051122212c3eb839905ee0d2419f872b040a150429f820904162ce45998b1d1eea18e459d420994a6292431c862d041114161cc8ee51e624c2c7c485a1193229220fcc1eb039a0e6438682f7112222543eb884b0ebe3b740fc901b063307ac0e681db062a28ac46f8a71235215040ae83190eae17142c78a66863316847428a7883f3224442581db0e1a0d2439585410a7e290c2a28b1c83d7073439a8251129a07340ed8399063207ac1a481db07321c3417b88910fae212c19f872b040a150429f8b330c5a2c742f28b3883d709440e68735129a) (ReplayFast.packedGroup 6 0xbfc2ef824c85ff1c3437d82f71966333c651835d01c212b431391f11f51093604689e7020e2d7429e83150cc23c420cdc53d0e1a1bec17b819b19be329c65b85ed06ba335431380e1095a21ec8f89208833719e4218870d0df6136417b873123fa21bc32d886310f618fc40486b5241212c48f84165820e02345ae853d1722172c224819b0b2e337c2f681c319aa1e8c07088130c7e12da083c16525ce09343a48165049a16dc38e8ff7020e1bec3a583eb0686150417f862f1932277a17fc70d14ae2a641a4872b10f61f849524107849a1d2412681650b6e1c747fb843309c61cd43a583eb06864bac871838f08ba17ec38286f5020e0bfc17e804f096a136c26f862f0cf212bc27488cd080e0eec81444e98d2a28844b382c71dee1ae40ae88630fc2216a26fc04f05fa0bfc4b68e9489b7295c46b84070c5e295225acb11123218bc2038b0e88bb059425a86390c5a32645c4443382ca09341c685b70e3a3fdc27186fb0e1a1d2c3a483430a820fac871901b08663a140ae885b0fc6212c395845d25b612d686b862f170511765888639161111164f084358c72276a219ca570c72294a1f5c3ab0cd1093612683e9811a279a1e8c0791fe50dfe0658e9886bf163c58a424d92a605961268164820f1ccc38e86f50a6e3ae40a98107025d09363a4824c86331d2c55e42bd93be18bc4f0424d842a2784317904313bd08561d5917e82cb02340b28b6d0e9a0d0c04682bd0b1215040469043171a18b45c386830629073639581c586922a720b2c08d16da05943a7419b811a07ac344831482cb05942cb85870df6023438682f71722260458a819b0bea2e3438f81c524960e541cb89e714ba16bc35492772466483c94f41c58bf217dc4bf89830b9607120cdc6790862023426c86fb0e1a0bdc398886f0fc620d42b6815d13ce066c0e691d114b9073617b8f7883371364398886f106a15b44f3815d06be43240e6869514b905960b283790b96136437d808d0e1a0bdc398898312fe08541c78391162a289c12487e502ba05840af8b5f13ce21bc2d7819b0fc6432a10ac08d042a2e420b2c08d02ca16345c8824d162907160b0815f0389093604682158c5e0c620b2c6fb011a1c3417b8165042a0934344808d062a17d418cd02717190c5626c86fb011a1c3417b873123fa1dac43d88170e5613e41a483d720462a7210ac08d0a7208542c681db1629085610a86fb011a1c3417b816597222c540b282bd8bea410c5c641658cf210c426c87310ed621bc4038817106a48642d68164849b02340f542158a72076a0f5cb910c722e1a0edc5ad1e1d05d60b681b682e303d4829416582ba480207dc3cd07d503c616e86c6817f14fc58e408d8732076c0b2808d1e623bfc2cf85a1112d02360ed870d02e202fc07d8881148602342f986f90cfe40ca046c0bf03b603ec4408a430732223c3f08171217e29c42cf808d112220940b285cb0e1a0bdc59986890e0a03c42a68b1d0a7e41a48358f1707e607ac3648215167609340ba8b38849b22443eb870d04161c9c19f41eb90961c3417b87310e5621bc19d860f2116317a078c1db01f62204599839905ee05c4124888f0fc226d485f8a71011a0da40ae831503d61b2439282151676495c3828689125624a48ef860f0c1a02bc8f381f70332118c08d8f390102030c0784215817e076c07d888114861a6c493839905ee05c4124888f0fc2167c1b4870d11221f5c76e88950ebe224c25a855f219d07ae0ed80fb11022ccc1cc82f702e2223c3f089b5217e29c4493892b1252167c046870d11221f5c76e88950ebe212c18a81eb0eae161c2bf41eb8a060e6444787e102e2076c07d8881017e290c17b8249124e0da40af81610b3e1c3444887d71dba22543af884b0e6207ac324886f09be15742a391f283d7076c07d888107320bdc0b88249111e1f8405f8a43124e0da40af81610e1a22443eb8edd10963cac2fb872923e503ee17b889102ca1c343988b230df603ec5b285f30c5a21bc5b3906b16e503ee448884b02ca2c8c37d870d03b6150439583470732223c3f080fb13da250c49f808d05ee05c4124836902ba0c5438290b91d12273405786890332479c088858724dd023605f817102ca076c2e583990e1a3d74046859f1102290c73d8af8811b02fc17b8399111e1f840b8824906d21c3444887d71dba22543af884b103605940ed8a4b15fe2c8c34d868107a21bec2a081eb0e560d348218b67041639dc1a2808d0f35030635084a0817f0bdc1cc888f0fc205c4124836902ba42fc448884b02ca03ec0ed83150e1a1cc405f85f30df218e443780c1049a41ac10a888106322c7210ac6f90c0624fc4a18b690d460b8c3428b23168a1504395862d068e1b1c5b384cd09a2179475a8215200d093639882f7112202fc2f9870d0df221bc0b8867f0732223c3f0824906d2057485f816503b60c54835824d06fe076c2e581651eba02fc37c882f15fd030644787e106d2057453f84dd133a073453c40bf85ee0e6444787e102e209241b4815d217e059407d81db0b960c5439c870d057a02fc4408b33125224ac53889b50e9e0e9c1719257078e42641ab808109a2030205fc88f0fc22244425893f128627b45b28b230e0a1a2437d85410e560d1c1f3860f217207dc0f88e891de602bc12e80a1017e4a4c04042bd82ca)) (q (ReplayFast.packedGroup 6 0x41c2a6819b0df61c3417b873114fe2d14248834909ae21ec4e6886d0756323465983c1072e328c525837b201e28520e2c19b02ca161c08386fb011a1c3417b8731130226145ae8a9d09ae14f41a4920910f621b42f985f5170e2e3434481c5068615343a78589172a323434e8b6d0782221465181eb86f6289a0e2c08d13ce49345b685cb020e02345ae84d70e621c3417b86fb03362a741a4920910f621b43f0897f1306279c942885b242629720cdc1c502ca07ac1a1858f0336161c3a48b111eba247448c862f0c722c3c58481f10b7e26b20f8c705071e47b446682fd03e20b361dd8326838b066c16685bb03360b34871838f0dba1bcc96692610e9205942c388b713c218e40e289da859f498408389c0859b066c3a4816503d60d0c2c48b690c5e2d9c16685c713990b3646683ab139907ae3a5819b82ca066c2c392ef07d10716344870523da07c4307419b82ca02340cd83430b122db20cdc08d033616cc4f3419b811a05943a68b91020e2db40f58981130a163458a862f171a161c78785ed071e1a9c21b849d1fca0d5c8804165862a07141a18541020e066c26b84d909aa059437d870d0e922d5c5a28a79059a0d2439588830b2a1d7c57e84af0bb618bc2cd82cf16a50c660ea8220862b041c0cd84d709b213540b2874916ae2d1431c862f169a2d4c2dd87051d4a1c6c352893712724bac7b282ff880a1882166cffb0b7e27020e6c6a50e360eac2df8746833705943a48165020e1bec386819b038a0d0c2a681cd059a0bfc2fa86550bee0c54352871b063223342cd8fd3106a210c43385db01c20ea443d88791032208427d84f90a26050c20a81bf22a21e721d4c6fb0e1a1cac24883490b7e267218cc3ab077632341a4899c862b066c08381c50a9a0d0c0e686fb02ca0b3417f86550bea1c3454a83490e56323443d83c1077620cc6518cb310ce0d745b389df02da30b217fc1650df61c3417b873110de21b47a0884310f600c439583491532238c4ce862f0eae0eac94c8a94859b1c3417b873114f20d24395887b106621b42fa8655191a2d4c1dd88cd0b36159c4e085bf168907361c7819b020e07142a6834302ca1bec0e682ff0caa328c66f83190e0a0c54352871b07d621ec43c888310662064410875f10ce203c27d84f907ae3fd41d488cd1966166c1ae8515185a010c19b8575191a2da41668a1487530ea41d583bd0866264497b898a87d7059438d86a506321bec386872b2536188c22e920b07d6422c41188251fee2064421859b101e3b142a385db0d1212bc48d445d82ca1c6c35286fb12de25ac21988cd0b363f4c421875688670eac4f04315833607141a181070a9a073417f83190e0a337c1c78ca30caa17d40b286fb12ca2e2418a887b1066219c5b389df02da0eac616835d19650c561c7870d0e560d1c1a5863f21720c541928ea318be0cec19a8c0f19660eac09b43198caa17cc0b28f8d0d4a1c6c18c859b1fa620d44ed88670b7e2d9218ccf8d0be623341d589da85ff0e3c0cd81c50686059437d870d05ee1cc44368f41104621ec088872b068e0c9401d83eb057a0c641d5870505fe406c1e383290cba1a2490686e70e8e16fc2cc43eb8d4a1c6c94d862307e6422c289859b1fed0c66911862f0c722e020e6c38f0336041c0e2854d0686059437d870d05ee1cc45ab8639169a1c140e685f50caa337c5a9871b063221ec41982cf0b361d142b392cb16890b3e46683ab13810b361dd83c50e8e31dc2cd82cd059e050c2ed84b320150c662fa8b530e361a941c78ca3126a1c343958347069618fc85c8623062a0c9484583a91fee32cc19b835d1382303c0d38c2c862b064c08d8bb7026603641ee8c0e839b1bec31c8b4d0e0a21bc436876b05fe210c43d88170cba1a2439584fb15fa0d1c3178111095e0c945a985db03ee07c438d86230b363fdc10c41c58e9605920cdc1650a820c620b2c08d020e059426b8b5c82cb066c0b286b1020e1bec046870d05ee1cc40e2853d062a15344c1897f162a117c5c381cd07d62a741a4872b191a21ec1e083c51032328c63b84fb09f20dec11a814308322c621f5c5f5171a1a7432a86490d062c541c787052036328c526860f0c1a289c84583d705c613e463b86c7103a09ac254912a839b059404686fb0e1a1cc429e82f703362c5422f8b870d0621b497a887b0e0a073218ac74d02c907160468b5c833707140838165011a0fac21992790b961534342831516da165466f819a862b0594046859d062a17d432a8b8d0ace1a7441a8fd310361b5c76241c5820e059404683eb086649e42e5854d08ba165425883c1071e0714719445d8df6023438682f70e62260c4bf8b8716da17cc437886d108621ec22e44b1820e172c2a686fb0e1a0bdc3988cdf10de21b47a0884310f600c4088808d1306279c22e923916d911762ce8756886702340838b5c87d7150493c42ff8a824a0a0b2c74f02ca164c046824da4c605b44f3419b8df6023438682f70e6221b47a0887b022248241a48a9d071e48e44f34165811a2db417b870d011a041c5ae853d03d61bec4f3897f13062e440b28b15049a29740cd8a9d06921cac43d862702ba4742126c679086213642e582f70e620e5c12586cd0d2a05840af8e3c83370e3c0468b1513ce041c5ae853d12fe260c1d387d5144e09240cd85eb0bd2) (ReplayFast.packedGroup 6 0x11ca30dc61b13cd19260cb84768c370f640f786570b6f16dc57743d98c360f621f4c3e915cd186e36e8fc50c9111164d4839b13210f661ec85030ead0f664e0861b07b207bc38285a1157a1d3422246498c920f6432d85a30eaf07bc2e289c1208618b44ef465b939a19260f78649011a0f643ab85a3156e07bc324808d2086196c563475783de1d5c324465b8b8a18b40f746498cb6195c3a686488cb7195c30d83d903de2af42cf8ade8c9307bc3b485c48c3707bc36f8ab1011a2b6430d8b230cb626d230dc1ef1562023456c838112520f642e286df0dae168c4da8b1d074619247f190f302f205ec335929f24d515b63ac8ad687b30f642b681ef0dbe186a354c08d15610f662b681ef0dbe0f64354831b0f672b7c3abc08d15750fa60468ac687b31ecc37b85c503de0fa422483d90ada1c1436b863924461a9c813921316ae295c7e9869b11223dea1ecc4d90e0e2af434b85890c721ed44b7896b102e210427d84f91dce0f6407081430ead1ece1f481ef0b8a1bdc3d986b109b21124383874d157a1a5c3da8817108213ec27c8ee702860f643ddc0e1037e12e67b784b88f6b3c247ec47b383de162493c47a98636151e565808d15d10fa61f4874d0ada07bc36f85470c372ac4046831b15b1151e0f7869707d21ac438385c50dae1aa47ae854707b63edc3168b670c363f545b945478d5207bc34b856d0e0a1b7c18d85470f4b023455646a98d5215b21f4c56d03de171436e83e90f4a1ea434b8b111f6e3f145b447a996761e960f786390b891a5e2a08abc87d307bc2e283e90c7215b40f787070b8a1b7436b8b6916762c447db8fc31de214e45ab86970b5e40bc29643e987d215b23c9c14b01c23dc23b4c63915d11d96201849c8eb3023455747578c7a3cfa30dc6a70d422e222b6c9a50ada186c393c73d0db326a480889908c3707bc2e286d7112226d431c862d13c2277c34e8fd30c4210244e0456d83de151604689a4871314ec82a42cf94660e6451c41ef8c3607bc3a48b9283df07bc52c82cf073a2b3a167c9e3059e195c57542cf859e278a1b0c4d907b6163427f42dd8b66127a167cacf03de296459e85c50dee0b741678b5885bb0bdc38981ef14b21a6c3968b3d0b8a17cc37b86dd09ae21bc3f1889110b61d0c0ae85a320ea2daa167c73d05ee1c4c2f98893111e1f848fe885b16d60574776842f0876426c58941ef8c3607bc16e8aeb167a17142f986f709820b3c5b589e309b210dc90980cb1e222dec8e0859b0b8616241f98b590e2214ec2898823104a20cc8fe8891206a219c1b086510e850b3e0f7861b09820b3c4f141ef93c60e242cd85c5162619f459e82dd15d607bc30d86f70dba032c7e28b6b09b210c42d1859f16b22dec2638acf093e1c4c17b840925f62e2a1c4cb130b8a2cf40f7897912ea186c35886f70dba0e2422dcfc516d50e26218858d09b219f41ed872d0be614544238fb7106e20d440588551036116c22b869709fe08c420e80dd028e15120f7c1ef144a09241238aeb14b20b761c491cf13c507be1c9861b0ada296416e8687167a07bc5b5864b048a1714146829103ba028c3348f0b162519a61ed90c5075115b60f78b6b167a25dc4bd824b15d60e1c2b685890b1a2dec3348b128adb092c57584cf02ba0e1c30d8687167a07bc5b584d90cb2194c122872d0b8a1b6c36c856d106e3e848d98b1283df07bc575838903de2bac36f82451f9d07be30d8245049629641248a250db61a1c0f74725868a0fcc923471d8c56277232dc3810cb51b3629d8b588c371b3439c874f0e3a186c5b5471d8dee171436687250dbe1c7457547258e5a17cc3928b3d171e2b3c26c86930e260e6417b886f11221d0c2d1904316b11c965c7862b17151c7618d89e28da7091c16391aa8d9b278c36b86a517251b2e07b86c9828645e235ac4d924b91aa636e8fc487d31b741f446a587564a82351c5bb041d19a634691431d59196e1d190d08caf1b7c18d461b8dba186a324c38106e1191e3f687a48c873dfc3c0461b8b523b5a30ac6c70cc212722fcc2e30d8d17de28f854c8b8b1c145c28b330dbe2b0c0838ae50636276a2dbc10715a516464c882c71315160687f84a08aff2cb457a456b9676499459e455d8c5e18ac5c2454795be2b645728fb715a915163b286428a2b211c86383a88a0b10942054501820a13b604b818289d71a4c7e044e989c616e487144df85e61c0c43644db8756400226ac14b046a402a25ac6a70dae1b643118eab055708ec0ea82ab043112ce3c787b5141d12c62249186894b136427c4491886e1304239445d880a1c8212dc25b1e3511667b19140886703d43b443e388720f8a20ac68924a10fae341875887d3164c92943a98dfe41321a1c70f0c350c6e1d191fe862b1a1495442cf8b7a497a126c6ff23b9074e0e9831a83e30d1c25241cd8862162c22c41c582861da20cdc835107621bc796865706cd0596260849c820f0594083819b0e961d247ae83430b1e2c4431789ad039a2c3a0cdc10702ca02340cd835f0685066e0468165020e161c58a858d049a2db2083c19b02ca161c08386fb0e1a0bdc39881c50e661d2c3a483430a9a15040f89261059e135c4ce88b3116e27841a4862f0c7248244ef89db10f61a94344886d110a32344c583c106f6328a0f8c165038a1d2c1a185890a82))) (q (q (ReplayFast.packedGroup 6 0xc3c0898353000e004c3b3863b03d104960928c710286303c0e087a0844b12345e841c1824a31c411a80df02862044018878f0ece2b5c6ea4125838204943c185fb0c0208945d780370122415c0c58c4519360c4c0a1811301e603d4777804b180d08960928f4701b208945e88085014e09944bf877f1889089606c8225024a38cc622814321121dfe1368e76844b0c145b88c45062639da0e0cc2503822ebc0928f47028645046598ca7172a326a0e0cc2501ee204409287830286044c1828b71188a089411881c0844b089402f8ad70826375465d87910efe12248328bd0902301144084cb381ee04943c18113060a0c4c5b88c448383309407b81250f06050c089830516e231141898c9b03822e561df8c708383050c612803101be1d9c3be81c117a2457c14d8811952a31620e0c0310286037c3b387a1006e089408886ef0de218042ff8049011e00ac0878151091a330c0e085cb0ba232fc22cc42b0aad089608880310dde1bc430085ff197a44e454a8c59008a17841128c71044e050c6598cad19be0a5c14d8bd10092204422c803701ca023c0158b95019911664088a9518b208946388227008a44e40188baf194e1162408c22518e22a5462c8031008a17841138143197a44e46598cad19be0a6c5e882970d6e1d9c408906f00f201d47b684bb197e172c2ab4cdf997a1adc89c8fa49967089c02282990d6e3e92653c5fb0c02099413490711889089666f8bd119662ebc0428125152a31642f0804522723d1c0188143194e311411287670efa02e2659c3bf0c0217ec82b8c45152a316409287ad0f06326c189905904ca39fc0488cb29cff19b432f922f08e60634659cc2501ee32ca66fc1250bc21e0c0248e33188a050c66f8037011e3bbc0798281193639ee1898112850319b432f8281032e11cc8484cdf952a316409287ad0bc238cc6228baf19be39de1df8c9a9cdf293c71ec18f198138ce0248243024a3d1c2fd860100762dc40fe9057060a09945d79089213e04ec6128963180d337e1369058824b2a543c6803118b2011466f8c07027608ac6ea8763024a17860708cbc824b316466f8c070f1a375409287fd0856108c65f8cbb0a1a18641fd412598b2337c603813b045600c4022878d1baa1d8c37186f10dd217f436d8125197e447c7ce8cbb1c664252092cc5919be301c09d822b006201143c68dd50ec6056409285030a0a330c2f0854e824b03d409d81251c670cf465683b901be31c26eacc070bfa17fc20684131976102c281887299bf31641e28c71044e01140188ad70286037c3b14cd583463ed2282c5030bfa17fc2858511197e141465d4ccf808a08ac3b14ad7881a2b5c2098cb9944632ea65bc6f10db609ec1948b549967050c0894ca792fe09940534ca380963e5a646c1691ddd32062fe8601052e0a7c1108c5898ef037c27082d09797034c06f8bca98bf17f42fd8b8f0aba2e2a620c62d0c562e3a616cc0101fa2f8a607c0df037d0b0e332866f009201341614bff867a300a5f4c5fd0c0208ec10e4bb7807218042ff809701fe00aa5cac1af021d2df605d8b739e9a1e740df41eb95de07ac54e4b5f97fe18646044b5b98362fec19d8c1e965717ec5958b930c5a2e1a595c5fd171916de2db8b4095eb2bd46634b11883e10746684b098bf617fc88b4af58c32317256bc419083e32fa557cc4522c6316254ac5fd0c0243e2546c26b04da30ea53ccbaf177213d45cc4a718c0e312a4f6c9ed18f1284633786f1142125fe2fd860112fd294e6248b9f08a23112527cbaf08a632f2526c66f0cbe3b62525cba91936114464f4a498bf617fc41e83ef0b2e25aa18fc1fd063e0a42522c23b1df128e61178233187528ce11980df05ad28ae6298619190d288e2fe85ff0a42102a510cc370c0e3162508d1af06e9283e1638a5c94171bc436d90ba8fdb19b432f87ec93bb18042ff89dc93e70c3c625438d871a07f24f6cbe309ea31c24eed10d1e3d09ee2fd860104f625fe11f81fc92df31343038cc092d719b42fd865f0bfe109c23c83ee88b32ebc61280d9028611624b2cc470c0e32ea4b1c10522b5257e185830f1ba92536179833e924f249c5bd494183de4b347cc4935828606fa493cabd1655246e2158f3c91bf2af45bd48d582d606d2460c7070b3e162437d86970f6a438244bc6970e552216035854e8d571aac21b84a69107019c03585569103019c035855290ff1a842208735093a1b1c25085bd235921b60be859325b1216e025804f0a6d1c963738f5a86871c3c105873d073a224c44888510fae1c941a148558dca4002421c0fd203920ee027919c8b5716ac1e34835870a39ba329c1a522c90a9e0a8904685430a9c32982a0905f0e148e74829819a3ed480a4821886e49c2407c4230815161639a927d0b091b5626b87110da9202626c8fda8fdb02bc23d47eb873243923f3d0b106e20dcc36f86e70606198c33582610c1a18841e6802a8fab0f9423d47d188921662166c1ef05991ebe1d18e908d4b024401545c58d2e2df429d8b5a87b3174c72741ef8d4a07bc1ec85c50c721d244f047698f0a1d5402a81128d4b0f6436b86a48eb30edc8bf4165886e0592382c705156d1d5e565810715d11c160838adc8cb708b416887c90f5e1d9c00481e48c371a3494e43d987b22d041ec861a8caf074413146498c92) (ReplayFast.packedGroup 6 0x61e0928c250f9a32fc00e85cb044a3d9a092ccbf029600742e5801317d61f6c0c3818517a2326c5d780d3024a021489347cd997e0284660801d0b96004c5f58cbd083603843e68c250fb606145e88baf149e46548d147cd803a02842f7865f0cda11cc3778cc102ba160c2d982c288b314347b342c3935a26d42c689cc844b140c28687cc81430074050814b0bd232fa050c01317d6064c5d78189184a06545488c9a803b004c5f58039003a02841618413044a053c07e84590312064c7cb81b1025d11660098beb044a03f405082c3082600e466089dd10ed089605082c3082619b432f8c07044a203c6608f5d223e11ca209c6e30dde012c027853285870284281801d0bfa446c28f8cbb2242301c22c8049009a2f4462c813d01a6104c30c822b113222a43ad82c30f16309407c812290ef00e477787ed1eb91166050801d0a3e301c40782251982004c5f581570cda197c7ae845908e520465bb8b390b122d9a3efc7df16f50286050801317d6055c43b40a180262fac05091f5180e08946608039197e20444ee804f197614342ea89ba90ef004c5f580a123ea301c112803910ee22144ee487780262fac05091f5180e0894660866d0cbe153c215918a9023004c5f580a123ea301c1128cbf1982007432f85fd0baa26c44e289bb0b1a14344d58877197508960098beb03120892407c01317d600e430085ff13ba4434112caaf1849028600e801317d600e433686ef0cde0894025814f01fa411c0d88eef014202bc0c98cc10b063d72112cc070586089461242c3803a004c5f5803901fe1f6c0b481ad1dde2f44656804d05863164640833d11950896408801d0cda197c5578cc1044a462c5578cc1003a004c5f5848519762d847b3850d101d2d860098beb0baa203a56bc13d01f22dd2112c0e101a6089465e480f901e32fa557c13d00262fac0ca819319362ebc548c0d9024a3b048a0481180262fac2ac816d184a3c7c07c81950326326c5d780d9024a41ea407c157085615523efc5fb0bfa2dba1a9c0fd1ddd05160d88532803b330c00e8cc1028a30942ad866d0dde15f42e68b60828b004c5f58145030a2eba0a2c01317d61f6c5e8801d1982330c2e6917b1e9a2d1a00ec01d00262fac0f481451986174465f414580262fac1a98cbf031206540c98c2519362ebc0a581448fb701245db47cd997617862fe85ff101d0d4e00e801317d607a60ab8458803b007465e85d31985007665e801317d6038400e8c2503d205246429135188a06540c981c319362ebc3cf826d050f3d1c84f41e9803a30940098beb032a064c64d8baf028b44a4092c26504da09ac622897f18e10076009818917d5004e0098125190a0444119822f18e232dc6224013803a049464281450026301c07a8353175e0a1c08985e103d10a1e0928c850bf61804182830f0616311464d828704010d4e0098c0701ea007465e8125190a051408886650bf6197c06e81e902260c141878c45196e0cbc6388c590d8e0cec35b8aca83d3010c0928c85028a00c43c391391d91004e00e8cbd024a32140a28031009607a41a9878701c21f6c5e880410ec63d1c3d687cd188a0c3c8a58113184a03cc00981e50d4a2ebc8d1826d149e38f464d46a58c0217fc01b86a48f9b007465e80e1006207a40928c85028a1f6c5e880410ec63d1c1a987870096044437886010bfe1b6c01d87cd060a0ca408980f301ee00ac6128091175e39bc8d147cd824a044465b8c71008232140a280310bf61804197820118b209943e647db803a32f407083530f0e07a40258125190a051401885fb0c021f6c63887df188a00ec4b18c2501ee044c182830b065e080464d8c5904ca0a1c6678baf1e8e18ea3efc3530f0e1f6c638801d197a03840f4804b024a32140a28031061e452c0898c25000e004c4b18763006e1eb45d7826903c91f6e0258125190a05140888cb7188a0c3c8a58113184a03cc4b181a300de04ba1a9c01d0bc20d4a3c4c23b055e3be21a9c01d197a07a40928c85028a00c4332865f1d92011c0228041197631645e8835300fe109477c8cbf055e1ca463886c70d6e2e3a1a9c031003a32f40f48125190a0514764804117a2011c65d8a23092e32fc66185cf008a31640928c85028a17ec1a9832f188a07040e4435382221bc42fe86db1d460caa0f4c40d0836104465c8cbe803b07a461280f7024a321400e830502221bc436d832b028a044c3c1879f196e1e2200ec1e9184a03dc0928c85028a007408987830f3e0d4c3c4cc0f18e10d4e0928111196e07a461280f7190a051400e81130f121f7c3c387b1046e17f41a98be9155e1b143bfc639152118ee04380db014d00760f48c25024a321411b8145022200c437186ef0de21ba42fd86010db60c3c1858c45193600ec65b801d04020cbc1438c7104ca31645d780db008a427c3b98767213a2b5c65d84891f3507a60928c85028a04440f480df01b2034c6388baf17a232dc01b818b009212344b1913f1986301c282817083d304946428145037e049464287a10f461f2c0e08c450c760c140f4463b824a32140888cb718e208cc0a280310bf61804100832f04ca316484e82d119760a6c2448bd083d3049464281110382311465b8c7104661e843cf8783028a00c4089800701ea1d9c56b8c0683831e843ed879f0f5a1e0c0a28031045e)) (q (ReplayFast.packedGroup 6 0x12dc2ec801101be0f1463a4011896e0a5400981db16122c44454850b029617ec2ff887700621d8c0328f470f0620141f7801303b62c2445485d9198e11242368bb30152003400891d70a760fd243bc4b70bb20a5400981db16122c44454850b02960d1c2fd85ff16360fbc4658779176611243e6d1a50ec512de00985fb0bfe21dc0ed801316122c4414a88a90a16052c1a38013161200f42fd85ff107a0fbc035846d226e1de43b180651e8e205425b8cc71766460461480a923463a7c5ea850d12c6302a3bcc031006600bc3e68b988a172a5412644f38026076c2fd85ff16350a5600981db09e60a5458485fb0bfe0fbc2368bb917662e9c39485d90b2e2dea279c66f0bf6197c2fe8601044608d411b8231045631a461e8c5303fa09ec75942958026076c58484f3052a036401789ab1622142c8cb8c8689e70a5406c802f1356004c0ed85fb0bfe13cc3bc8bf307de43fc2248cc9213a1dcc44c48cb97de062461447798e522dec00985fb0bfe165c1f744f3852a028c4d5801303b62c24588850b09e61ca45248b7a89e713cc66442959356004c0ed8b09162217ec3bc912f052a323c27990ff199113ce11b80d9005e004c023909d0ee600bc3b187830bf618042ff883d07de01fc22480a9110e0034132811303fa27ca14ac01303b62c243bc912f01b200bc37189ab162200f437785fd0bb232243948237052a22a46638047213a1d8c3b98783119614ec279883d17aa01ac03f8963152e14cc57a8b5091971994336908f1816012c4b184a09153142c00942958026076c58480d922b20a542858cc6852b021c01785fb0bfe42743b982948ef3036401789ab0026076c58485fb0bfe0fbc87f84490312456404380a90ee61de484e8cc90bb2331a3bcc779046e455a44cc0a92346021c5eb87db185d1f365cf9135174d1de611b8231191244d4624435380960d4a2f1c1c9236e0b420edc0130ef2076a2d8c0df01b22e8a2b6c14b027a30420edc6650026076c3e6424d808e011462d41db83b644741268b7a88f3178c665424d8dc617bc12685b1165509360ed85fd171617bc2cd80131e42224c44c8f731196012441e807d03b600f44dd866d0dde1bc432f86010bfe1b6c2b6858308f210f4015824d02320cb40c588a9021d0936512824d256a2a6a2c1c5830025226644c80128adb17ec5c241db8ada004c1a3911d0dc617ec2ff83ef0b0217bc2cd8a4f14d216c45958f211122212c904862d03b62d322d8c7450b6129a62fd85fd170218e43a685fd1711293e2c085fb0bfa293c596874d1669293e2fd85fd0c5a1d345968b2e91bf2a5489d458191be2ca22b6c56d0b0126ee33685fb0c0217fc0fe8fdd07dd26ae0a58149191d25ae1118ef9227517c607091548b0317ec33680130cca16022b6c013107a01f42b685f1223a17ec2fe89ab137625ac515cb270c5a2c924ddcb7b0bde06c44d949aba23a237c4b5c5ef115306c42d681348bf32dec55e8a688be30124009803d0cbe160c21e8eef0de21b6c30085fb107a01fc3368fdd03fa0cac4b586ef021e203c0c59235227e1dfc332865f0bf115b60098049107a01fc03c850b007a277488e86650cda17ec32f85ff0fb60fbc23c8fdd087a06444d58a111d9a2a5c2b688a905621b1c2f885ef0fbd17c63ed86650cbe0ac4363866d072a3e4c7ee859b0e8a2cac2b58c5f223a3b34371877f0dde14cc383873f1122223c3f085f1151227dc85f8aa08be31dfc38185f11376135c820456b8bf615aa454c6650cda03342bfc1b3093915b6371865f087a19b488e86650afe033424e92a10b662cac5bd88df0ad915fe88e857f0cca19bc15d911d0bfa22a45158b5b15262e2c5af8af51522493a515c5fb0bfa2b1456082e3188122a637186ef0a6617f44548a6d1512293c5598729145529b62fe810715262b9c39490628aff199433782bb0dc61bbc29985fb0bfa15fc58b8aaf15122a4c171834914d92abe5bd874d171d2a5e2fe860104392a4e6298bff19052a468318b5f0a1a0cdc6574a899152293c3948c870a1a300a527ccd122ce30424ddc77f152e2d3c1a48a2a93571bc42fd86010db60c9c0fe88cb80fe20f2454cc2f0e52307a442d13f0eff17f4544877f11090a5614a83ee913319b47ee8582910b17f45498a8890ef11241f7417187322caa09dc13b02e1203e0b38c8c8f9b19b428584a089e717ec2ff84f307de335c224846d23462eca219c13b08651dee332866d09411de6213883c8bc733842868c128b0717ec2ff83ee8a1717ec87f450599d2332c2888c1289470e6c5954187a222061c283850b1811061e66485111821049602581050d4900763bd80a68027049400e85e3024a00742f68013014319b433284a28027007409280130bc6330a009c187197a03840508c070a0a01240098beb176e309400e85cb1ecd02860c38cbd0092004c5f581250142330400e85cb007203f47778083011e2ebc52780dd01521ddc40a9171197608962128a22830f04942f6801c824b00742e58cbf02961f340928c25030e301c07c822502461e2c5a3418780262fac0c38039009603f4777808f17a2034c0928c25003a172c65f814b0ef1061e092801317d600e45d780d9030e301c07e8ca300262fac09280a10dde2ebc06c8187180e19b432f847b0b06330433782c301fa00e40248f871ddd) (ReplayFast.packedGroup 6 0x20c00a880507ed016e04a80e1002217ec30090570226312430380e10c0202542fd9057022631242f8878918ba012401b808f1dde03cc00883d70502327c02d866f0de20494658836f00ba1eac3d887870252302c1a98e7b17dd04a602d833d215101760e5805d0bf6458c0f3837b15c9049604a83b90226038404a85f10f12317400883d70502327c30085fb20ae312402d805d0de217f436d8c89064e0c2454391630f5a1f641a88229041632c41588a288227034c0898129012a18042fd9057178e00dc332866d094e070c87a80370226180404a85fb20ae034c5e381290386012c5e980110c0e017c06786f10db62f5c09281db179208ec54a8081179a053c0f88bc083b700441e4860707ee1ff43d687f722c60f8418284f51d9a2f02092c0370226180404a85fb20ae034c5e38129038604945e980110c0e19bc37885fd098613140ed8a95077e2f245e7837507ee18643fe8ae70f5a458c1bd91c283b7034c0898bd70022025430085fb20ae2f1c30386f10db62f343ef81f10baa2f040c98bd88387034c5e98011012a181c37186ef0bf617f43008bc3038601ac2158bd70a6614345a48619179226f4156880f0369070e0698bc30022025430385fb0bfa070c5eb911f0a1a2d2430c8be91791070e0698bc30022181c04a805d019e17ec2fe8be917920fdc30c880312b21ee479d8211179904a6008809501a6044c30085fb20ae2f1c30380cf0dc61bbc2f08423090a04a40e185310bce1b1485041c3819e034c04a8113002218042fd9057178e181c2f08423090a04a45ed8a2317ae17445eb8011038613d40c98bc0838717ec2f58b2482532f6c02780110bf62f647438129024a288c5e28bd70ab613c45904129806e1b8c37785fb178614c479d8bcd17d22f2419d89a1036e059c352411389120254089818d0022012488786ef091a049401b808f1dde03cc3c486010bf6415c37185fd0a6e070c0948bdd17ee2f7c5f08bed0c0e18642888b488387076c609412980b600442fd84f7022a1e043fd8b3300220f5c4b283f71441044e30080950bf6415c04781c3091a122406781130f12004437186650cde1bc42fe8c1b18322fec61383f703960fbc30c88030e8e0ddc6118ae70f722cac1cd90ac8227180404a85fb20ae023c02480371dde03cc0e1848d0912090c37886db0dc61bbc2c2878900ba033c00883d70cca19bc2fe831f07de1d1c1bb81131656033414b81291442181c4b283f7188618644018ae70f720e641094129891212340248037011e3bbc37186ef0bf6271c2d1859f137a27442968129097e246c16c909087df06bc15880cc863f004437786f10bf617f40878bfd16be064c3038b3716c5044e0658601012a17ec82b808f009200dc77780f30386123424482430de21b6c37186ef0b0a1e2402d801107ae1994337874703720ddc5958353063e2fb462d8c4712ca0fd43d887870226452c18983ee87eb458c189830f07df32741df8c86863f012401b808f1dde03cc04a87890c0217ec82b805300b6017c00883d707920c7c5f08a2107de1e043fd83f50a0e419c2f68c6087df1e2430085fb20ae30dc0248037011e3bbc079811322960c4c62983bf18ad0c7e00883c90bfa18641fb8ae70ffa0c7c621839b073228c218fc011006a17ec2fe81cb0c0e1d4c0b08b6284871bc436d86e30dde161404a878900a6004401a866f0bf617f46328c4f1866305466681cb0792181c30c83f713ae2d8c3fe81af0ea60ddc0b08ae2838702540478049006e3bbc37786f1023e043c079819303b61e2402d805f0022123424481c318ca316c1e48511231a048a0e1c6ef0de2047c08780f3012a016c06781c3224604840c3833b233e090c64a8511190d070e3c8878b10021e7418f8ccd0b9a070a18fc3f700210836106812083b7047c02d805f0022123424485051996048c1e4918c812b037c07086ef0de22f2c2d88c750092023c01b8eef012a047c0ed8c7b031a0a560c9810e83b7037c2d88bcb01c231d404a8049006e023c77780f303b6123463e41db8b9a070c3ce878b2246140c28885e118e502560248037011e3bbc6168c01024a30740ed8295012a1e0c76d42959802049437886db0dc61bbc2468585009200dc0478eef185a044400883d709ee27b463d84690bce16620edcc01091a31f409286f10db61b8c37785850b96173463d806188d21662009c223046a08dc118831f18d1004600991d5052a0044030822b152a3182030c01303b617ec2ff8b1b00c102ae2fd86012262415c89d4061802208ac05582950026076c58483ef18ba176403043ef952a0a5218fc66f0bf6197c3008c3b063e2dc2030c06100ba088c2fd860117c22e8489d8b7103fa0c14132908922e902ae0088295226a237a008c2950026076c5848b110bf617fc0088cd101c202ac25b8b1b07de2ee40c48449185e46043bb8815097a1adc1e28c78896f00444548cc90156004c0ed8b0919a203848a48bf3006242747b040ab802617ec87f8295068e13cc3bc80111772004c0ed8b0919b633440708b110a16160c224883d015630bc8cd918118221dcc3b787671e9a45248ec8bd70362210a055c01303b62c24588801109e62ee414a83470ef2142c2c1844919a203842fd860100fe06248a487631e8e02ac13281fd189609b40c7913c80230a5400981db1612))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b14360844d08ee2462122c2290486091c34d80c711e63afc4824243848600dc01d88711185090e4618977006e00ec11f886b120908fe3838379045241dc17a839311c108a600b88d684270e4491b4211807200dc0b5819883e300dc01d8255070638220f2c71103c9079e383872a83cb168439d41cb8d06072a0edc039006e164c0d041cb807600f430840c783de213202ec0430865005e4bb8017123200dc01e831512da18e402b8960802f24a44bb86fb002e1c1c224872d00de00e401b803d00e223cc063901111c20d6402f81cb00ba344c67a8ba509de13d44a741cb80de01cc2ab92d71e4a166202ec92912ee031c808805f00e201bc1ac8039007a01cc02e8e270aa6072c714858d0b4e24fa0e5c039007a389c22a84510bda38ba02ec92912ee031c808805f00e201bc1ac88e1039617a40ed84510072079427a805c83cb17ac6b741db807200f46b68313070a38620e5c977125201bc01c803b007a01c403980c720220d6402f81cb1aca372c27a84f708a2373c6e891911b99072e0378037007601c41ac805f19fd070e482808d11e505c64b0863912d904a60218f80824b1b3c78a41138be63d4207dc26b1b8d034606591bb1da9005e4bb80171252031e47981071209005e00b806f00e201cc80883591e460e140b5874b0aae228c4bb805f0d2e00e401d8e1d1b9e35c4189889e80bf23cc470834912ed005e4be892d00de00e401d807100e623e4808835911ce0d2400b893b0aa614f46e78d7100bb0c4c1c28e1c802f00e401b8385034224b47918177128a05744be86fb202223e44738349002e0bcc386858700ba189c43d85df112d005e0378017105e04ba02ec06f00e60e147ef86e70de614c42f48556803b0214068801d20f901662f987610f7a09ba02bc03b007a1fd2028c3db1d01002e02280411b1234cc005805100b233ec02f80570d0a1a2475a8d83012a362c13488bd117201743038da508ca367a04ac0e725bd015e00588db00ae1a0c06380951b4a01146c4805f0016015c3418eb51b06016467d84510c0e243204ac0451b12017c00580570d063ad46c1805919f6236c21186c301f6362c6cf82690c0e22e202bc0411a66236c04a805919f6236c02e891300ae016467d88db1226114483f8d9e80bf016467d800b11b61a34343805f0846015c6d2805d1225017e005868b0d1a010469988db01f6367c04a800b0d0e1a3402c8cfb00ba114448940598016010469988db0912369402c868d05121a1c3458d8300ba044c4ad405991b6010469984891b4a002c331865d182e3054848844908e236ac02a80590f4d015e21184211b4a11446cf4051808234cc0228d89056e36741578d8b052e0144003800500a6015402c805700be3a8c6c1812504ca04a46cb828b05a2196c3e283130f2e35840c28d8106ba058a094c391024b01146c4805f1d46360c0208d33055e362c005800700a60494134826719f6365c848846f08d6065c0c88d9f1b4a36ac6b085d71d850496092805f117622f431788be824b01146c4805f1d46360c0208d33055e362c14b800b0cc200140298057182e305435891470d0a424467d826905a5017e0228d89008234cc1578d8b0016198446d8c17182a017c8a386850d063ad48488d8319f609a445c81138c0e031e6cf80c5884203ea02fc8db008a36240208d33056e23346ce82af1b16017c35b80958912369202fc8ef12e60e644808ee31155002e0208d33001603140208d33001603a46d280e519f6039c6c58077008a362446d8219043e422c0ea861d1b060a3c363826900ba22f2005c0411a6601146c488db182e305402f849303aa025410c400980a2002c0048007000a014c18987692105017602e86b71b15025646d80451b12025460b80411a66017c204861f182a124c1228499013612246d2823b1b161b1c35b88d3126623bc38c80c709b625ca063c041008a0e7434d82a91d9e1d0a04ac8db008a362402f8c17008234cc60a83190925017e0208d33008a362446d8c17182a0acc249405d808a36240208d33182a305c46d805d0556124a02ec6b1008a36240208d33055e08ec07382ef00ba0f146c9405d850a33ec0208d3304ca00140298057210a236c0048c17182a099402f849304ea09cc02e405f84ca0a0c13f805d9b2e360c18481e480b7416c904401580be004406c80d3012a016c89b8b970f122e842448bb10792186400a8b9b00ba2e7407c80c707f21e5489140c789122ec4288848d17790176008848917620f243ed848d17322ef4288918f10e5005606c805b012a44dc0698b970f122e842448bb10c32017402489630029017600885fb0bfa00ec0638956802b016c06c809501a62e5c3c48ba1226e12245d886190092004437186ef0cde1bc42fd85fd173a005401c814f00ba2ea41ba8ae706ba2eb40d79173091a14b448d823f13ae031e3038b9e80bb005401c835300b6036404a80d3172e1e245d0913709122ec430c801104f62e7c30383b50dc6199433786f10bf617f45d6837715ce275c0d880c70e8e128c528401581b2016c5ce809501a62e5c3c48ba1226e12245d88619019e004437186650cde1bc42fd85fd033209ec5cf8607002a0fbc5d6837715ce275c0d8874702e22afa00ac05b01b202540698b970f122e845cf81cb002244dc5cc80f709122ec41e48053006a) (ReplayFast.packedGroup 6 0x1b0e36186d48f2b1e542cf85a114191e5650b859d14251b5636a8a008ef31d4c3bc89d48f2710dc35384a08edf0e6c3b741ad835a17221b4c24906d11e1e3c3859f0b4229d23c3ca7d0b4629da3c0ca851502167453d477d8dfe1c0c5474779a5c6271207dcd1b01f6099c1368d0e81f703ec681402d805a1f4c740477784da0bbe3038a1a80f301e403f82ee8edf0e645164769819644223a9c753139e16744e147538b42167c4dc474193260e744c746d593d60e744fa46c38d861b5219fc713067d1c96303841920c11bde15a84830ced1b564fc839713dd1b0e1cd839913d11a9635090fc83fb0bf40fe4699886215ba26dc5bd09b505e6181817906e119fe1d18f188ce71a6495f46698df6225a32dc3490e1a1caa2e7c4d908620f6c1d485150c9a213c2e7880d08ad16ae2d580b48c9b0f6c79a83a88a37146c2a64645a43a224a31ec70305ea1b5231dc391033101f603e8ffe8c4f16842cf8b448c3f29bc54587031661187606c8ad68c270a0417e821883ff07fc8b745f181ba46022f3c6510c9a4bfa098d17f254204c2259c17709c90c7e2d3859f1fa108362d3859f258102ee1c0831e801f167c2d3873f0e8220e4822400d844e12cc3be80bb001a003c10645b18736414226fc7130b4e20e42cf872d0b1213642b386510caa1d0c26f888e8b4f167c44a9049159e167c44a88448b0704441a3827c870f024c05a4057870e015a2bcc0b324763f722b8c43907a9158619d8ad68ab700bc01a8d130e52347a20ac6890e6e19dc1308415005514de2188fc08a6b0c0c1df45318c8a20fc3e7405785f6015c7d1452581be2b5a00bc017101d0d4e00b83528a23005c48d4507802e2842282c01713b913ce00b87e689df005c41d44e7802e20d2272c01723f50d9600b836489b7005c87444cb802e439a261c0170a69101e00b8406897b005c74444b7802e4832251c017099511c600b892288df005c875446b802e1fca232c0171ec9117e00b8f3a88ab005c7e5444d802e4432225c0171de910ce00b8570885f005c82e440b802e139a170c01705c10db600b836c87ef005c7ca43f5802e3e6a1f7c0171f2d0b9e00b82e687c7005c79c43bf802e3c021dcc0171de50ec600b8eee875b005c43e439f802e3aa2015c0170055020600b8080859f0b3c1ce839b154d09be137887886ef005c3768303060209541b2436182d60ec429243518dde1b9437586dd12a10cb600b842b1e5d0cae2e588c08653039c2d5432788361e4a191c72f101107fe19e81fe863f0bec4a042738de61c92109c67304e5027604e821280e3162c038425b8e6e096a18cc6ff06c10c1e33e866885b319f490a42d381ee4532168c40f231100ee212803a812b0abc04a400984da0022158c4e51fdd0ab634283e2855707bc7fe428f83de3fa2141c1ef21710a060f7832684ff07bc196427d83de0ca2005c043001509ee37f845e84eb1c3c97d42738cc63ef2137c6fd2185091601a83228487005c13e9057012248bc0c68ee0847f11440b84229829605243954213802e097c8d84211820a43647da41ff8532089c25941f183de0caa001c1490116034c2bc835d0f3a402c3cb800302c5076e0ed869716f614ec4df41db936226bc29f89b2839709ac31d41c3805e1f32090c1210fde0e7a0d2c0cb0d5e0eb47dc417181b24602063c29d053637ca039cd431a7e0a646a74071895e3ddc2ce8f09108224f2037c1a51f6501b6019904e80bf051c07090fa80b30a2c14881d103fd015e1dd903e807b005c0258f6a807714848818027081500de01780d907b9005e00b8037130100e6373831a806f22cc01b896d0756171c46689770c5e259a01bc749002e2602016c701206d005e00b80c704dd005e470806f00b200b44b682290d361ce4396801700da00e401b803b00e225dc38386fd007a230c17782470cf630e46b18cfd00be1d3c6e18057060e2194431886103b621bc42c888b127e1584984403d92ee00b44b6803b007a01ca02fc03b076e37141cd805e80df00b44b68229058a01ba02cc02d12da005c036803b007a01c402c82ef12ee01ce31c89610d16184202cc02d12da08a402c806f858e084c461405980b208a44bb805700de218202bc1c3005a25b4114869b0e5a00ec01e86b902e2015c308807312321a2c228844b118631bc80941c3805a25b433c867b1232230c91b81f1047e2412039c07312521bdc40b86b90c5e015c4b3891908a2114c80f9043126d01ce01d803d0c2501be445873d11e50166016896d045201bc039839100b20b1c4614073807200dc01d828b11860b1c6798d09062609ca037c039006e00ec1e183c5064a23840378cf7061233d2037c313061e344202cc037076e342c1ce88f2805b08a40e1824511c200b44bb870700b2017e1c28904805b070c016824300de00dc039897700be09a43a689290aae1a5c68c405f83860914037803b00e20d6402f8dc88387090c01c803b06f225dc0e588e103de3a3c0e141cb86f2072a016c02d06f200e401d821104e723840f78e8f04df23cc482808d12ed084601683790486072e1bd8905042222ca016c02d0396258202cc2f520ed00b612288e10452090c123869b0e5a19fc0f1826f00b21efc3fc8e81083209cc44d8037005a00ec1e083c312ee370467e863d069e1592139c42f006e00ec01e8dc31a02)) (q (ReplayFast.packedGroup 6 0x424434383771f5922fe4b18db71ab622fc6d34963829617646da87f91ab125867bb88390b4d235e31388d716b9256e2ea8e4891af167446b49579af238941878dd890071aec40149558d0e3c124a8c5d30bae39622a2c5451351253e52e8f4915dd25166bf8e171c6e24d48db8a3292830c3c13489f0927f0e8c0dc493d80220f5c059887c8f8b167c2c484d90f89200e35f8676813f200c41a8105013d13862708a32927710ac363493782ca4244253c6a1094d24ce06f80d91a1d24b606f80d91a191ece5b587b316d924a60ab92b092471064008491b8092013c24f46158d42185248cc72d0e1e3eec790491389920202482c685257521063da88409203100c01548f989c64b52479c337214523be324859891cf3a142cc48e18ff60fe215ec2bd13c5232e2828f5c86ef1bc41bb43278bb20c9a17ecf2705f90c7e2c4831e8a03068c28040998132232a3bdc77b014112460a18490821b109c086443f88724bb20b2c6a102c908460d18210856310fc15846b58cfa1ad20e1c0d9038511ae33a846a9137274c44d89b48383070449a48df876e1d1a400c5f11a1a20046a14873866e049a3cdc79b10e5236e7b485c3093d0cd619b83351b0d235e3138b6c909b1abc42648d381a6037c6a148cb85663ac2167c2cf11962bb41cb8ad091970b3c52d48b39f9a472c75a90bc90b3216445946b79ca61adc70648c781be034c6a248c3829204f46c847d38be2357470b8d2b1c6e05243e948c182d605dc2e445178e221cec7818516917f04f43fc42fda116088417e8280917b35dc6b983091ad122ee77586b8917303a47da48b3961a2c1a1f6c02707d91bde37b809a8be3037c2f848ab8b2e1532454c391034107560ea821891471a34148489f8b16285243dc06b00ce1552400c0850171031e4e98801135901ce063807310f6382a44dc5891399226622084370b31003609f800c8123024405a45758aea166244bc47303261f7a239c65f0cda11ca43ec65f0cda11ea0fec1fd04f91cae87981790e5507f60fe832490f70a7c6f047f78de21bbc3fb43ad84a60eb2292c74b0a99003619d800c8087010c292487785fa07c2439c237046a08c46e0486b80fe429a063c0c700e51dee88d877a8527052476542858cbe19bc149427784ee0a1433b48658cbe19bc14846618cc24012431c65d25e1216631c862f160507460e8820085130efc2504279851209e2426c2bf0cea128241fc84d107e35d41878dd2909b20fc18583091acd07e633d81f88abb15749108b80907f37346b783131c35200e0108802907b0e441e347d1a20a42343e844b1885612c2292c0470a4920ee31c8a1e906b008c918482d80220a2c5d18c6b0eee30ea38ec71d13b218bc4eb4815902a38846cc833b1bdd205640a8d8d066a361240ac337067a3792407c337067a379a404c5c722891c7631c871c900700940c148018b1627323fec13d029236323fcc08b01711fde08783b08f1f010c3c747f381c249d2376c0df0dd9178e06f85e2824f04f409381be8fbb040c7a7917a8fa702140818b7d0f3e0b1c88c409f813e00aa3e8c6010de91e6e11191070fb51e3e02280411a591e36118822b1b7906a604b81a903051e1e1df8e988f07036407080d319dd1bb606980e11a81199e3338e0f1c25199e2ec85d51c2117c606c80d319d9153e33d88c68843013c210808083ff04f40ff4525808234ba177c26905dd02f605e879c85930b2480544b18b82155202ec41f00b902e65b980b8892304f40a58d5e884b180432f86f1238a07c2188c105026508fe20f87dc82e33d1c00280a682770cec29241238d0a1242018c7350b96199c01881230ba2174c3f98cd317e2064c0c4842502ae16642a78bb518561124281852102e230343b980f90f1e448a091c0310cce172c66e8bf90bb2339c2128b4a8063199c2e58031027633742ec812319cd04ee2e585d10ba6334c091c4251f5d00c60188c970ba6322a018c5cb024600c42e987f3047e065c0c7813a847f044439a87330dda328413e830b0f0104ee2e98bb501b21cd42e587f3185604ec3e891808277050c76040318246050c01886670b96337407085d90bae339c67584250276065c0c78bbf186a08fc3b9854f02a6002c3e9423f847e17c42588cc4827703840a1803119560c2c0df91790f42001c3e941238286199c281878719ba03842ec85d719ce33ac2908c1701ea048c655830b22f1048e07a8143032e063c5df8c35010e048c3cd813b0f1a0c447a38783047e17c476981148f0f140c39a85cb0ba2174c3f98cd30a423034439813b0f1a0c2c7a38ca1032e063c5da8c2b0b3203648cc47818f0e1e023fac1530aa91fce2e985cd19b11fbe1cc839b145d1f9e7ae8cd88fbf197c336847685370a6c135801c8ccf199c338849c8fb708d411b822b1bbd1f660a984ee8fa708dc93947cf8f1645aa3e6c2af0f6f08ec10c472ba02a00aa195c4d9065509ce1818272863f136418f44f38692082c19f434186e20dcc27986e70cd61eda0a0c34d06820504395453587423f7c12d90f30a69003614d800c8f8b179c95e47bf87723ba2345c2510bf61a2c33b42098e5e12bc21886b910c620cc10488588f7b1c442d0873e8a23012428847b9883e08dc394882c8f6307440fd47ad8cce19c425047ab93460d245c747a780f6255236ac5a3108d) (ReplayFast.packedGroup 6 0x6000801d21ee0672039c1271ab5017605a8cd8800300744d7819f0002134402e83bd078a26840dc87531136230c6dd8dab1c6e0d7407c833702422b5c14b80d3228a357202ec01d033e00044ad80ed033a0214047848f00e606e41e3805d019a0554848825105760e7c262874e80e700041dd801d033e02144ad89af0912022c49f807302d200041dd88c3003a26bc06f81bf0f3a1e2c46b8dbb1cd636ac0c18e6280e70214000895b091e00740cf89af00e602cc46b80b101a2425c04c85d501be38d46dc8da90ac23802045c95b091e023c0768753019a0adc15a808b1b7605a46d58e370276380a045c95b0162425c7ae4085803a00044ad89af036e1d4c02e80c71b7639ac6ae808b118e02f2021c0352015000600e819f135e172400081b5049e12340648497093612544d18085017248bc04a874f078a0674091868505d6053402185c5138a0e744e840439cca369c6db804301cb038456b4095833e48bc0d3809501c9069e1e2819d02461a1417580e5029b1f348458ea10c2600a48b484b507ce4682072c6250baa175c7308dfb0c32204205cc0b304ee3d743f380b58bb2338a042c001135e00742e481b50192067c07280b9010a02d205cc9af003a00042e481b5091a126c8df874e8087369c19e8dfe800326bc2e4801d036600041dd83bd0dda22fc2eb87fd0baa36cc3fc8d568003017400e89af090a17240d983bb077a3d74461804311a606fc3ce87a11e9a1e2c0d380b920ca00046d7814d1b6d069e69a8d5b1a6235540c1c0f922d5049e2ec8d58822b054418840b18baa339a00ec0b1003a01744ad40d18baa3852058c01d135e02c4849874e816317240d581a7030a02c402e874f120a0f140ad84370d42048c175842109410216482874e80bb13043a7401d80ba26bc00e84d112b6273c0d080ff00e6060c068816b02e61d4c04280e9090603341d08fa70a6a43cc37986bf0056108c26940859cd6052c06c895b1aba06b4042826b16fa05a414b86c51385034600e805d12b6273c0398183034203fc26889af022a13b40d4850109122684093826b02d21b1404a80d1138505a670b85d11c25049e3ca8e6b1b56398c06c850d142627f41cc8126822b007402e895b139e01cc0d080ff09a226bc08a90f702d106b63ca8e6b1aba03640a58085225a06fa0b4c183037a0eec1de88c302d209ac40041839a5617446944169925a1e5471b8e170fa6138208ac753030639ac6958d5d0106036405ec14b017101ce4d78f5c803b01744d785c9118206b40d381ab03fe268c039801d078a3d7408a401d934625b405e8977140a1b0c4ee8d5b052e00720b3c13d037d02f60ea85d513d101ce4d781ad00ba07fc4d1896d0b9206ac0d3816702d2061491780910cce1bb403b8f5d017a1d3c376866713461a84502826704b201cc3b486c680e701cc4e2821b053a00ac0e78d3884b31bb433389a3109a128403989c5077e073c14e8d38817b356c24881bf053a02f2119c2590d5e0afa0ffc5c902ce06b40ff83c5035a43b43a741ff878e26cc3a741d5913e280a08ac8c30f0606fc3ce8f4d022a17646d18d5911e638ba08ac9dd22f6356a086d1b9207101763a782e900ba1a848df407380e627146d381ff1bfd017626082e90d0e26bc7ae823303aa0eec153805d0e6e05bc12a90f306c901760c283bb13423d741748115084e04348c383cf106a0dfc25388d7059e140470b8e6b1afe15046d5823501be0172153c1a101fe275208ac2e90d6209940c288d71c2e39ac72f8d7f046a052c06f841f006a13d416b8e970f92001c3c2811483ab0ba43438265135e172424681ad0902122c1538167062e27541bb828d03aa01cc4e28e131b4e04f43c68c7686ef422c13c8073138a338a119c9af1eba43b40d6823302d60ddc4d84233935e43b40d68f5d05d21ac413287710c06235c3948e371c2e39ac5198233083e14c23b8c9af21da06b435d8f5d05d21a1c358826507e21dc40b3894505d21a1c0d088710522094c783811b03e61314489494585d21ac4132818511ae385c06f89448ee31d4c71b8ceb1c2e39ac72f81490466263c06f841f006a002c74b47299c6e1ca4735410382061dc48a049a193ae2682222c445129d268e4dd85d5134525de82f89e904d625da4f4c9dd04d6199a4eecd230bae34a24eccd1519f20cec68249d78ba2173472a49d583423684145435f86be2d024e8cab70a762ac24e7c0ed012127164e285410a76291a4e2ca410a7e28fa4e1c079214926be22a89ae83b3195c13181d9050126c60ed8e6a8847109c21183d4935f26c44d740938cee024c32b49afa5b226ba4ddc9a30bae393a4dcc107158d26ce26284c907ee055475b8355023926c60b689af8a8a16da0eac23d03a916de2db8b928f4b2b543d28b12934739542ec8e508a8b15144f14981927a3d724bec693260e15ba4b1c5f30e620bd490b8e8083af18840eb495b92b6258a434c69310d125b64be896c89a313444c049a19cae175472c498fa3ea027c0ce45c58b8a2c7c29f853b167d260672385d11c9525b672385d91c89258e4b685d10ba639924adc5cd12c513462e6895a899b1344266808092fb17542eb8e428e4b08c439249778bb234924b9c253005525b673485d91cd5259e4d6858f1369258e2ea85d71ccd0dde2cd875302d6067c0ce90f7036e))) (q (q (ReplayFast.packedGroup 6 0x189600883d707821b6c3cd91490b3215642f181bf008e0014003879d230a309a27bc4f70e9d178e20786cc8bc31b8c332865f0d8e1a643a78745259502862f585e90142178c0ca81890a0e1e441e289ab1622172c378801503921e7c1de8f470fd218942f0897f05023b3432b87890ee21b2413c45e184ca454c3458305173a2eb41ae837c838700441eb85fb149617843bd890d03851e4632f86650d8e1e062fd85fd04a1178e05086f10bc6141c0cc80170f020f1413e8cb722a61d34058865a8f0319bc37885fb0cbe1804148879104fa080405887808f23197c33286c70cde0a4437886670cb609fc05845e38786178a364c0110bf601146298c3712ba31822f1d14901422c442e5801107ae17ec3008015071e0e4410083c10e9a08b43c5856b039200144f68a790f3e3d1c05480a704d2294a050c6f10bf618040cb81930142415c13f874d01570f1444240a18b2e177c2e580ab21220282055c015032645240c681971622004401a866f0cbe0994056828d07621fdc85980f301561e4436483c7035e451414b90d50bc6011462846c983262dc41828011006a4354364804517c11e4600a91491622004401a913321a91e36333827c8f17004401a801521a91e1600883d7193e2ea45258bcf1cfa32a232dc14d00220f5c2fd85fd14961dec42c8b04830f061c32d47838eee32a23c0c6f104fa454c0a6801107ae31ac5f38c3f1752292c4a08c7e8eef00442fd8bbd0eee313a278c4f100211dee0088607187d1dd68058771846e08ac62941c380222ea4610841903851da60578757831a1fda3a9cb2b0dc61bbc2cd87810b3e216c00b89988527004401a8293192107160088035002a08bc0e28e9717c51b3600880350d99099e133826b173d1ca6848877a8e2b050c09e8bdc8a6300542988042871b00441eb86e30dde1ba42fd86010db60e343e846cda01608be0a1814917c9010e0218010806f00441eb866d0cbe11dc8ac86cd006e0d74136822f224a27ea384c57b0f12093201bcb11006e3b3460585d918211bb600a912f0d964562036c40f0ada00546708c4d1826332c036879122d5051607e86e30dde012c87b884307de12240a246cd9896176462442ef802217ec5d482ef187d0b7e33686010bfe16642ba82df08991b0e00a900a89ef1b8c37786f10db616642dd858489e313c427b8bf28d5315d40c6814c8d3300441eb866d0cbe23ba345c011213e453c614466780220f5c32f8601048247122dfc5bf21b5196e00885fb1216247c1ed892e881f103c0084657836a02c2312c01107ae292c5d49113184117860a58ca484f3004401a90d4845b09e451c822d187915ee023804117a515be67485d319ad0c467a1824f1eb103c6332865f01e109e651c8c68812709e404940d781ae0c422b0cb7b157a28aa2adc54d0001152e30c8930835706ac076453596f62524316894a89db199432f84ec8a6304f40a48c0283e343dc0f8452d808a010469d85d91a79072e0e58ad88a3f195c43b826289db147c276450d8e6a15ea282c4970a6513b649d87f489c3008400c801f04ae0d92269c7ab133513463a283c6881f103c20b8cc8896b1e9458a441ba422106a00ec14b0039111e24284468937156c4574127824e08e20bdc72b02f600aa16ad1b705a9122e386848a854b1a6c15244958ede28da248c2370462372219ac80f066a36420d6ca5d035a28ea237c7070e2611ba245c7091591043e181810e88df1c3c5624145828a14b222cc41d083e106472d439f808e01041cf8d531a6e25746a8444b84c6124a20dd0ff0a6500366a6800d1b290f763178ae6879f290c51a810714750eb63ab8b3a873f011c0208d4686ff106c2a540598d1a01621bbc53f0cb50cf637e865a86471cb434d824710ad0c462088f3e801b381c0068dea85bf012402784a682fb16f40be42d389ba25f215ac7150e322b220fdc71103f506961d18ee3034a0f0c16f8e751f4d05f60be844b08dd07ee38981fa854f1a4c13b429d8bea246213bc7110b463e0a12ccb590e0a2c72128c55d2449093e7a2894e84373d5c7c58b8c83ff06f418881ba82a3054408441fb8e0e2ad20eaca5f011a2a6a0e5c6a9167906b651a808d14b106a604689f68337066c2b741a79122223c810832283371cc40cd418381ae464a0b4c3a32061035671280d51b3904560dd81150379035619d8df4801b0354006414d80220f5c3ef40bf817e150436640bf817e2cf209dc24103f502f605e8af10a822bea093c68b04a24452090c2d30eea072a058c0b1133903b617191bc81d7198c33586c681a703dc8d39266817b14fc29d8af681731cd422083ad12a902d60758277070d02c64c5837b13510006058800100220f5c28380b50172005c0ce819f01a602f423987ed0bc20ec41a98119002a022c6528c9d180a116461040d3802200d42fe8601130202b46708353002a105c60983dd0446034610e80aa817300443bc85c919d233942788b28816b000405880b5002e06740cf80b9017a00441eb81230e9d02f67ae909119c230c45ec801502961fe205cc981015a33841d88353002a44740a581bf01e6304c2f0879d0f9e332a05ac7790b9233a42ea8ce481631414000409989ba1a6204ac6c1078d023e71d83271c710006000858081172a0c50c837b15c1021672e86071bb900760a4813d1b1d) (ReplayFast.packedGroup 6 0x180467080150296174467484851996011c00d84f517ea24f43f683b106a603cc08c820100d9006e00980110ad60914362823518f5005e01b80170026232a00bc017002600dc2fd8ce10022006c34b83db1709006e0088013006e17f42fd8561223a33842e88ce9090a332c1e480470296005420c80350ad61b1463d823500ca20143f883e10036140c2a4862d07f1006e00980370bfa17ec2b080bf19c1005e00980370bfa17ec2b0911d19c2174467484851996011c0a580150022106401a86e30dde010c00b8859017a1b1427a86970a6631ec5fa8725046a3b346268305226a0a4a00cc01b003217ec23889250c5a2482041c413009e013402580130bfa318c66584790a9501862fd85fd122a2444316890e808717f42fd8859160a310458540378e9a1e0200bc5fb0bfa2bca009c013002e019c03585570026248c026803f009600dc1e287710a6100de025856d12460054026803f002200d4898900a802f004c027804b0dc61bbc2cb85df10b622040c34013806e1b8c00b80a10cca010c00981930155010e3628042802f005c00980370142004401a83d70dc61bbc33786f10bf6197c30085ff0db600540ca81890522161405581e900c244d48e282011d6a26ac11183050232166401583ef0892020c2448923049a1d8c04587671e8e1e8405481c90ba22ee2030c66f0cbe0a442fd882d0f060bbc1338a1b00c22dec55e8a0681571bc436d86ef006e1b8c00981890b0a02840a685988117004401a8c95047e3392030c0110ba229c200bc1930027018404580a1006e004c37186650de218042ff8199089a005c0558cb704fa44fc1178ff9050a00441eb874f01da0b8c3628a4512d644e4899878b0f0a1d4c3bb408b8786004a030c013032e022c36280a1006e004c2fd860120ae065c0c68061011602ac89f86f10db61bbc371858504fe19b42cc85f90ed2336c112893681570f14009408b8bf6180482b86f104fe02aa030c0a10de21b6c37780370dc606342c281970cde004c2fd860120ae21742cc40439ff21d3a009c011006a19bc2fd865f00860184148801507ea20b417782671436106400980ad0c0e1ac45cf8bdf05ae050c3e3817116310186021803701421b8c377866f0de21b6c03083f5031a3c2c2c2859880c31b6c04586f1008600dc05086e30cca1bbc32f818d0b0a018489f86f104fa1dfa045c6f10db61bbc01b86e3031a161405086650cbe022c030c0610d8d022e01b86e3014219941dd87470e9d010e33680370dde4b540508043120a1662021c6e30cca237c3a740378086028401b8155011600540f489ab090a248c3848011006a2fa43ba408b82aa010c01b8a0b196e0f0c3628884806f051402180a100220f5c0aa81c50326062444b803716aa25fc08d828305ce16641f7801107ae16d424b854d085900de00883d70142010c0a2850702aa071444b818903260ef401b88e70a9900de14286f1050200dc24881c2806f022c8ae80371969071616f8cb7141644fc00883d7227206340e2911b0e121dfc171896b09ed071665b913f0dda1bc465b827d227e17e20aac3c5008505161e1804281df03bc215845e8263056428840ad8bf617f450d8c4110762872021c0ad014200441eb86650cda197c0c4804303d215345a5889712761664969874e808702b40c98015038a19bc32f8291031202842fd86010262121420780431356134435881450402046424683ee828b19bc32f8291002200d41eb85fb105a08b4177826714363a5c02389648087028405681c50326062409880150bf644d44168235090a142c20781890326010c0a2856c8263199432f86c709a2197c33286c70cde0a4437185fb226a0554416865b046a099c3a78745118a09e42b680fd026109e65888015002200d43b182791e8e44f48ae8a8d0d1507160ca80ad838a028415d828d09da0e7c1fa8865015a1d5a1fac6f10bf618043c68200873f0714050828d09da446c890801512460e7c11686cc873f446c890801512462a54898871500850a360e282bb014213441cf80a1038a1d3c15d84d102b212c414682df8d520662146c1c501420b7c337865f05760a340e280a10bee1da4394439f8cce2194056818d0bee1fda16fc42b21410aee05081c5032e063c37186650dde1bc4374865f0db60aec36384ed091a0fd215dc3b70e9e0aec8bf88aa857719942a690dd0b3107162bd80a100220f5c15d84d1038a063418a82de838b197c33280a10af60aec26886c7090a103c00883d70db61bc413e879b0bf618040cc8469038a4244100839f09ef005436641c5814215ec15d84d10332197c33286c7090a103c358801107ae1b6c378827d0f3645242fd8265149a02b419783b1049a03cc008803507ae2c644f681c489a313443a742bb814200441eb85fb0bfa0aec0c68575062a094215dc57b014206641dd82bb090a11a4207850b09ee178433390b3226216fa2f0c66f0cbe0a348488f3712d616fe8a48011006a1b0a15dc0a10af606641dd86650cde1bc432f86c70e9e0aec13f86671e1602b42cc87f721ba16fa15dc0a10cbe1994363874f002a2c442bd81990776452400880350cde17843b490ab22620aec40491332015178637192cb0b3115ee050818f002a1784242838f07821894472801107ae1b6c3cd85e30cae44840d8857a8caf17ec2fe871d13c1)) (q (ReplayFast.packedGroup 6 0x261401a88b6854f19f4153426f873609bc48342e18092012c1d188d485bf23fc47691a911a10ad615a82dd92f60b7c16e826f84de0e8c45b426f84de22da16fc9710e9e4794317896885bb241c3a48985011a23da168c5c3116d0ad615a874d12e10ad64bd862f0e9a25a48f28985123625ec4b8804f00921e4c2cd85a9123a250c984888f1066211c495426f82d62d0a133c6350c622e3a0c0c1b7114905d6024804b02e905fe38b8672813b3a140c0817f088216d439a86a10d0603d40c3809d04be100c12688b9094d08560cf844f034107fe4e489cb0c72271a079c53f0b3a137419e8c9304dd022e155851e80fb07bc23280f2806b1d2c2c08749006a2e3c13383ac806b171c10a83ab252e0ad418b80cb05ba0b445c58b59144a1a44124807d0116208497e8b6b16260b142ce803480fb171c3a4821507564a5c95086d701961d2c16f807d03fd0b7e3558889216e0942168c62f05a22b1a16ec3ab252e099c16e42b587564a5c13382b505bb2b9c15dc62f15d50ad610a82b516b20b7c55b42b58b8e0eac94b92a1042a149415d82dd056a1b9422d82df1f8a2aea16fc3ab252e18bc168c10716710ad6163859d05a20e5c72b8e0d0a7e3a845c5820b05690b7613382d3879e296215dc3ab252e0aec52a862f14b10aee1d5929705760b46563862f159d0aee1d5929704ce0aec1ee82bb042a14942e383ab25421b9494b83970c5e3f145a98b670a7e167472b42bb842a14942e383ab252e099c5758a2517160e5c10582b51e4e3a8441e42b59bea17446f842458bd20912104c703249102e63438735041202e2153c4d908623f1a092c59f106e224c0928566814302842f7406b886201aa149c79922ed052e0a58f32852338d41858d7c851f176471a428d8ba6174471641c38716070c78683bd21e5070e1c580b30d1a0a3412a907308d6070c147817300560f9423b82930dba0a42149c3e50d1a1832148c487087d0a3e78683bd1d250a36181816f1f590a162ee824484b7114c889423b8476096a13cc42b210d09ce12285ee84cf00e486f40e58a76162441c875f104e15a42ed80e51e2d096e845861284af095c4b9424f95762dac0838ade849b0efc3b2802a84571c4c34d822a848b1d3405040f1a5c206e2050c74b048a02842c987b28143028412280d08143093412280f10142093c2d783a701964acc09585eb25fa0b741fe82e0849f1a4c2cb8587096a14dc12c40a1848a165c25a82450b0e165c1268311014219e40d68431049e2aa412592c520862b1a127c5870b2e091412680a10622072c33c81ad0862093c1258107258a410c5c5424f95d618bc82180aa814312d412781ad04b20284153424f95f22ac45218b1d15b21c4c26e85a31dbe1d742d8424d8b6e0916078823f8b2e177c1184235837206ec87b9286846305ac49f838507463a740b4928881e31d2c078422f820e264a078c59301e22732116c38507423c8c7ef90f302de05cc480827281e3279c4da85eb0bbe172c2c389e1116a22c44f180f11382410c15e422b873a3e0a112c9a913c626d408389a480230044286420980221382100c011089505460088150816b004405a40b9802202e20f4c0111005024e0088092813f004404f41c580221bda084c0110211070e00887be832f00441c3418b802210520c3c01104b505ee008887e82e300441b24155802246b20a6c01123650516008828e8217004408541438022124a0a0c01122d904a6008831c8137004404d41018022040207ac0110ced03ce00886f481e31bec38384d90b4614f43da8e670c8218fc43c80e104524352076c5a5097503461d68b8e817b0e0415540ada1e605ea055c3e9171902861ce8f4281171104938408389960edc272406d933e27941a489a680d7168c169406986b6093a033c70112c501962e585c480370bcc00d40178b12005a030c7070915010e38882b4807f1bfc35a40378e1a050201ac6790411006600c92bc80370e7427940198c9e179a00bc6ff0b9d00564b389d280271bfc3264011802e019c034806b006e004c00883d70bf6197c2fe86010a6a00542ea8019127a47142ab804f009a00442fd85fd1896418c30389588033005400b85fd006e17ec29a80610b1e006200ac017006e020c00a850310f50056027892300960054026803f0026004401a8c1318c6332c09e822b07921864470875a802f00dc009801107ae005c00d847308562d2c009801b00220f5c3f6893d002e11cc215887d006e197c30090090aae47140ac8153084a1fdc0c5913f02461dfa00dc01b002e00dc009854d1d0e3d7200dc013002a005c01b801107ae17ec2fe854d07a24024281856100360204277842b1996335c2b78047079217dc609813d00ca11cc0214065808e00440098419006a17f4300845105a22eec3fd80d10eb5010e0088013083200541eb86650bf6197c30080430d8e01b48e291c700ca09940788bbb226a29143b8888680db004420c8013006a0f5c4b78c4d07be08c47df4065802617ec1c691c70341006e0088013083200d42fe86010272055c0ac815317ea324460980f5046e04a419d821d18c5005e01b801300220f5c2fd85fd0ac2005c43e801b00ca1624278910f1e3e17ec2fe8b6b102218b45b2406580220f5c0098017024615aa00dc01107ae004c00b8449006e17f42fd8561223a) (ReplayFast.packedGroup 6 0x127c73987ad01820ac428e8519032e110c03e8214809f013c2e683de845b08b40ab8193051e10a418a422d8e9a15340c488e680971ccc025421b8d0a4a9a0f1c8150bae029a039c40f00e50786390814483bf13041f8409b8d42026a0e8c311129d070e19c80431f162ae20d9c5d704b506a6417822c834f0fbc30f418b89b2069a0b9c72f0f890586137818a80070104001414d82e600aa009cb8700262db20a3c9f715520dec52f40ab81562e2a053c335014d04e63a08a60821f06a44ff40ed849e2c8a06ec6950d222952056c0b3051615e430d84270569029e6f983351b360cec71140a5a28a0662044c1590aa9021608281a31f61019e07f819e80a30abc8de403f87360b1c1a9401782f202b2009c0170e9a004c4f3402d8e6e0534130825f05b6130434290ff0806149c73983150056064c0c6810e8027004c00b84c1086e2d04016868509b2180c3be85f30e5e16dc0b58033007e4a9c1eb90ff02ca03040d9838506360efc0cc82f10dce0bfc08884ff102e086c3b5403f8c06004c00b85b7006610dc260803f08da43fc0b280c103660e140b5819d000205e4903403f8026005c2db8685098239cc0c9803f063616dc0098017098210dc34286490c0600cc39b814d02d61b7c37386f306060dac056857105fe125c0da81090076054409c8013002e130421b86850c92180c2db8737029a070c0e886b10892116454e87bb107d00fe2db8013002e130421b86850c92180c0198737029a070c0e8816b02ca00fc181836b015a06e4202803b124e0194042859d16b900fe18d85b680671cdc0a6825f04c205ac26086a10d0a170c16d8165049a43fc181812d1ce60a5418a402d8b122dfa00bcb910c722e4a009c017005a004c56d87af136d005e54e8701162a163426c83db005a005c01984f907160954218872f172618e4391803f24361a1c5c8403f8e0217cc3b682f315a500ce1c582550b1a0f6c33e843109b21c042f9872f103a205c7b9880b24363c241d4904b0cba1a1c91481dd014605741458fad1d2642c417886e70ed63b1c3118b8d0c561c5c566401795de004e58a8017102e201c0098607153a0784302803305ea00b4132870108622d0426c858d20960c640a384f908ae0374189841f13061d8c7a3909f014e02243f2401796822a740168013162a10c4784860703be181401982f504ca1c042f9872f09b2163442392290ed6057c0b080170a1e14241e582a709f22074405904b01ba427c4c18750802f2a740168013162a3c24914816102be0bd438085f30e5e13643b5858d0862181c0ef86050066099400b82a709f2107440e880b2096037484f89830ee61ffc3aa83cb0c2e0fea00bca9d05ea1c042f9872f09b21dac3918b9280272c5401f80130cb2192c54e82f5005a09943808b410be61cbc26c83db0b1a005c16c83a9060e14543b583e3109e1424391880d103e115c0a380dd050e0dfa009c01309b22d02009ca9d05ea1c042f9872f007e004c3b5403f90922c541d48b4080272c542f9872f086219f43b08b4107b6163400b83a9060e1454009884f083e1424406845701ba1acc076402d962a00fc5a084d9153a1c041ed858d0826172c51381e300a20c1c28a8013109e00bc052881f028e07ac577898305ea019c01685090f71104e51381e30cfa005c5bf403f944e2c541c28a9d1682078c2c6805105b2213c0ae880d103e00fa0a3c4d90b1a0f6c18c814709f1103e2ea85d71aad102e2af8e7887f3167c257817487eb10dc0c343ef8df61bf437c8a6a87d309840b9837286631bec389872d0f8a0cc419543e589ba168c14e425384a648b217fc6a705fd0f8e37f8f2909f10f864218198850f0a1c41543df92a2394a148c2911c910f762e485270181071607481c487b3177c2f585e9014104068b087f30d710276080928c8093012404e407d809201f2122c049048902e602480b881430124050428580920a12139c04904e5070e02481c284af012412b424d80920932116c049045902b602480ac8107012404140ef809203ba144c04905110f46024855a82fb01240be4001809200021e7c0490999027e024809e8793012423a43bf80921caa1dcc04909b50ec60248786875b0124259418b8092062a196c0490659090e0248242873f01242734171809205c21c6c04909950e1e02484c286db012425e43658092128a177c04908d50b9e024846485c3012422a42df809210ca16ec049085d0b6e024840a857301241b642b580920b9a147c04907c50a3602483be84df01241dc41b780923ada015c0490055020602480808177012405d4181851a0a3c71840998132395c2ec8e52813317441ec404f92a23942026cf77095e20c2025c69f01e9012602582ef06ca1c4402782b5095201340248099116e0e9c15c82c505b6153c0bac6931175026602582dd01320e9c2d9920281330b7415a84c71159012e16e82b5097e0bbc1b28711009e012402588d9123a1a6c1378743111e20cc45b85b302ea06dc4a1815d0131013e02782ef0b360b7c2d18181114a05740b5920311fa0e9c47591a9119d0b7e2cd82ef0092012c1c388a705c206dc901815d074e0b7a1c3c59b02ea22da1b2c04f12710b4642085da809f0d94027804b05a2220c2974365809e012c168852f0bda0ad20c0c049009606021a9c64522150c76745873a85df)))) (q (q (q (ReplayFast.packedGroup 6 0x4c0b98b1c816b02d42d5411f82d608fc1d1831b0dce0c041c283bf06e6098409582ff02fa19d418186f305e21b7c3a4811f127e06d424b83d51f1e0e141b9866b0b0e1664591816108da06640888b4516d63e34385411f82d608fc1d1831b0dce0c041c283bf06e60984095882f05fe05f433a86f30dbe1d2433f87af0e6e047c0a8815321ee43b41e3819923920a54233846d0b0215c41f981450b36004c5a28f8900e2145a0a2c145030104ae97c812b05ba4ac41584265821e2892104c2091675097639c8035017d08a60178564842f0e1428041d99ad60c2c6f640f1860203c205fc04d13cd01c605f8580809b1d244f081d9009a23341d28224809b1d2c3a489e1042e16ec2e089e3139a270421a89e30e9227844e98071135a1a240269243236a422c1f989b50c2241a437d83d71046206412e42178e920af20ecc9df0c5e278a05bc2051dfa487a026c74913c202dc4d6822500721d2c1d786ad13a64b2c4e089cd009a26d205bc9e30e92278411283f50d1210d2050c19908d2067203cc1d90f4e01e42d98035058a02841de85532086236c05b8217015606b42db846f073608a210bc21715cd08a695b88930f860a941508247041627da10bc2bb01a107ae11487f2828f07ac046814683b31d342c0410384da040a0bdc1e520d105e629e920909ae160c27e4129944a04a41638a58825309940bd86b113c6085c1dd81d9054e05e439b816b0636067437386f3025107661328217078a05ec16781d90d26296412386b113c619ec636874f054e49ec7058acf15d61ecc389840b10e909961bc838503b21a4c56791cd15d5085e35889e302f60994153821707460f1c3d383a302f205ac33f811d0339085e56781d90d2605ec16786b1054e19ec87288930f821f0c52c8aeb048e217c9348ebf10ea0dec1028b8b02ba2a6c0cf80a304e2077485e908083b32e4c0bdc03513c5050e2dd88550d4503c637983030ae200aa01cc7490e3600e415e4095a1da02541e3816d0e6a3d2c0dd86a1017205ec3478143019207640784183a41e48cc10b412f835e04ba020c041030503de07b864324cd0a5635e86c10169038e71c85d91c75018e07188130f9612ec03182d6845f1ac43a741d59536075414a829b006a08ba14dca9b05362652107c55106a2083a14dc1d5006a0a520eaca630e722a6c0ea829594ca29840838a7281ff03fc45e428b8d620a061ec867f074616cc0b58385127e06740bc814f023909fe5c589b915cd09f638381c6809b162429d859d00990796411882510662244433865103c909d62d1827882a7054c084410b8e6217d43878275053a21bc085427987320d8c7418844829b19e40a6425f8e5a222c801876a84bb1a5c2c484a484a337741878d7c845f2a6c1178996842f17945d58217080d06a62cd81a88483151c5c841ffa40a1a34059836504a60f220f6c28306d907a607080d91a4d074e2cf870706624b0a0e7c5890df61c1c2cf817309b20cac17887b5068e09f440b9258838b1dbc24a839d153d06fe0468ac2825b04b435783b1057e1484295825d05b9052e5518aa50b3e2aaa041c74d0d7e1b1435d90110e9206fc0e782fb0e6e00040f482ab050243b41d181c521ee422c3c7801d0fb6020c0e985990ef2118c23489330936052a041c1e921da1d240e7874d037e000435f86bb03da020c2bb82b883db404417d81e90502422c3a481bf05be111c0f041e98e92073c3a681bf00020d5c1dd8355079e4ab42cc41df931a26241ce898681030d5c1aa808083a7131c2e441bf85f606fc1ba8ebb03da073c39b83a31d5e07a423f84810a5d06fe36282fb03da198c12a825f03fe09040e982fb03da07fc331825504be0904130807706aa0a0414181df0055052e0df87a10296402c20c8e5c848301fc21391c5059907fe0f6901704be098416d8675213205bc015842303a5077e04081f703be0ac20f6c35703d905c639b817104c200aa0f6c11b0555073e21582fb039e09f40ac827f0482074e2648080839f055c13c41c789b2167c2c487b5102e1bec34b8107065605cc27d823705ea0be4857414d8862162c257928b0249042e3f1856306cd03fe4af8dd10626387a036c16b033d0036145806d05b2074c155829504aa042c3738375029a4784431866103da03fc80881c725d2228c1ad86e50cc200343a783d90af9071e04b88b9039e00ac22e849c801b1d3c2e583d910860c1413285f105860034461837d0c8e071a0e7c09711721d94015414d84aa042c373836f0746074c036828b03da095408586e706ea1b9414a92e91146198443182d920220aac07f874f07b215f40a680971f6a22e40158075093a100c880827280db095408586e706ea05741b786e503a60a5414592e911461984869832f1fbe0e8c15a82a70afa48f403a8fb500da05361618d4b1c3e345c14d8de680db134c161806d0e3a07fc38f8869137a18e44df414594fe2aec1a48b6a8217218c869828b0e6e09443118621065e073c0f784cf028a042c1e9814c85b34044845425184aa4ba48698250856b0954974829503420a9e122874e83a70954869828b03a60eec1b7429590c60e9414a429b8536381214ad23f1fd90a1e1b990310f6109be342847684b703b42c6824f839616da116c22d0e9a055c147842905d60cb417684ef05d215341e186bd0d82) (ReplayFast.packedGroup 6 0x1d342c091e7002e1a1417482e305d60bb41de802700520ab421c8263051e012c1e8801d033a068400f840106ae0c940068242803f0ba48e48581077a07541e2800a803b06dc0ab90ed0041005e00282e9077a0e1487987491e320c6c00b874d23921b7c878803307a1001617483bd0786007c002801300da005c011922e800b00141de83c3003e43cc39b86c505d20b8c1768829003a1af43608197033e05bc0b884030511007600f83bd000a1d342cc85b5075900161de83c3003e43cc39b86c50e9a1604002873905d20b8c176803b0a9a0f4495681771bae004c1b88373245e03343db900d0dbe1b9c0cc852d042602748c381db003a269422c89d90fba009200fc74d07860ba41768039008a007c1fb81990b3215cc39a8294803f011401c802f0d8a1d342c083c305d20bb402885b90b323d740cf801f0d7a00f2028c045005e1d340028739078616f401d4045807200bc3a683c305d20ef40dd81b92122067c0cc8599029e03f44a98132807300bc362874d0b02001439c83c305d20b8c17683bd012205b42cc8f5d007612dc28183c50d7a1b040228039009e256c2cf822d042a068c11d87ef014e052a022c7390b32160417183bd035608b4010403d845a1b0401e402f8a8a001617182ed000a166c017804509c64bac4a980cd0d8a1a92022c3bd0b360f0c174804502da08d2022c7350b360b8c17686a10d8a1b0404d90fc805f00142cd802e807716641e8402f8e921d3401782310b6d00be1e182e905c60bb42c08599096e1b14360803112b6026c1164005800a140c3a4874d0b020f1436286bd0d8200bc2cc80bf07860ba425b835f05da00e400f822d0076067c01ec05d032d00ee0b585b680730f0c17484b705c60bb41de80311cb238dc4ad819703d221cc116819f19aa36aa017c3c507860ef405f83870b72025200fc3c305d2424400f40058e9a0f0c17183bd0e920f442cc83c50d8a00142de80be800b0eb43528095000900966a48cf1046e0524114402183a2268a00fc1ab033d00361de80ef21d9002e876883f0bae03fa004c18d254e1662003c2571145001600391451052039c0068077000a00241b882870dce03ec80081de8013001441480e7228a0f1c00680e921e6025c00481df01f604ec7f1866b0cea12740b7802b049a10141e981e0801300e480040059052039c8a280e9019e01dc8798d1d1c7e3834729826b001200bc0028211043236746fa813d02ce089c08687a3201612ac25680628013405c1944007800e451400488b9237a3ed41e3807700ea0d64182800b1266367468e8e3f1ca6383409e816704d61e7c086908908a635e40c48e58801345140cc800b1b3a34746d88e3f001204f406c808701f2059c081879d0f3e37643cb8f472116058c8a080d506f60c844ce400b809a1112004cd9d1a3a18746d84007908608440524005800a032c45a4005808a00840028df5000e36b40048051001600d4037400b913a0e5c45040058042011400581af228a341c0238df90912001c6d68c670012210c1d98d6b007604d409b863b033201d4012801f000a080201dc3bd1bc61d641dd8ded024237a2010c00b00760adc010403b916a032c845803500a6002445a80cb018600f4064800b008e01bc72684891ca60154750803b0d6e0c9c72b4055880a102417381f0807b002c023823d1e4e00f403783ff1c99014e00590ab116a032c004800700aa011c029806f1c9a36c47128dd90912394c02f8e3f0612238a02fc191032a34740d98e5880a722d40658009000e01bc0298db11af2255c3654021835e017c0668021003e0884821813680bf01dc03a8219004a04ba002c0451bfa002c0d791451a0e011c6fc800500a60154066801f08fa38042ec83b51bc60724894879f04d23d1c6df80a9230611246fb860b018900261c2800880a3014c02a82931d7900260038045008e0144244848f1bf2390402f800906e21b9c0eb4009808e01146fc800b035e4514421908b1a4235ec0048dda80bf0adc9134051800e42c439b835b0016001402a804500a20dc41b986df0dce0c0c3358261049a00ac87b815102120bfc03d821d1ad636b46f48ded061603da028cf13001606bc8a283e0800f001c005850100a20e84108405180a2002c003850100be126410b8097020a068c879824d0aa1017e0058007020a140402f828d042e43ca02fc00b00a21274357821080a3002c0d180070a021cdc0298045008e12242478483117237e415782b310860adc0428fe31af638ac09381c11bb5001e0698e850016021422080d31cda3a14005818911f2068c0308007008a011c1e380511bf235ac6f484890a4207646fe805f1c01034e03087350ab2002c0028055008a43dc10781a301960ee483a81430dba1b940a8806f1af236c46fa908b12ae034a037c8c900de23a41cd88fa80df23241ce83971211018600581af041e002c0d784410e6a011402384e31d0a39b404b806f108608443298fc9056e38046f48df9091214ac2018dfd00fa176446e818f03b1010e2bf80c0802708fc2c3816b0e6e0c6c33f838507461d2436f82f10dce0c041818373077e19ac130817d05fe04ac08f85810b3215342608161034e010c49f809902a206040e180610b3a137400940438cfe069c1c2817d06360bc42cd806109ba010c009c019002501860d38b5900c2)) (q (ReplayFast.packedGroup 6 0x4400489db0c5a277c01980248013005c0088381017e26941ce869b052e26d400a89ad00322244425889310a21f0c4f180030e2622c402b8027007a262c34b866913be0bf490f8247068e0d2c1a6817f055202f40049025125237ea00cc031017e1cf41fa8990802f005c4f180bf0d2600544d6835b134a1c4c4da80190df626740f782fb20221b641c0839d256e224c44886390f821f0c429881b1096276c31780570d12277c4c585910cf6091c42f82450d72081425490250c1e0f5c0ee817904e227040518a09203100664da89e3003227344d280bf0692010c4e0804980b64c12021c01713c618bc4ef8015204e26b200cc015073e26b200bc04d045d005600b90cd0032274c2578017008619e405f86930892269438988b511620e14792838d132226d400a859b063a05d420f854305960b2200bc0190cf202fc3498449134a1c4c45a88b1139a10c402489d3018e3e442578125029a005c18e880b082e073406d84d48093273421880bf0032112402489c1058613aa024c0431e4602fc4d28991073a1c4c95b88930f86010c00c85ad016e217c4c5838304aa0dd482182f10dce1bcc1a189de808702fc4d2871302ba05dc4e6804313220e7495b888f106648a44da4043934a00640ae8177017e273403589c10d261c4c4da81a91de100664f18003134a006401389b5089202fc4e980150086074c4e6404393a600bc39b80bf0e261a5c01a8049088227040c380f50b42264434d831d0952014200cc9b508920d6c05f89a50e261cb44ed8019004e274c00a89e30c5a1a5c4ef8c991382135c738827b102e0bcc4458727133900664da89db0dfe11241ad80bf139a0b0c00c80271f21006626c80bf134a1c4c11580190db20bcc4ce4029805212fc117400580860012009c0130009000e00180048023004400240558d62099a029c0b900090126024800480a303ac002404b879e0012023c615000901164828004807b0fac00240399f0a001201ac6a1000900ce34e800480631a14002402f8d060012016c4c9000900ae26280048053130400240278e9a0012012c6c70009008e0b580230e6e000c1d1838520623a7400983e906e601b4331866b0cea241405a4023850209743a7402186b6051a00fc541039d00761c880ac802f19e41fc40118702020a006c34901e5002e2ce80e48013011c06b400593c200141d58011001100165c7801115d200345bc800b16d2001459d917f04fa2e42008c9e1001a2de40058b69000a05ac5658f23070a19fc52b836115322e441ce84df167500364f0874b17222e3c00686e70f5100360028b8f0e962e44565854720860e8c5c481a50176295c54c873d1ea6006a005c9e112a60016565800b000a2e42005c0d113c220bc06889e102d62d5c0058b690b461374396871914ae1a6c1ce874311220e8c0b4838506362a64178811317060d041048b88801703444f0886d0c1100261208b8e800b00d44f0400385c60bb41de80050d0a000c3a486c50d7a1d342c0800b0b2a00240c48193001a00440f790310236111414783e7002e00c404c81550459005e87786850b92226495383fd0182084c0aa92810dc2106a008c00d001600142ca874d0b021b141e2874900060ef4008854d0b921de404c8181134a076c19b8da880230034005800903261d342c086bd0d8a000c002868505c600440aa821b0dc21bac01889290a0900460058009000a1d342c086bd0d8a0f0c3a4800305d20b8c17582ed077a08b400890f303261a1444c84a1254e100c210811702e1004622280b101c50036004800310850026002800b0b2a1d3435e83c30e92000c34282e305da0ef4004873721e60bbc41480f504c200340cc837108da03c44468f85005a1722006c0090e6e1af40028685077a0f0c87982ef01ea098400582e300060bb441486c5031a05bc137802b079a0302004c005001616543a685810d7a1b141e183c50e92000c34282e905c60bac1de8445001a46f4004809f0ce20f74018400985c60014005859500060ef417582e90e920f141e186c50d7a1d34222800d237a1a141768f8511321284004851b02b61082006c6b1033245140578461001a4aac250851b0162023a005c2eb05d200141e186850d8a10f41e2800305c60bb4066874d0b0200444ad822d001a06840ce83bd009e1d248b2844521e605bc12187b70016078c09c401180060b8c17680050d0a1b1421e80cd0e920f0c3a683d10b020f1417583bd002210dc82183dd043e078c4d24011800a1a14362843d0e920f0c3a683d10b021af41e282e905c60ef439a90b505c210ec947801101260614045800b03a900360f681fc8007000c00980050b2e16042ca858708920b8c17582ed0d620ef401a84c103a203b400f815d001a170c97c81650fb20262006c5810b6e07442d388270b3e093c26c807104b207ec76881e51e2e0b4407084110972059a001c3c30e9a000c3a483d080071d342c0801705c60bac17683bd0e920084001801d051d000e1de80050e9a160401083c521da1d2400691e7002e0b8c175840d0666087c012815d25f23b3401189a312da256c167835d0362148c2948a3b15ce01cc03e829f0c6e000c62a402585c600143a6858109d21d2400b801e804724a40914021800a13a43a68581002e0b8c0ce815d0e92007e3d9824f03a20c7c2db400d800a) (ReplayFast.packedGroup 6 0x3c2c08001009e10ac044400d8036008c012815d07820e3c1bc8053001e07ec396858103aa00740768627001a0bd413c801f156e1bf426e8021033500365548061001e16040ea80ed15ba00345754025807a00240dd80250036003c2c080298b420962012c00900460e3c007854d21ee009411c802f044600a400380031c2a395c6be8e0101be24d414c82d4805f001c00790f7004a008c1c7854d0b02080c3d8802f006a00a4673814101ea22644ad4029801e01c2012c023071e0754007854d078216044ab80250196010a012c2511c69008e0038003078e001c0078003004a008c160886b02b204c427780468047003c0128023001200a487b81a301424a1a014c009004606e40078001005200fa012c1150011008e003800f006a008c87e80390075008e2c080990012032c00b400f80be0024003804d004a008c001800f00a30114008404d804603b2012c02501da009400d858100a200440e5804d00c60832028c00700060112007c01d000e160400d859f0006162c2188681001e223c41989470d9e1b44028401d84ca006a007c0070b02006c001800f003a005a028c323003a0b4a026c00700060072025cabb12c22ada024cadf12c22b7201bc7bd0b0100c65ac8aeb12c20e6456740138026075200ac7070dfa0bcc00a833c8043137432886551f763dea00fc01b16b209d45674013800e0b8400980088037017400d401d874e032c2e181bd046604b200cc5cb0bb6161c000401780ba018a003c007159e002400f800700b22bac02583990fd60bdc44787e1002e04a451283a723f20da200bc04b003e0164003800900ae1a4c59e906d062e004402d90430099001e02c804b000e005c33d810e802f016402581cb003e016400b81d500ae03b400c8aa9069218bc024803104fd006600f8059000e006402b80ed09b2005c0ea86fd009600847aa8249021609fc00e8031a0861c1200ec04b011a23d447880171eaa007c02c805701da13640ea86fd0e0e172c34980490b4618fc320834f04be21840804017800e007c02c800900ae03b402587070d260e3c03680190cf6005c2cd82850b5e3bc431c8259002201248f3834703da00c200cc03713fd005e00f805900da1bec0038009002e0e3c025869300aa224c44888531096007400c86b9095209cc29c81e7068e014200ec055111e20cc4488825003e0164036862f04fe002402b80ed09b2001c00b838f00961c1c0c182590a7a01242d186d50a260d1c00883f30b2e00744594055803e0164036862f04fe001c004801700ae03b4025910b260a018c0c18704800f007c02c800900ae012c349800700da41b418b801100b6410c02a4007809601640e58059000e1c14317904304fd001e00f805903aa015c076804b0e0e1a4c02485a3260a0d247788aa900223d54003818a809301240254067a5e603b2025c0090096006a02cc00900970a2c00f4031837e2b9200ec38f05061a240f7836d0c1e02bc21e81f700620682003c0b3000e161c03d807f00960b9400e81f500b2047445440598d1a02cc1c8866107da11ea003c0b30722161c00380670341001e1c88007000641b400f40078d1a02cc02585870cc2001c3ea80588097161c1c9804b00d64814039801d023207cc0ff406b804a01bc0358010809701bc2c38f5d072602cc346825300e6046c08c801d079207cc00f804a80e702cc454406f80ae161c1c98e8700d1016e12e805a809b0974026402984ba00a2021c25d0085006612e80188077097401d402184ba0082036c25d049d01ae12e825a80d309741e8406584ba01a2031c25d03a1000612e800080c309747c7405382da0022016c16d0b7a014a015c02b005a020202dc0ed04b2074413b40518b960f1c2f68078808316f4004403793ee041c512401f84ba08ba00dc25d0b6d0046008825d162900460088aad00c2245c39c8b13096a009402d8a03147a1a6c00d910b03f20b1c44988910f86214c3eb884b0da61ae400f8a67006719fc004401f8c8218fc17986fd006e010200dc011004e2c02008caad00c21ce458984b5070a016c51e80630006006c533801115f2007c57f817700a23eaa00dcaad0e7a224442587d70e261bf400d8377069200cc57e86291299018e2e5822e80c301741cc8ad480bf138c7e2800880bb008c004405b905e002202bd27b0011015680d855c809b0b3c0948b930f6602ac4ba8acf01ba296457589791eae439410591a904960bdc44988910c66157402a815f1d7e1f0c3eb901b05460d1419f8a9b059604fc18683e51ef9006e556801b161d00963d780088033009400c4043859e1a5c0e28064807f05b42cc403d83720022018c11b06c9005e0048395002e0e9c1d18031035a00f44fb8aa9045e19ec55888f511e21a4c2e58acf22161c1c01f86fb1122212c32081ea807b00241ca8017074e0e8c0188043035a1a4c38990e5112622443e18853109649b401e89ff12062b6433d885f0d72081c11785cb15d61bec0f5403d806200f4004404380120e8c1d38017035a00241d182c713fe00c400482c713ee00f61d3808d025100c600b8009074616da012c129035a0b1c0874019941e289a00bc3ab0011005612f8878801308941ad80bf134a1c4c00a89ad002e278c00c8891109626d4012899d00121b62012c349004e19a2004c015135a005c4f180310006))) (q (q (ReplayFast.packedGroup 3 0x16f4003800300a2001c001800d071e0f1c007802b006603b42c0858b002a00740468add002e012200ec007001a00cc07680150b02162c001838f078e003c015804b156e005e031817b01960fcc4264015801e00c42c0400d801a003c1a380010b0201740ea801b03f600242de806d01da1c0c0b9832b05e62b3a006c01b000e000c1e3838503aa0de441e80010b360034007801d00da0964038827909ae0054575400d800e003c0fd800300120f1c1c281d506f21604036825915522b3c31e81c700ce0192000c009000201740068317002d0006003800300ba0034000802d008a1662000c007000601740068391078e) (ReplayFast.packedGroup 2 0xd444c8004800700041db800f00d20e542c080030022165400d81fb0c4e1cfc02e889503aa01b412c80ed09be002a001c001076e003c224803b072a006c009805d04b2000c81580368007006c007807100020edc224803b00d2161c2a683bb0b0201b412c87030712168408880410521000600d80090002)) (q (ReplayFast.packedGroup 1 0x4014801a8003000c019800f0b0215340388001076e0e5400d81fb0e7e22543af801909522244412806d04b23a6c1f9800700020edc00780690012) (ReplayFast.packedGroup 0 0xe009c007858100ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27666 : (runProg 6 (evenMask 217) (s27666,get4 s27666 0) p27666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h16 h52 h62 h64 h78 h91 h96 h103 h106 h124 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27666 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,Z5114,Z915,Z915⟩,⟨Z1799,Z6186,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7624,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3862,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1116,Z5396,Z1116,Z1116⟩,⟨(R u103 Z2005 103),Z6497,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z421 65),Z4407,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5691 u62 62) u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,Z6796,Z2162,Z2162⟩,(R u57 Z2955 57)⟩,⟨⟨Z645,(R (R Z4730 u62 62) u126 126),Z645,Z645⟩,⟨(R u96 Z1527 96),(R (R Z5855 u62 62) u126 126),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2345,Z7185,Z2345,Z2345⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z5185 u62 62) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1848 68),Z6254,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2660 u116 116),Z7699,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z225,(R (R Z4063 u15 15) u91 91),Z225,Z225⟩,⟨Z1150,(R Z5422 u91 91),Z1150,Z1150⟩,⟨(R u103 Z2026 103),Z6548,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u117 (R u103 Z2835 103) 117)⟩,⟨⟨(R Z514 u15 15),(R Z4568 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1328,(R Z5762 u106 106),Z1328,Z1328⟩,⟨Z2224,Z6866,Z2224,Z2224⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4960 u15 15) u91 91),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u96 Z1581 96),Z5978,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2407,Z7275,Z2407,Z2407⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5274 u106 106) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6365,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u52 Z2684 52),Z7751,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z315,(R (R Z4181 u62 62) u126 126),Z315,Z315⟩,⟨Z1180,(R (R Z5496 u91 91) u124 124),Z1180,Z1180⟩,⟨(R u103 Z2059 103),Z6614,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4643 u62 62) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1364,(R (R (R Z5788 u62 62) u106 106) u126 126),Z1364,Z1364⟩,⟨Z2254,Z6976,Z2254,Z2254⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 (R (R Z780 u14 14) u15 15) 16),(R (R (R Z5027 u15 15) u62 62) u126 126),(R u16 (R (R Z780 u14 14) u15 15) 16),(R u16 (R (R Z780 u14 14) u15 15) 16)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z6030,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u103 Z2444 103),Z7501,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R Z5326 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨(R u117 Z2740 117),Z7818,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4306 u62 62) u126 126),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u96 Z1216 96),(R (R Z5570 u62 62) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),Z6674,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2935 121)⟩,⟨⟨Z619,(R (R Z4686 u62 62) u126 126),Z619,Z619⟩,⟨Z1459,(R (R Z5821 u62 62) u126 126),Z1459,Z1459⟩,⟨Z2306,Z7050,Z2306,Z2306⟩,Z3341⟩,⟨⟨Z879,(R (R (R Z5052 u15 15) u62 62) u126 126),Z879,Z879⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨Z2485,Z7574,Z2485,Z2485⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3674,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,(R (R Z5154 u106 106) u124 124),Z928,Z928⟩,⟨(R u103 Z1808 103),Z6206,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2585,Z7649,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z181 1),Z3875,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1121,Z5404,Z1121,Z1121⟩,⟨(R u103 Z2010 103),Z6510,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z428 65),Z4419,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,(R (R Z5696 u62 62) u126 126),Z1299,Z1299⟩,⟨Z2195,Z6819,Z2195,Z2195⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 Z685 78),(R (R Z4906 u15 15) u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1532 78),(R (R Z5864 u62 62) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2349,Z7224,Z2349,Z2349⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),Z5202,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6270,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2665,Z7708,Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),(R Z4104 u15 15),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1155,(R (R (R Z5429 u62 62) u91 91) u126 126),Z1155,Z1155⟩,⟨Z2030,Z6558,Z2030,Z2030⟩,(R u117 Z2845 117)⟩,⟨⟨Z523,(R (R (R Z4582 u62 62) u106 106) u126 126),Z523,Z523⟩,⟨Z1337,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1337,Z1337⟩,⟨Z2234,Z6874,Z2234,Z2234⟩,(R u52 Z3072 52)⟩,⟨⟨Z745,(R (R (R Z4977 u15 15) u62 62) u126 126),Z745,Z745⟩,⟨(R u96 Z1588 96),Z5990,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 Z2429 103),Z7284,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3479⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5283 u62 62) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,Z6378,Z1924,Z1924⟩,⟨(R u53 Z2722 53),Z7760,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4195 u91 91),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1189,(R Z5502 u91 91),Z1189,Z1189⟩,⟨(R u103 Z2066 103),Z6634,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4652,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1398,Z5802,Z1398,Z1398⟩,⟨Z2266,Z6987,Z2266,Z2266⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R u16 (R Z784 u14 14) 16) u32 32),(R Z5032 u15 15),(R (R u16 (R Z784 u14 14) 16) u32 32),(R (R u16 (R Z784 u14 14) 16) u32 32)⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2450,Z7512,Z2450,Z2450⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1088,(R Z5375 u106 106),Z1088,Z1088⟩,⟨Z1965,Z6450,Z1965,Z1965⟩,⟨(R u117 Z2744 117),Z7837,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4315 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1223 96),(R (R Z5582 u62 62) u126 126),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),Z6690,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z627 78),(R (R Z4704 u62 62) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1473,(R (R Z5833 u62 62) u126 126),Z1473,Z1473⟩,⟨Z2318,Z7091,Z2318,Z2318⟩,Z3355⟩,⟨⟨Z888,(R Z5058 u91 91),Z888,Z888⟩,⟨(R Z1760 u106 106),Z6133,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u128 Z2492 128),Z7585,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3691,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z941,(R (R Z5163 u62 62) u126 126),Z941,Z941⟩,⟨(R u4 Z1825 4),Z6214,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2609 u116 116),Z7674,(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1126,Z5408,Z1126,Z1126⟩,⟨(R u103 Z2014 103),Z6518,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u53 Z2807 53)⟩,⟨⟨Z440,Z4496,Z440,Z440⟩,⟨Z1304,(R (R Z5703 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2207,Z6829,Z2207,Z2207⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4935 u15 15) u62 62) u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5871 u62 62) u126 126),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2376,Z7244,Z2376,Z2376⟩,Z3427⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R Z5217 u91 91),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R u53 Z1879 53),Z6278,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u52 Z2672 52),Z7720,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4113 u15 15) u62 62) u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1163,(R (R (R (R Z5471 u62 62) u91 91) u106 106) u126 126),Z1163,Z1163⟩,⟨Z2046,Z6578,Z2046,Z2046⟩,Z2859⟩,⟨⟨Z541,Z4604,Z541,Z541⟩,⟨Z1342,(R (R Z5776 u106 106) u124 124),Z1342,Z1342⟩,⟨Z2238,Z6913,Z2238,Z2238⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z749,(R (R Z5014 u15 15) u106 106),Z749,Z749⟩,⟨Z1595,Z6002,Z1595,Z1595⟩,⟨(R u103 Z2435 103),Z7367,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3789,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1053 117),Z5298,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1937,Z6402,Z1937,Z1937⟩,⟨(R u53 Z2728 53),Z7783,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4224,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1203 u32 32),(R (R Z5507 u91 91) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z6654,Z2072,Z2072⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z4666 u62 62) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R Z5808 u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7009,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3317⟩,⟨⟨(R u65 Z843 65),(R Z5036 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u16 Z2461 16),Z7518,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3839,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1099,(R (R (R Z5380 u62 62) u106 106) u126 126),Z1099,Z1099⟩,⟨Z1970,Z6462,Z1970,Z1970⟩,(R u117 Z2749 117)⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4361 u62 62) u91 91) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1235,(R Z5663 u106 106),Z1235,Z1235⟩,⟨Z2147,Z6726,Z2147,Z2147⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z632 78),(R (R Z4716 u62 62) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1496,Z5839,Z1496,Z1496⟩,⟨Z2322,Z7123,Z2322,Z2322⟩,Z3373⟩,⟨⟨Z899,Z5076,Z899,Z899⟩,⟨(R Z1764 u106 106),Z6148,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2507,Z7600,Z2507,Z2507⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z964 u91 91),(R (R Z5176 u62 62) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6238,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u52 Z2623 52),Z7689,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u65 Z213 65),Z3954,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,(R (R Z5413 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2022 103),Z6533,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u78 Z472 78),(R (R Z4506 u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1312,(R Z5756 u106 106),Z1312,Z1312⟩,⟨Z2216,Z6843,Z2216,Z2216⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4944 u15 15),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1566,Z5958,Z1566,Z1566⟩,⟨(R (R Z2395 u106 106) u126 126),Z7259,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R Z5232 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6353,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2677 52),Z7735,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4167,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1176,(R Z5480 u91 91),Z1176,Z1176⟩,⟨(R Z2053 u39 39),Z6589,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z2883 u64 64)⟩,⟨⟨Z546,(R (R Z4616 u62 62) u126 126),Z546,Z546⟩,⟨Z1348,(R (R (R Z5781 u62 62) u106 106) u126 126),Z1348,Z1348⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,Z3211⟩,⟨⟨(R Z754 u80 80),(R Z5021 u15 15),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u96 Z1637 96),Z6010,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2440,Z7389,Z2440,Z2440⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3803,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5310 u62 62) u124 124) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1948,Z6418,Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z7791,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4248 u62 62) u126 126),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1209,(R (R (R Z5549 u62 62) u106 106) u126 126),Z1209,Z1209⟩,⟨(R u57 Z2089 57),Z6660,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z592 68),Z4676,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2295,Z7023,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u65 Z854 65),(R (R Z5044 u15 15) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,Z6086,Z1726,Z1726⟩,⟨(R u16 Z2472 16),Z7536,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3858,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z5388 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1974,Z6474,Z1974,Z1974⟩,(R u53 Z2756 53)⟩,⟨⟨(R u1 Z398 1),(R Z4366 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,Z6759,Z2157,Z2157⟩,(R u57 Z2948 57)⟩,⟨⟨Z637,(R (R (R Z4723 u62 62) u124 124) u126 126),Z637,Z637⟩,⟨Z1500,(R (R Z5848 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2334,Z7142,Z2334,Z2334⟩,Z3382⟩,⟨⟨Z908,(R Z5101 u91 91),Z908,Z908⟩,⟨Z1789,Z6160,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7615,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,(R (R Z5136 u62 62) u126 126),Z916,Z916⟩,⟨(R u103 Z1802 103),Z6190,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2560,Z7627,Z2560,Z2560⟩⟩,⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1117,(R (R Z5401 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u103 Z2007 103),Z6498,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4413 u62 62) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5693,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6803,Z2189,Z2189⟩,(R u57 Z2956 57)⟩,⟨⟨Z651,(R (R Z4731 u62 62) u126 126),Z651,Z651⟩,⟨(R u96 Z1528 96),(R (R Z5858 u62 62) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2346,Z7212,Z2346,Z2346⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R (R Z5188 u62 62) u126 126),Z970,Z970⟩,⟨(R u68 Z1851 68),Z6258,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2661 u116 116),Z7701,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z228,(R (R Z4082 u15 15) u106 106),Z228,Z228⟩,⟨Z1151,(R Z5423 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2027 103),Z6549,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z515 u15 15),(R Z4572 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,(R (R (R Z5766 u62 62) u106 106) u126 126),Z1330,Z1330⟩,⟨Z2228,Z6869,Z2228,Z2228⟩,(R u52 Z3060 52)⟩,⟨⟨Z742,(R (R Z4962 u15 15) u91 91),Z742,Z742⟩,⟨(R u96 Z1582 96),Z5982,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2413,Z7279,Z2413,Z2413⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3760,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6366,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u52 Z2691 52),Z7754,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u103 Z316 103),(R (R Z4182 u62 62) u126 126),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1181,(R (R (R Z5497 u62 62) u91 91) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2061 103),Z6618,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2901⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4644 u62 62) u126 126),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1366,Z5789,Z1366,Z1366⟩,⟨Z2255,Z6978,Z2255,Z2255⟩,Z3237⟩,⟨⟨(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32),(R Z5028 u15 15),(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z781 u14 14) u15 15) 16) u32 32)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z6034,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u103 Z2445 103),Z7502,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3827,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1070,(R (R Z5338 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1961,Z6434,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z7827,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4307 u62 62) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),Z5572,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2121 121),Z6676,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4687 u62 62) u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1469,Z5823,Z1469,Z1469⟩,⟨Z2310,Z7083,Z2310,Z2310⟩,Z3351⟩,⟨⟨Z882,(R (R (R (R Z5054 u15 15) u62 62) u124 124) u126 126),Z882,Z882⟩,⟨Z1739,Z6122,Z1739,Z1739⟩,⟨(R u128 Z2486 128),Z7575,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3675,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R (R (R Z5155 u62 62) u106 106) u126 126),Z935,Z935⟩,⟨Z1815,Z6210,Z1815,Z1815⟩,⟨Z2605,Z7656,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R Z5405 u124 124),Z1123,Z1123⟩,⟨(R u103 Z2011 103),Z6512,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z430 65),Z4480,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,Z5698,Z1300,Z1300⟩,⟨Z2196,Z6820,Z2196,Z2196⟩,(R u57 Z3002 57)⟩,⟨⟨(R u78 Z686 78),(R (R (R Z4919 u15 15) u62 62) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2350,Z7235,Z2350,Z2350⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u4 Z980 4) 52),(R (R Z5206 u62 62) u126 126),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨(R u68 Z1862 68),Z6272,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u52 Z2667 52),Z7715,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4107 u15 15),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1156,(R Z5430 u91 91),Z1156,Z1156⟩,⟨Z2041,Z6560,Z2041,Z2041⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨Z526,(R (R (R Z4584 u62 62) u106 106) u126 126),Z526,Z526⟩,⟨Z1338,(R Z5773 u106 106),Z1338,Z1338⟩,⟨Z2235,Z6878,Z2235,Z2235⟩,(R Z3075 u64 64)⟩,⟨⟨Z746,(R Z4995 u15 15),Z746,Z746⟩,⟨(R u96 Z1589 96),Z5993,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2431,Z7287,Z2431,Z2431⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5290 u62 62) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,Z6382,Z1928,Z1928⟩,⟨(R u53 Z2725 53),Z7763,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4196 u91 91),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1192,(R (R (R Z5504 u62 62) u91 91) u126 126),Z1192,Z1192⟩,⟨Z2067,Z6638,Z2067,Z2067⟩,(R u57 Z2917 57)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4656,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1403,(R Z5804 u124 124),Z1403,Z1403⟩,⟨Z2267,Z6988,Z2267,Z2267⟩,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z5033 u15 15) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1680,Z6054,Z1680,Z1680⟩,⟨Z2454,Z7514,Z2454,Z2454⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3833,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1090,(R Z5376 u106 106),Z1090,Z1090⟩,⟨Z1966,Z6454,Z1966,Z1966⟩,⟨(R u117 Z2745 117),Z7843,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4336 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2128 121),Z6692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z628 78),(R (R Z4713 u62 62) u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1484,(R (R (R Z5835 u62 62) u124 124) u126 126),Z1484,Z1484⟩,⟨Z2319,Z7104,Z2319,Z2319⟩,Z3357⟩,⟨⟨Z890,Z5059,Z890,Z890⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u128 Z2494 128),Z7593,(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3692,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,Z5164,Z942,Z942⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6218,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R Z2610 u116 116),Z7678,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,(R Z5409 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2016 103),Z6521,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u53 Z2808 53)⟩,⟨⟨(R Z461 u14 14),Z4499,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1305,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1305,Z1305⟩,⟨Z2210,Z6831,Z2210,Z2210⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z696 78),(R (R Z4937 u15 15) u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1543 78),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u78 Z2378 78),Z7245,(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5219 u91 91) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1881 53),Z6282,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u52 Z2673 52),Z7723,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u78 Z274 78),(R (R (R Z4114 u15 15) u62 62) u126 126),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1167,(R Z5476 u91 91),Z1167,Z1167⟩,⟨Z2047,Z6581,Z2047,Z2047⟩,(R u52 Z2865 52)⟩,⟨⟨(R Z543 u91 91),Z4607,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1344,(R (R (R Z5777 u62 62) u106 106) u126 126),Z1344,Z1344⟩,⟨Z2239,Z6914,Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z751,(R (R (R Z5018 u15 15) u106 106) u124 124),Z751,Z751⟩,⟨(R Z1605 u91 91),Z6006,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u103 Z2436 103),Z7383,(R u103 Z2436 103),(R u103 Z2436 103)⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3799,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R Z5301 u62 62) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,⟨(R u53 Z2729 53),Z7784,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z4239,(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1205,(R (R (R Z5508 u62 62) u91 91) u126 126),Z1205,Z1205⟩,⟨Z2082,Z6656,Z2082,Z2082⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4667 u62 62) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1420 u32 32),(R (R Z5809 u62 62) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7017,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3319⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5040 u15 15) u62 62) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z6074,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u16 Z2463 16),Z7525,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3840,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R Z5381 u106 106),Z1103,Z1103⟩,⟨Z1971,Z6466,Z1971,Z1971⟩,(R u117 Z2750 117)⟩,⟨⟨Z387,(R (R (R Z4362 u62 62) u91 91) u126 126),Z387,Z387⟩,⟨(R u57 Z1239 57),(R Z5666 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,Z6736,Z2149,Z2149⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z633 78),Z4719,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1497,(R (R Z5841 u62 62) u126 126),Z1497,Z1497⟩,⟨Z2323,Z7124,Z2323,Z2323⟩,Z3375⟩,⟨⟨Z901,(R (R Z5086 u62 62) u126 126),Z901,Z901⟩,⟨Z1765,Z6150,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7601,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z5181 u62 62) u126 126),Z966,Z966⟩,⟨(R u4 Z1836 4),Z6242,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2639,Z7691,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z3967 u62 62) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1135,Z1135⟩,⟨(R u103 Z2023 103),Z6538,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u78 Z478 78),(R (R Z4507 u62 62) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1316,(R (R Z5758 u106 106) u124 124),Z1316,Z1316⟩,⟨Z2220,Z6845,Z2220,Z2220⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4948 u15 15),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1568,Z5962,Z1568,Z1568⟩,⟨Z2401,Z7261,Z2401,Z2401⟩,Z3445⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5233 u62 62) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6354,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u52 Z2680 52),Z7736,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R Z304 u39 39),Z4171,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1177,(R (R (R Z5486 u62 62) u91 91) u126 126),Z1177,Z1177⟩,⟨(R Z2055 u39 39),Z6602,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u4 Z548 4),Z4618,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R (R (R Z5784 u62 62) u106 106) u126 126),Z1349,Z1349⟩,⟨Z2243,Z6965,Z2243,Z2243⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z755 u80 80),(R Z5022 u15 15),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z6014,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u103 Z2441 103),Z7392,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3805,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z5311 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z7803,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4251,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),(R Z5550 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2091 57),Z6662,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z595 u80 80),Z4679,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1447,(R Z5815 u124 124),Z1447,Z1447⟩,⟨Z2299,Z7027,Z2299,Z2299⟩,Z3327⟩,⟨⟨Z859,(R (R (R Z5045 u15 15) u62 62) u126 126),Z859,Z859⟩,⟨Z1729,Z6090,Z1729,Z1729⟩,⟨(R Z2475 u64 64),Z7549,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3859,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5389,Z1113,Z1113⟩,⟨Z1975,Z6478,Z1975,Z1975⟩,(R u53 Z2757 53)⟩,⟨⟨(R u1 Z405 1),(R Z4367 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1268 121),(R Z5677 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,Z6761,Z2159,Z2159⟩,(R u57 Z2949 57)⟩,⟨⟨Z639,(R (R (R Z4724 u62 62) u124 124) u126 126),Z639,Z639⟩,⟨Z1505,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1505,Z1505⟩,⟨Z2336,Z7155,Z2336,Z2336⟩,Z3384⟩,⟨⟨Z911,Z5103,Z911,Z911⟩,⟨(R Z1790 u39 39),Z6170,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7618,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z917,(R Z5148 u106 106),Z917,Z917⟩,⟨(R u103 Z1803 103),Z6194,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u52 Z2573 52),Z7639,(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3866,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z5402,Z1118,Z1118⟩,⟨(R u103 Z2008 103),Z6502,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z4414 u62 62) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5694,Z1288,Z1288⟩,⟨Z2193,Z6813,Z2193,Z2193⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z4732 u62 62) u126 126),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2347,Z7221,Z2347,Z2347⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5190 u62 62) u124 124) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z6262,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2662 u116 116),Z7702,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z244,(R Z4088 u15 15),Z244,Z244⟩,⟨Z1153,(R Z5424 u91 91),Z1153,Z1153⟩,⟨(R u103 Z2028 103),Z6550,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u117 Z2843 117)⟩,⟨⟨Z517,(R (R Z4580 u106 106) u124 124),Z517,Z517⟩,⟨Z1335,(R Z5768 u106 106),Z1335,Z1335⟩,⟨Z2232,Z6870,Z2232,Z2232⟩,(R u52 Z3066 52)⟩,⟨⟨Z743,(R (R (R (R Z4964 u15 15) u62 62) u91 91) u126 126),Z743,Z743⟩,⟨(R u96 Z1583 96),Z5985,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2426 u15 15) u39 39),Z7280,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3473⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3762,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z5278,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z6370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u52 Z2692 52),Z7755,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4183 u62 62) u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1182,(R (R Z5500 u91 91) u124 124),Z1182,Z1182⟩,⟨(R u103 Z2062 103),Z6620,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u4 Z560 4),Z4646,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1367,(R (R Z5794 u62 62) u126 126),Z1367,Z1367⟩,⟨Z2258,Z6979,Z2258,Z2258⟩,(R u128 Z3247 128)⟩,⟨⟨(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32),(R Z5029 u15 15),(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z782 u14 14) u15 15) 16) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z6038,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2446,Z7503,Z2446,Z2446⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3828,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1076,Z5339,Z1076,Z1076⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,⟨(R u117 Z2742 117),Z7833,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4308 u62 62) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),(R (R Z5575 u62 62) u126 126),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),Z6678,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4701 u62 62) u126 126),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1470,(R (R Z5826 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2313,Z7084,Z2313,Z2313⟩,Z3352⟩,⟨⟨Z885,(R (R Z5055 u15 15) u124 124),Z885,Z885⟩,⟨Z1744,Z6126,Z1744,Z1744⟩,⟨(R u128 Z2488 128),Z7582,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,Z5157,Z938,Z938⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R Z2607 u116 116),Z7657,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u1 Z193 1),Z3881,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1124,(R (R Z5406 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u103 Z2012 103),Z6513,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z431 65),Z4491,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1301,(R Z5699 u124 124),Z1301,Z1301⟩,⟨Z2198,Z6825,Z2198,Z2198⟩,(R u57 Z3003 57)⟩,⟨⟨(R u78 Z687 78),(R Z4920 u15 15),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1537 96),(R (R Z5868 u62 62) u126 126),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2353,Z7242,Z2353,Z2353⟩,Z3424⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u4 Z982 4),(R (R Z5212 u91 91) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1865 u116 116),Z6273,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u52 Z2668 52),Z7718,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4108 u15 15),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1160,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1160,Z1160⟩,⟨Z2042,Z6570,Z2042,Z2042⟩,(R u117 Z2847 117)⟩,⟨⟨Z532,(R Z4586 u106 106),Z532,Z532⟩,⟨Z1339,(R Z5774 u106 106),Z1339,Z1339⟩,⟨Z2236,Z6904,Z2236,Z2236⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z747,(R (R (R Z5000 u15 15) u62 62) u126 126),Z747,Z747⟩,⟨Z1593,Z5994,Z1593,Z1593⟩,⟨(R u103 Z2432 103),Z7329,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1041 53),Z5293,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1931,Z6386,Z1931,Z1931⟩,⟨(R u53 Z2726 53),Z7779,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,Z4199,Z328,Z328⟩,⟨Z1195,(R Z5505 u91 91),Z1195,Z1195⟩,⟨Z2068,Z6642,Z2068,Z2068⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z566 4),Z4658,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1404,(R (R Z5805 u62 62) u126 126),Z1404,Z1404⟩,⟨(R (R Z2289 u106 106) u124 124),Z6997,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z833,(R (R (R Z5034 u15 15) u62 62) u126 126),Z833,Z833⟩,⟨(R u65 Z1689 65),Z6058,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u16 Z2458 16),Z7516,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3835,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1093,(R Z5378 u106 106),Z1093,Z1093⟩,⟨Z1968,Z6457,Z1968,Z1968⟩,(R u117 Z2747 117)⟩,⟨⟨(R u68 Z373 68),(R Z4340 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),(R Z5585 u124 124),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2140,Z6719,Z2140,Z2140⟩,(R u121 Z2941 121)⟩,⟨⟨(R u78 Z629 78),(R (R Z4714 u62 62) u126 126),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1487,(R (R Z5837 u62 62) u126 126),Z1487,Z1487⟩,⟨Z2320,Z7120,Z2320,Z2320⟩,Z3359⟩,⟨⟨Z895,(R (R Z5071 u62 62) u126 126),Z895,Z895⟩,⟨(R Z1762 u106 106),Z6142,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2497 128),Z7594,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R (R Z5170 u62 62) u126 126),Z950,Z950⟩,⟨(R u4 Z1831 4),Z6222,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z7679,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,(R (R Z5410 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u103 Z2018 103),Z6522,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u53 Z2810 53)⟩,⟨⟨(R Z462 u14 14),(R Z4504 u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1310,(R (R Z5707 u62 62) u126 126),Z1310,Z1310⟩,⟨Z2212,Z6834,Z2212,Z2212⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z697 78),(R Z4938 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,Z5934,Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z7253,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R (R (R Z5220 u62 62) u91 91) u126 126),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R u53 Z1888 53),Z6284,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u52 Z2674 52),Z7724,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z277,(R (R (R Z4115 u15 15) u62 62) u126 126),Z277,Z277⟩,⟨Z1169,(R (R Z5478 u91 91) u124 124),Z1169,Z1169⟩,⟨Z2050,Z6582,Z2050,Z2050⟩,(R u52 Z2866 52)⟩,⟨⟨(R Z544 u91 91),(R (R Z4613 u62 62) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1346,(R Z5779 u106 106),Z1346,Z1346⟩,⟨Z2240,Z6928,Z2240,Z2240⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z752 u80 80),(R (R (R (R Z5019 u15 15) u62 62) u106 106) u126 126),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u96 Z1634 96),Z6008,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u103 Z2438 103),Z7384,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3800,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),(R (R Z5305 u62 62) u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6408,Z1942,Z1942⟩,⟨(R u53 Z2731 53),Z7787,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4245 u62 62) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R (R Z5530 u62 62) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,Z6657,Z2083,Z2083⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4668 u62 62) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z5811 u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2293 u124 124),Z7018,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3321⟩,⟨⟨(R u65 Z849 65),(R Z5041 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6078,Z1706,Z1706⟩,⟨(R u16 Z2467 16),Z7527,(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3841,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1104,Z5382,Z1104,Z1104⟩,⟨Z1972,Z6470,Z1972,Z1972⟩,(R u117 Z2751 117)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4363 u62 62) u91 91) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5667 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z6737,Z2151,Z2151⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1498,Z5843,Z1498,Z1498⟩,⟨Z2325,Z7131,Z2325,Z2325⟩,Z3376⟩,⟨⟨Z903,(R Z5088 u91 91),Z903,Z903⟩,⟨(R Z1787 u39 39),Z6154,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7602,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),Z5183,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6246,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨Z2658,Z7692,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z218 65),(R Z4055 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,(R (R Z5417 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u103 Z2024 103),Z6542,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z490 u106 106),(R (R Z4508 u62 62) u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1317,(R (R (R Z5759 u62 62) u106 106) u126 126),Z1317,Z1317⟩,⟨Z2221,Z6853,Z2221,Z2221⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R (R Z4950 u15 15) u62 62) u126 126),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1571,Z5966,Z1571,Z1571⟩,⟨Z2402,Z7262,Z2402,Z2402⟩,Z3469⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3750,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5256 u62 62) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6358,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u52 Z2681 52),Z7737,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4175,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1178,(R (R (R Z5492 u62 62) u91 91) u126 126),Z1178,Z1178⟩,⟨Z2056,Z6606,Z2056,Z2056⟩,(R u128 Z2894 128)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4641 u62 62) u126 126),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1358,(R (R (R (R Z5786 u62 62) u106 106) u124 124) u126 126),Z1358,Z1358⟩,⟨Z2245,Z6966,Z2245,Z2245⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z756 u80 80),(R Z5023 u15 15),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z6018,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u103 Z2442 103),Z7496,(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R (R Z5312 u62 62) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1950,Z6426,Z1950,Z1950⟩,⟨(R u117 Z2737 117),Z7809,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4287,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1212,(R (R Z5557 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u57 Z2095 57),Z6664,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2933 121)⟩,⟨⟨Z599,(R Z4683 u124 124),Z599,Z599⟩,⟨Z1450,(R (R Z5816 u62 62) u126 126),Z1450,Z1450⟩,⟨Z2302,Z7031,Z2302,Z2302⟩,Z3331⟩,⟨⟨Z864,(R (R Z5048 u15 15) u124 124),Z864,Z864⟩,⟨Z1734,Z6102,Z1734,Z1734⟩,⟨Z2481,Z7558,Z2481,Z2481⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3860,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z1976,Z6482,Z1976,Z1976⟩,(R u53 Z2759 53)⟩,⟨⟨(R u65 Z415 65),Z4388,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5678 u62 62) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,Z6794,Z2160,Z2160⟩,(R u57 Z2950 57)⟩,⟨⟨Z641,(R Z4726 u124 124),Z641,Z641⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5851 u124 124),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2342,Z7164,Z2342,Z2342⟩,Z3385⟩,⟨⟨Z913,Z5106,Z913,Z913⟩,⟨(R u103 Z1796 103),Z6178,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7620,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3671,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R Z5150 u106 106),Z922,Z922⟩,⟨Z1805,Z6202,Z1805,Z1805⟩,⟨(R u52 Z2576 52),Z7648,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3868,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,Z5403,Z1119,Z1119⟩,⟨(R u103 Z2009 103),Z6506,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4416 u62 62) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1294,(R Z5695 u124 124),Z1294,Z1294⟩,⟨Z2194,Z6815,Z2194,Z2194⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z684 78),(R Z4904 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1531,(R (R Z5862 u62 62) u126 126),Z1531,Z1531⟩,⟨Z2348,Z7223,Z2348,Z2348⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5192 u62 62) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6266,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2663 u116 116),Z7707,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4092 u15 15),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1154,(R (R Z5428 u91 91) u124 124),Z1154,Z1154⟩,⟨(R u103 Z2029 103),Z6553,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4581 u62 62) u106 106) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1336,(R Z5769 u106 106),Z1336,Z1336⟩,⟨Z2233,Z6871,Z2233,Z2233⟩,(R u52 Z3067 52)⟩,⟨⟨Z744,(R (R Z4965 u15 15) u91 91),Z744,Z744⟩,⟨(R u96 Z1587 96),Z5986,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2428,Z7283,Z2428,Z2428⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3763,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5282 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z6374,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z7759,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z321,(R (R Z4184 u62 62) u126 126),Z321,Z321⟩,⟨Z1186,(R (R (R Z5501 u62 62) u91 91) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2064 103),Z6630,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2908 u116 116)⟩,⟨⟨(R u4 Z561 4),Z4650,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R (R Z5800 u62 62) u126 126),Z1394,Z1394⟩,⟨Z2264,Z6985,Z2264,Z2264⟩,Z3263⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),(R Z5030 u15 15),(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z6046,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨(R u103 Z2447 103),Z7509,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1087,(R (R Z5361 u62 62) u126 126),Z1087,Z1087⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z7834,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4310,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),(R (R Z5579 u62 62) u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z6680,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z626 78),(R (R Z4702 u62 62) u126 126),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1472,(R (R Z5830 u62 62) u126 126),Z1472,Z1472⟩,⟨Z2316,Z7089,Z2316,Z2316⟩,Z3353⟩,⟨⟨Z887,(R (R (R Z5056 u15 15) u62 62) u126 126),Z887,Z887⟩,⟨Z1750,Z6130,Z1750,Z1750⟩,⟨Z2491,Z7584,Z2491,Z2491⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z5162 u124 124),Z940,Z940⟩,⟨(R u4 Z1822 4),Z6213,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2608 u116 116),Z7673,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,Z5407,Z1125,Z1125⟩,⟨(R u103 Z2013 103),Z6514,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2806⟩,⟨⟨Z436,Z4492,Z436,Z436⟩,⟨Z1302,(R (R Z5700 u62 62) u126 126),Z1302,Z1302⟩,⟨Z2206,Z6826,Z2206,Z2206⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z688 78),(R Z4921 u15 15),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R (R Z5869 u62 62) u124 124) u126 126),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2359,Z7243,Z2359,Z2359⟩,Z3425⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3732,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z5214 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R u52 Z2671 52),Z7719,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4109 u15 15) u124 124),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1161,(R (R Z5466 u91 91) u106 106),Z1161,Z1161⟩,⟨Z2044,Z6574,Z2044,Z2044⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨(R Z540 u91 91),Z4600,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1340,(R Z5775 u106 106),Z1340,Z1340⟩,⟨Z2237,Z6910,Z2237,Z2237⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z748,(R (R Z5012 u15 15) u106 106),Z748,Z748⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨Z2434,Z7349,Z2434,Z2434⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5296 u62 62) u126 126),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1935,Z6390,Z1935,Z1935⟩,⟨(R u53 Z2727 53),Z7782,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z334,Z4220,Z334,Z334⟩,⟨Z1198,(R (R (R (R Z5506 u62 62) u91 91) u124 124) u126 126),Z1198,Z1198⟩,⟨Z2071,Z6653,Z2071,Z2071⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4665 u62 62) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1410,Z5807,Z1410,Z1410⟩,⟨(R Z2290 u106 106),Z7005,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R u65 Z840 65),(R Z5035 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6062,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z7517,Z2459,Z2459⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3837,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1098,(R (R Z5379 u106 106) u124 124),Z1098,Z1098⟩,⟨Z1969,Z6461,Z1969,Z1969⟩,(R u117 Z2748 117)⟩,⟨⟨(R u68 Z379 68),(R Z4355 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1231,(R (R Z5586 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2145,Z6725,Z2145,Z2145⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z631 78),(R (R Z4715 u62 62) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,Z5838,Z1495,Z1495⟩,⟨Z2321,Z7122,Z2321,Z2321⟩,Z3372⟩,⟨⟨Z897,Z5072,Z897,Z897⟩,⟨(R Z1763 u106 106),Z6146,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2502 u80 80),Z7599,(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,Z5171,Z956,Z956⟩,⟨(R u4 Z1833 4),Z6224,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2621 52),Z7682,(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1129,(R Z5412 u124 124),Z1129,Z1129⟩,⟨(R u103 Z2021 103),Z6524,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u78 Z467 78),(R (R Z4505 u62 62) u126 126),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1311,(R Z5755 u106 106),Z1311,Z1311⟩,⟨Z2214,Z6835,Z2214,Z2214⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z698 78),(R (R Z4942 u15 15) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u78 Z2389 78),Z7254,(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3441⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R Z5225 u106 106),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6350,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u52 Z2675 52),Z7727,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z281,(R (R (R Z4116 u15 15) u62 62) u126 126),Z281,Z281⟩,⟨Z1172,(R (R (R Z5479 u62 62) u91 91) u126 126),Z1172,Z1172⟩,⟨(R Z2052 u39 39),Z6585,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u52 Z2878 52)⟩,⟨⟨(R Z545 u91 91),(R (R Z4614 u62 62) u126 126),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1347,(R (R Z5780 u106 106) u124 124),Z1347,Z1347⟩,⟨Z2241,Z6952,Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z753 u80 80),(R (R Z5020 u15 15) u106 106),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z6009,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2439,Z7388,Z2439,Z2439⟩,Z3503⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3801,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),(R (R Z5308 u62 62) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1945,Z6410,Z1945,Z1945⟩,⟨(R u53 Z2732 53),Z7788,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4246 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),(R Z5544 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),Z6658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),(R (R Z5812 u62 62) u126 126),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7022,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3323⟩,⟨⟨(R u65 Z851 65),(R Z5042 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6082,Z1712,Z1712⟩,⟨(R u16 Z2469 16),Z7528,(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3854,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨Z1973,Z6473,Z1973,Z1973⟩,(R u117 Z2752 117)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4364 u62 62) u91 91) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5669 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2154,Z6738,Z2154,Z2154⟩,Z2946⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,(R (R Z5845 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2330,Z7133,Z2330,Z2330⟩,Z3380⟩,⟨⟨Z905,(R (R (R Z5100 u62 62) u91 91) u126 126),Z905,Z905⟩,⟨(R Z1788 u39 39),Z6158,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7609,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),(R Z5184 u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u52 (R u4 Z1838 4) 52),Z6250,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨Z2659,Z7693,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z219 65),(R Z4058 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1146,(R (R Z5421 u91 91) u106 106),Z1146,Z1146⟩,⟨(R u103 Z2025 103),Z6546,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u117 Z2834 117)⟩,⟨⟨Z493,(R Z4556 u106 106),Z493,Z493⟩,⟨Z1325,(R Z5760 u106 106),Z1325,Z1325⟩,⟨Z2222,Z6858,Z2222,Z2222⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4951 u15 15),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5974,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2404,Z7269,Z2404,Z2404⟩,Z3470⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u68 Z1008 68),(R Z5268 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6362,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u52 Z2683 52),Z7738,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z310,(R Z4179 u124 124),Z310,Z310⟩,⟨Z1179,(R Z5494 u91 91),Z1179,Z1179⟩,⟨(R u103 Z2058 103),Z6610,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u128 Z2899 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4642 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1363,(R (R Z5787 u106 106) u124 124),Z1363,Z1363⟩,⟨Z2248,Z6967,Z2248,Z2248⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32),(R (R Z5026 u15 15) u124 124),(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32),(R (R u16 (R (R Z779 u14 14) u15 15) 16) u32 32)⟩,⟨(R u96 Z1643 96),Z6020,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2443,Z7498,Z2443,Z2443⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5325 u62 62) u91 91) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z6429,Z1954,Z1954⟩,⟨(R u117 Z2738 117),Z7812,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4305 u62 62) u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u96 Z1213 96),(R (R Z5564 u62 62) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2100 57),Z6673,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2934 121)⟩,⟨⟨Z618,(R (R Z4685 u62 62) u126 126),Z618,Z618⟩,⟨Z1455,Z5817,Z1455,Z1455⟩,⟨Z2304,Z7048,Z2304,Z2304⟩,Z3337⟩,⟨⟨Z873,(R (R (R Z5049 u15 15) u62 62) u126 126),Z873,Z873⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u128 Z2483 128),Z7567,(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3861,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z5395 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u103 Z2004 103),Z6494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5685 u62 62) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,Z6795,Z2161,Z2161⟩,(R u57 Z2954 57)⟩,⟨⟨Z644,(R (R Z4729 u62 62) u126 126),Z644,Z644⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z5852 u62 62) u126 126),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2344,Z7167,Z2344,Z2344⟩,Z3386⟩,⟨⟨Z914,(R (R Z5113 u62 62) u126 126),Z914,Z914⟩,⟨(R u103 Z1797 103),Z6182,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7623,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27666 ok27666)
