import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33441 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 119860458373196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758963909) (lf 6125039686479826386958) (lf 13758963909) (lf 13758963909)) (node (lf 7315693645) (lf 828750298675085344) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812045835) (lf 14630838362) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1022399588180606988) (lf 1433647) (lf 1433647)) (node (lf 130855844004038) (lf 6051252713483388846100) (lf 130855844004038) (lf 130855844004038)) (node (lf 8121147447) (lf 1153024869840420902) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 100067101294636) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 127558583877668) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108003719927611542) (lf 7231844335302459260950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 127555697606712) (lf 3178761) (lf 3178761))) (node (node (lf 103364831690892) (lf 102266661453876) (lf 103364831690892) (lf 103364831690892)) (node (lf 105016045559987) (lf 1153009474932572172) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345375905) (lf 7010483408616565243930) (lf 141302345375905) (lf 141302345375905)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 123159932829786) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 747675609777618958) (lf 5973286981) (lf 5973286981)) (node (lf 16040911023) (lf 882793494069411872) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988683) (lf 16912449543) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 1022425976594284558) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 6936768486617095995412) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583224) (lf 1044936280431329328) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 118209782145171) (lf 9298140892434703007788) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508503) (lf 1022431477239513148) (lf 65424767508503) (lf 65424767508503)) (node (lf 52233044189211) (lf 6789194535126662774806) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277077) (lf 972880879913992252) (lf 3277077) (lf 3277077))) (node (node (lf 4228079631) (lf 963869283820683316) (lf 4228079631) (lf 4228079631)) (node (lf 68723570860077) (lf 828739303424589836) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400242012121219110) (lf 792718203121172506) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227993))) (node (node (node (lf 122887) (lf 12080701492) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 17046683748) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 1153024868229808142) (lf 14698520779) (lf 14698520779)) (node (lf 679987) (lf 127554086993952) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 981902375571374166) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 1022401787874983958) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698569875) (lf 1153025968144105492) (lf 14698569875) (lf 14698569875)) (node (lf 114852565098911132447113276) (lf 1044942877501194288) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155865) (lf 9297996778346138517550) (lf 5973155865) (lf 5973155865)) (node (lf 135802505322663) (lf 15571116124) (lf 135802505322663) (lf 135802505322663)) (node (lf 68725987057741) (lf 828744800982728726) (lf 68725987057741) (lf 68725987057741)) (node (lf 3440941) (lf 1044943978355015748) (lf 3440941) (lf 3440941))) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 140746884366348) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 1153035864151556122) (lf 909421) (lf 909421)) (lf 3440993))) (node (node (node (lf 1253511) (lf 100064618741814) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 1135019264605814860) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323589) (lf 140753058775054) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 1153024869706203172) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1144037459715145824) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1022407286104293408) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 6493947550754970746902) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619886) (lf 1044938479991488568) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12550627467) (lf 981880383795314734) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 666609716973174796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051153) (lf 1153025968278323222) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227961) (lf 114355518275664) (lf 3227961) (lf 3227961))) (node (node (lf 810740302977712260) (lf 117660227125306) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1144019321196298414) (lf 7010438366023221690382) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1958115) (lf 747685505248051232) (lf 1958115) (lf 1958115)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 13691125836) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 7010483402019495477262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484301) (lf 7231970441589584003104) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 1089636) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1022413881831981068) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855843971214) (lf 6936696429023057936404) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986798679) (lf 1044943976341749798) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243022086067363844) (lf 117659287601196) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 134702322458773) (lf 1022420481317765168) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 1044923084546768918) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293449) (lf 140753059119160) (lf 3293449) (lf 3293449))) (node (node (lf 2214813711) (lf 119858847760436) (lf 2214813711) (lf 2214813711)) (node (lf 103916399583387) (lf 1044925282898968588) (lf 103916399583387) (lf 103916399583387)) (node (lf 140752589553824) (lf 720660609083113498) (lf 140752589553824) (lf 140752589553824)) (lf 3342663))) (node (node (node (lf 1335443) (lf 11543814188) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 14630715482) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 7010555459613533536270) (lf 14564270279) (lf 14564270279)) (node (lf 1657386792662171728) (lf 1044943975939096608) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13758505101) (lf 17046683655) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 1022399588717477908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 7969786154746709934100) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 7305757426680649449520) (lf 1007707) (lf 1007707))) (node (node (lf 963870386017198214) (lf 9371756733043346669614) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 124807321206846) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 7674638250666331865110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 140750105575484) (lf 3211543) (lf 3211543))) (node (node (lf 6375530511) (lf 9298140896832749518900) (lf 6375530511) (lf 6375530511)) (node (lf 1423205656064065580) (lf 846753702068322316) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 135805324288199) (lf 828747000005984282) (lf 135805324288199) (lf 135805324288199)) (lf 3391835))) (node (node (node (lf 1171591) (lf 1008905281503756340) (lf 1171591) (lf 1171591)) (node (lf 33538393350181) (lf 139653412798566) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 1153029266276384782) (lf 1663115) (lf 1663115)) (node (lf 2007267) (lf 140753058922528) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 1135024762768031830) (lf 3288604689) (lf 3288604689)) (node (lf 97318457376912) (lf 1022420479572934678) (lf 97318457376912) (lf 97318457376912)) (node (lf 16443449541) (lf 7969930269934786052116) (lf 16443449541) (lf 16443449541)) (node (lf 1153060609606910140) (lf 936845485825196080) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14563877015) (lf 119858445107246) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925158) (lf 17181925470) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 7010609507207108591638) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 140750642462788) (lf 3211569) (lf 3211569))) (node (node (lf 8338730055520019054755) (lf 12214730806) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341807) (lf 5903624714399380570126) (lf 4228341807) (lf 4228341807)) (node (lf 909411) (lf 127553684357146) (lf 909411) (lf 909411)) (lf 3375461))) (node (node (node (lf 1253509) (lf 12483354682) (lf 1253509) (lf 1253509)) (node (lf 130304812916909) (lf 1008923970986836054) (lf 130304812916909) (lf 130304812916909)) (node (lf 1062963875027697860) (lf 6789077440436839301140) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121131109) (lf 1044949473765752868) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812111379) (lf 138547391594608) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1022420480244023328) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7231817313704694988822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1148555360443678910) (lf 1153025970560024632) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805797013) (lf 1035923578652753966) (lf 10805797013) (lf 10805797013)) (node (lf 833265998702641304) (lf 6936651388628737638412) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332689952801) (lf 1044949472826228758) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 140751447769168) (lf 3440955) (lf 3440955))) (node (node (lf 88858040197222780681601030) (lf 126456320278586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 1044917586451677198) (lf 1597507) (lf 1597507)) (node (lf 1859787) (lf 7010555469509138186272) (lf 1859787) (lf 1859787)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 119861129461846) (lf 3825541157) (lf 3825541157)) (node (lf 15503777987) (lf 720654012013346830) (lf 15503777987) (lf 15503777987)) (node (lf 7584211047) (lf 846764697184600096) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 15436144742) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 127552744873996) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 720657310548230164) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114783959) (lf 127554489647142) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 11543642156) (lf 12147925139) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 127558583975984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 7231862349700968775702) (lf 15101272279) (lf 15101272279)) (node (lf 3260685) (lf 1153029269363392572) (lf 3260685) (lf 3260685))) (node (node (lf 4228128791) (lf 12080513076) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150620029098) (lf 7231916387398939181068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892579) (lf 1044925283838492698) (lf 1892579) (lf 1892579)) (lf 3293521))) (node (node (node (lf 106501) (lf 94566926450732) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 126458870415456) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 1044931880103051278) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 936836689732173856) (lf 958563) (lf 958563))) (node (node (lf 9961448974183116652550) (lf 981896878013235276) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 1022408384810631188) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761491) (lf 1153018271562596372) (lf 1761491) (lf 1761491)) (node (lf 2056411) (lf 846773493277622320) (lf 2056411) (lf 2056411))) (node (node (lf 2214797335) (lf 819750797209681966) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 124807858061382) (lf 105015777091735) (lf 105015777091735)) (node (lf 137453652033738) (lf 1044931880639922198) (lf 137453652033738) (lf 137453652033738)) (node (lf 3277089) (lf 1044949475510583358) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455625232) (lf 1035926877858742324) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685107373) (lf 1044942875085275148) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394278) (lf 1153024869035114522) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539291))) (node (node (node (lf 204817) (lf 1144013269854748677) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 16912449656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 1153035863346249742) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023651) (lf 792723700679311396) (lf 2023651) (lf 2023651))) (node (node (lf 10805715087) (lf 119855827943514) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 1022435872735952918) (lf 3959857203) (lf 3959857203)) (node (lf 134154915823812) (lf 972858889681436692) (lf 134154915823812) (lf 134154915823812)) (node (lf 14093884496544902529086) (lf 972874282844225584) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 11677859886) (lf 12416458905) (lf 12416458905)) (node (lf 9076653868811560468630) (lf 6493893502061884063756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338135) (lf 7969840199041750106134) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 108857960136774) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 918834387595395126) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1044916486940033038) (lf 69823216672815) (lf 69823216672815)) (node (lf 811051) (lf 6789140497428692369440) (lf 811051) (lf 811051)) (lf 3539301))) (node (node (node (lf 1384593) (lf 13690830855) (lf 1384593) (lf 1384593)) (node (lf 130303739076749) (lf 9371954915616207143002) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1044917586854330388) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7852564533) (lf 6936768496512700645414) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 6641611587432091074604) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 1022435873407041568) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1044919786011836438) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304291885280) (lf 1044942878038065208) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12684845205) (lf 1144009971320258606) (lf 12684845205) (lf 12684845205)) (node (lf 101717040758936) (lf 6789095450437302304780) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332287299617) (lf 82469681070102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195197) (lf 140751984623704) (lf 3195197) (lf 3195197))) (node (node (lf 100616656707747) (lf 139650460008506) (lf 100616656707747) (lf 100616656707747)) (node (lf 13624713411) (lf 6125012664882062114830) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 7969786161343779700768) (lf 1663147) (lf 1663147)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 14362214486) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 738668410522861582) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 7674701306558673305632) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1089656) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 1022401787338113038) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 7674584206371291693076) (lf 14027432137) (lf 14027432137)) (node (lf 16577650871) (lf 6936804530807277813808) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 8043699245025388494892) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 1022431476971077688) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101272265) (lf 7305658333195195957270) (lf 15101272265) (lf 15101272265)) (node (lf 3211535) (lf 936852082894962748) (lf 3211535) (lf 3211535))) (node (node (lf 6375858209) (lf 8043699249423435006004) (lf 6375858209) (lf 6375858209)) (node (lf 9224227823600260169882) (lf 1044931879968833548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604257418382426148) (lf 7010555466210603302938) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424599))) (node (node (node (lf 1155205) (lf 11678048302) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 139653010145376) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 828740403070435342) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 972865486751203360) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1035940073407561804) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1022431474555158548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 7674692292762348781588) (lf 14698602707) (lf 14698602707)) (node (lf 14020088513050675347548) (lf 1153025970023153712) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825410069) (lf 8264979110216524578862) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 127558584238160) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 7231952421693516349462) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309861) (lf 140750239793214) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 8043618185729653817398) (lf 1335331) (lf 1335331)) (node (lf 139100905971885) (lf 1044953870201716748) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108541313192) (lf 882790195668746266) (lf 128108541313192) (lf 128108541313192)) (lf 3342685))) (node (node (node (lf 598041) (lf 12214919222) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 9298140910026889052236) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 127552879034382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056403) (lf 828752497698340900) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 1135026961925505114) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1022431474957811738) (lf 12148170915) (lf 12148170915)) (node (lf 134154513055892) (lf 127553281703956) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304358953199) (lf 140749300269104) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6107389979) (lf 963865984480493614) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136297) (lf 5903624713299868942348) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523604059) (lf 1153024868766679062) (lf 8523604059) (lf 8523604059)) (node (lf 3424567) (lf 972891874896052304) (lf 3424567) (lf 3424567))) (node (node (lf 99517413499043) (lf 9371954895824997842998) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551866551) (lf 6124994650483552600078) (lf 140200551866551) (lf 140200551866551)) (node (lf 1941731) (lf 738678306127511584) (lf 1941731) (lf 1941731)) (lf 3457383))) (node (node (node (lf 1646761) (lf 14362001415) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 123152819322976) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027382927) (lf 7674539170375017906196) (lf 14027382927) (lf 14027382927)) (node (lf 2023543) (lf 7674674288259443916838) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 9297942734051098345516) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1022413883442593828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 6493974572352735019030) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293443) (lf 936849883871707192) (lf 3293443) (lf 3293443))) (node (node (lf 12684894349) (lf 1135002771931463726) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 7674566187574735667212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738332016672) (lf 140753058840598) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195205) (lf 15570026588) (lf 3195205) (lf 3195205))) (node (node (lf 127005875298467) (lf 9298140900131284402234) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 7231817309306648477710) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389533805) (lf 1153018272367902752) (lf 8389533805) (lf 8389533805)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 8486322024707362447494) (lf 123158993305676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 918844288368394372) (lf 6493974567954688507918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693613) (lf 1044936279357587488) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812062219) (lf 15033475168) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 1022401787203895308) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362766901390) (lf 6125039689778361270292) (lf 114362766901390) (lf 114362766901390)) (node (lf 8523800679) (lf 7674701309857208188966) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 102266124582956) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447589) (lf 1022425978204897318) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 7674566193072293806102) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 140749837140024) (lf 3211529) (lf 3211529))) (node (node (lf 103364428988556) (lf 8043618184630142189620) (lf 103364428988556) (lf 103364428988556)) (node (lf 105016045559979) (lf 7231862344203410636812) (lf 105016045559979) (lf 105016045559979)) (node (lf 140752589619408) (lf 7231844337501482516506) (lf 140752589619408) (lf 140752589619408)) (lf 3211591))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 14630551642) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1153012773601722382) (lf 5973352521) (lf 5973352521)) (node (lf 2089199) (lf 882793494203629600) (lf 2089199) (lf 2089199))) (node (node (lf 13758472331) (lf 16912539772) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 1022431474152505358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 7231916391796985692180) (lf 123709085556937) (lf 123709085556937)) (node (lf 13872496543863466033208) (lf 1153022671488221232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 819738705199775878) (lf 98967723868206) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34638307680279) (lf 127558584074300) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 6936768487716607623190) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293461) (lf 1044953873422942268) (lf 3293461) (lf 3293461))) (node (node (lf 6375563279) (lf 9371909858729212428340) (lf 6375563279) (lf 6375563279)) (node (lf 68723570810925) (lf 828739303558807564) (lf 68723570810925) (lf 68723570810925)) (node (lf 108203214782563297027211302) (lf 1044931880908357658) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145))) (node (node (node (lf 188423) (lf 918833288956182580) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 15435956326) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 855762000834707470) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 140748226527264) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 117656670470230) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409704) (lf 1022405086409916438) (lf 97318457409704) (lf 97318457409704)) (node (lf 14564352197) (lf 7674728321559367811092) (lf 14564352197) (lf 14564352197)) (node (lf 141304224653501) (lf 1153029268558086192) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10268893333) (lf 9371783754641110941742) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322647) (lf 17180680284) (lf 135802505322647) (lf 135802505322647)) (node (lf 1567305453124927564) (lf 828744801116946454) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3457325) (lf 1044949475913236548) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 140753058758668) (lf 34638576148527) (lf 34638576148527)) (node (lf 893027) (lf 972862188216320026) (lf 893027) (lf 893027)) (lf 3473761))) (node (node (node (lf 1384583) (lf 1135007170581987382) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 1135019264605880396) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 5682272796012252938260) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 1044939578160955428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7674638256168252850316) (lf 8926396516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 1022408385615937568) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 6789095455934860443670) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 1153024871048380472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111115) (lf 9298140893534214635566) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 1044916486805815308) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051105) (lf 891795195900248086) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309881) (lf 127557308219472) (lf 3309881) (lf 3309881))) (node (node (lf 810742502000967812) (lf 119859250413626) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650796044470) (lf 7674521152677973508110) (lf 139650796044470) (lf 139650796044470)) (node (lf 2056431) (lf 1044926383752790048) (lf 2056431) (lf 2056431)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 13691191372) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504451858438) (lf 7231844330904412749838) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16980484269) (lf 7674692299359418548256) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624254603) (lf 819207) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1022418279878557708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855441318030) (lf 7231844334202947633172) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986798647) (lf 936839988267057190) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876947) (lf 119858310889516) (lf 10268876947) (lf 10268876947)) (node (lf 6936804533563976614036) (lf 1130506872374657072) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 1153009475603660822) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 1153025970828460092) (lf 3326217) (lf 3326217))) (node (node (lf 4228128795) (lf 123157382692916) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276715) (lf 1153011673955860492) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214162190496) (lf 1044923084815204378) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3457357))) (node (node (node (lf 1597587) (lf 11543085063) (lf 1597587) (lf 1597587)) (node (lf 3154485291) (lf 138553095848026) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 7674638246268285353998) (lf 15638012103) (lf 15638012103)) (node (lf 1657386792662171696) (lf 1153030366995988512) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 13758734477) (lf 17046757502) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 1022401787740766228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107619411) (lf 792714904452071444) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 7674692308155511570480) (lf 1007675) (lf 1007675))) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091763) (lf 140754334236734) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357895706) (lf 7969786155846221561878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 140750105591868) (lf 3277079) (lf 3277079))) (node (node (lf 6375858199) (lf 9371927873127721943092) (lf 6375858199) (lf 6375858199)) (node (lf 103916399665325) (lf 1153024868095590412) (lf 103916399665325) (lf 103916399665325)) (node (lf 135805324288167) (lf 828747000140202010) (lf 135805324288167) (lf 135805324288167)) (lf 3440987))) (node (node (node (lf 1237127) (lf 98964972896308) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 983152) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1153030365788028942) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 6789194542823244169252) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 1144031962157006934) (lf 5436088337) (lf 5436088337)) (node (lf 97318323159184) (lf 1130506870629826582) (lf 97318323159184) (lf 97318323159184)) (node (lf 14564237461) (lf 936830092662407188) (lf 14564237461) (lf 14564237461)) (node (lf 1139548161054703804) (lf 1044949474571059248) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10805780629) (lf 123156980039726) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925142) (lf 17181769955) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 7231970436092025864214) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244337) (lf 140753059217476) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 12214796342) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 6493920524759159963662) (lf 69823216705583) (lf 69823216705583)) (node (lf 909387) (lf 140747823890458) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 1384581) (lf 918836587491065914) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 1035945569556414550) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 6936651393026784149524) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121131061) (lf 127554355445796) (lf 8121131061) (lf 8121131061))) (node (node (lf 5570207763) (lf 138546787581957) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 1022421579755667488) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038389123694614) (lf 7674539171474529533974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304359002337) (lf 7674728341350577111096) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10805797005) (lf 95665028628526) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857256) (lf 675616916227932172) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332555800657) (lf 1153035863883120662) (lf 53332555800657) (lf 53332555800657)) (node (lf 3473723) (lf 140753059315792) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 12483166266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 1153003977508569102) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 7231916398394055458848) (lf 1859755) (lf 1859755)) (lf 3482023)))) (node (node (node (node (lf 548899) (lf 3473789) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 123159664394326) (lf 3825606697) (lf 3825606697)) (node (lf 15503909063) (lf 1044923084009897998) (lf 15503909063) (lf 15503909063)) (node (lf 8523751535) (lf 1044938478380875808) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 1089648) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 127558583681036) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 1044923084412551188) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783927) (lf 140748629180454) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147957909) (lf 11543707692) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 138004279984176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384969) (lf 1044925283570057238) (lf 14564384969) (lf 14564384969)) (node (lf 3293453) (lf 1153030368875036732) (lf 3293453) (lf 3293453))) (node (node (lf 6375612439) (lf 12080578612) (lf 6375612439) (lf 6375612439)) (node (lf 9224227824150620029082) (lf 7674638245168773726220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859779) (lf 1044926383350136858) (lf 1859779) (lf 1859779)) (lf 3342673))) (node (node (node (lf 172037) (lf 11677319173) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 15033303136) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 1153018271159943182) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 1044949473497317408) (lf 958547) (lf 958547))) (node (node (lf 96216999387275) (lf 1008918475643289676) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688721) (lf 1022418280415428628) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794259) (lf 7674674278363839266836) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 1044938479454617648) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 102266258800686) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 127558584156230) (lf 135802505339063) (lf 135802505339063)) (node (lf 137453652033690) (lf 1153018271696814102) (lf 137453652033690) (lf 137453652033690)) (node (lf 3178789) (lf 1153035866567475262) (lf 3178789) (lf 3178789))) (node (node (lf 15100813465) (lf 9371981916323250487348) (lf 15100813465) (lf 15100813465)) (node (lf 139100906021037) (lf 1153029266142167052) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870067985174806694) (lf 855768597904474138) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195229))) (node (node (node (lf 335889) (lf 1144013270325116980) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 17046683768) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 972855591146553358) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 1044931881579446308) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 119855828041818) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 127558583762966) (lf 3959873587) (lf 3959873587)) (node (lf 118761350267028) (lf 1044953870738587668) (lf 118761350267028) (lf 118761350267028)) (node (lf 14093884496544902398014) (lf 1153040263674527792) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942553) (lf 11677925422) (lf 14563942553) (lf 14563942553)) (node (lf 1515577) (lf 7674485122781442850828) (lf 1515577) (lf 1515577)) (node (lf 8523620447) (lf 846759199492243478) (lf 8523620447) (lf 8523620447)) (node (lf 3424565) (lf 127556637147206) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 981884782378696758) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1153002877996924942) (lf 8523341879) (lf 8523341879)) (node (lf 614443) (lf 6936714450018637217824) (lf 614443) (lf 614443)) (lf 3359079))) (node (node (node (lf 1646737) (lf 13691314252) (lf 1646737) (lf 1646737)) (node (lf 130304812884109) (lf 1144034160576168026) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027415751) (lf 1153003977911222292) (lf 14027415751) (lf 14027415751)) (node (lf 2072821) (lf 1044931881713664038) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 124805307940896) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1153006177068728342) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304291885280) (lf 7969885253729721565240) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12684845197) (lf 9298194936729743179822) (lf 12684845197) (lf 12684845197)) (node (lf 101716906541208) (lf 6493974566855176880140) (lf 101716906541208) (lf 101716906541208)) (node (lf 12986944728738600517712) (lf 127553415905302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309885) (lf 127557845106776) (lf 3309885) (lf 3309885))) (node (node (lf 127005338443943) (lf 9298077849736501100602) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161600707) (lf 6493947546356924235790) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023323630321834) (lf 792721501521838112) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473779)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 14362280022) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1044925283033186318) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 855771896439357472) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887652990688889487364) (lf 1106040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105904807) (lf 1022405085873045518) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206733) (lf 1044925283435839508) (lf 15101206733) (lf 15101206733)) (node (lf 1144050110474928310) (lf 7674674293757002055728) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5838921751) (lf 8265060173910305767468) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 101161714303032) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272217) (lf 7674593214670058078230) (lf 15101272217) (lf 15101272217)) (node (lf 3178773) (lf 1044949475376365628) (lf 3178773) (lf 3178773))) (node (node (lf 1812127759) (lf 8265060178308352278580) (lf 1812127759) (lf 1812127759)) (node (lf 1548349) (lf 1153018271025725452) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7231916395095520575514) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490135))) (node (node (node (lf 1220741) (lf 12080021509) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 917604) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 1044936278149627918) (lf 6107537483) (lf 6107537483)) (node (lf 974899) (lf 1044953871543894048) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 112159112495180) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 124804502618132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1044938477575569428) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 7674728336952530599984) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 837765194913890350) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841255) (lf 138004280246352) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332555817037) (lf 7305739397988488773654) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162407) (lf 127556100276286) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 8264979114614571089974) (lf 2617548835) (lf 2617548835)) (node (lf 16980091061) (lf 127552744816652) (lf 16980091061) (lf 16980091061)) (node (lf 128108541313192) (lf 891797394923503642) (lf 128108541313192) (lf 128108541313192)) (lf 3318163))) (node (node (node (lf 598057) (lf 918834388467810358) (lf 598057) (lf 598057)) (node (lf 103915460059301) (lf 9371927886321861476428) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724082885) (lf 140747018567694) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056371) (lf 1044936279626022948) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 1144034161180262490) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 124804905271322) (lf 12148170899) (lf 12148170899)) (node (lf 134154915709076) (lf 140747421237268) (lf 134154915709076) (lf 134154915709076)) (node (lf 141304358953151) (lf 127555160752176) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50031738707987) (lf 963865985285799982) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 6051198665889813790732) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523604055) (lf 7674701301061115166742) (lf 8523604055) (lf 8523604055)) (node (lf 3473719) (lf 972891875030270032) (lf 3473719) (lf 3473719))) (node (node (lf 99517413531813) (lf 9371981917422762115126) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 6493929531958414721038) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056429) (lf 1044925284241145888) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 7379454317793767374980) (lf 14362402902) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 9372081019704308629600) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730767) (lf 693635712783958036) (lf 16040730767) (lf 16040730767)) (node (lf 8523817079) (lf 1044936279760240678) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 9371729710346070769708) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1022418281489170468) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 6789122477532624715798) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3416479) (lf 1044949475107930168) (lf 3416479) (lf 3416479))) (node (node (lf 12684796045) (lf 9372080992216517935150) (lf 12684796045) (lf 12684796045)) (node (lf 94905178124558541550600218) (lf 720652912367501324) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345441489) (lf 6493974574551758274586) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227973) (lf 17180639324) (lf 3227973) (lf 3227973))) (node (node (lf 127005875364007) (lf 9371954898024021098554) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 7674539167076483022862) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584194637) (lf 6936804522011184791584) (lf 7584194637) (lf 7584194637)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 13691027532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 6789122473134578204686) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1153022670414479392) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 15033171975) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1022405085738827788) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071971074081079438) (lf 6493974571253223391252) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523800663) (lf 1044939578295173158) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 8043618180232095678508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1022431475763118118) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769431) (lf 720658409925640214) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 127555697623096) (lf 3227913) (lf 3227913))) (node (node (lf 103364831641740) (lf 112162266251316) (lf 103364831641740) (lf 103364831641740)) (node (lf 105016045559963) (lf 7674584201973245181964) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709555343520) (lf 7674566195271317061658) (lf 123709555343520) (lf 123709555343520)) (lf 3227975))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 126458467762266) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 6789194530728616263694) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 1044942876427452448) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835723) (lf 17046683653) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 124804099964942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556881) (lf 7305703368091958116372) (lf 123709085556881) (lf 123709085556881)) (node (lf 1024123) (lf 7010609521500759752752) (lf 1024123) (lf 1024123))) (node (node (lf 963853893275631750) (lf 810743597149618222) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 140754334220348) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7010555464011580047382) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 1153040264479834172) (lf 3326229) (lf 3326229))) (node (node (lf 6375858203) (lf 8265123228703135580212) (lf 6375858203) (lf 6375858203)) (node (lf 1423171021246464044) (lf 1044936278015410188) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 131407277777095) (lf 1153018271965249562) (lf 131407277777095) (lf 131407277777095)) (lf 3342681))) (node (node (node (lf 319495) (lf 963869285229969460) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 15436021862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663171) (lf 1153025967741452302) (lf 1663171) (lf 1663171)) (node (lf 2023669) (lf 127554087010336) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 117656670568534) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 1022413882503069718) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564352149) (lf 882786897133862932) (lf 14564352149) (lf 14564352149)) (node (lf 1153060609606975724) (lf 1153030368069730352) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805780631) (lf 112161863598126) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 15571116126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1567320846489067610) (lf 1044936278686498838) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3522861) (lf 1153035866970128452) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 12214632502) (lf 12013854883) (lf 12013854883)) (node (lf 4228341815) (lf 5534689832924518449166) (lf 4228341815) (lf 4228341815)) (node (lf 893003) (lf 1044953871141240858) (lf 893003) (lf 893003)) (lf 3490145))) (node (node (node (lf 1646727) (lf 12483338298) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 981902374027870294) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 5903633724897170210836) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 1044942876695887908) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 8926462052) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 1022413883174158368) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 6936669408524805292054) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061709118619838) (lf 7674701319752812838968) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14698373275) (lf 9371927869829187059758) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974313) (lf 5903633720499123699724) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690018385) (lf 1044943975268007958) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 140751447752784) (lf 3359035) (lf 3359035))) (node (node (lf 810742502202318980) (lf 123157785346106) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 139650796044462) (lf 675618015605342222) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958091) (lf 6789194540624220913696) (lf 1958091) (lf 1958091)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 138552156323916) (lf 3825541159) (lf 3825541159)) (node (lf 14430052551) (lf 7674566188674247294990) (lf 14430052551) (lf 14430052551)) (node (lf 15906480301) (lf 7969840204539308245024) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403045515) (lf 1106020) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 1022425976460066828) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 7674566191972782178324) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 1044949473899970598) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 123156845821996) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 1022431476434206768) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 6789140491931134230550) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 882808887366418492) (lf 3195149) (lf 3195149))) (node (node (lf 6375612443) (lf 12080414772) (lf 6375612443) (lf 6375612443)) (node (lf 105015911276699) (lf 1044926382410612748) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 1153009475872096282) (lf 827491) (lf 827491)) (lf 3211601))) (node (node (node (lf 1597603) (lf 11543830572) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 139652607492186) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 792711605917188110) (lf 14027399365) (lf 14027399365)) (node (lf 1657386792527724592) (lf 7969930276531855818784) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7527046280383705464964) (lf 963882479369502796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 1022405086275698708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107586627) (lf 792714904586289172) (lf 6107586627) (lf 6107586627)) (node (lf 2072827) (lf 7969840213335401267248) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 8043600166933097791534) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 127558584139844) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 792716003963699222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211553) (lf 140753059151932) (lf 3211553) (lf 3211553))) (node (node (lf 6375858191) (lf 1008905280094470196) (lf 6375858191) (lf 6375858191)) (node (lf 12685107381) (lf 1044939576550342668) (lf 12685107381) (lf 12685107381)) (node (lf 128108608413863) (lf 1044936278954934298) (lf 128108608413863) (lf 128108608413863)) (lf 3473755))) (node (node (node (lf 1368199) (lf 98964972961844) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 16912449648) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 936826794127523854) (lf 14698504331) (lf 14698504331)) (node (lf 2007219) (lf 6936768495413189017636) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 1008926172358901850) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1022425977131155478) (lf 1466419) (lf 1466419)) (node (lf 16443449493) (lf 1044949472692011028) (lf 16443449493) (lf 16443449493)) (node (lf 2089087) (lf 1153035865627951152) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 11677761582) (lf 12416393365) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 17181925608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338139) (lf 7305757412386998288406) (lf 6510338139) (lf 6510338139)) (node (lf 3260721) (lf 1044949476047454278) (lf 3260721) (lf 3260721))) (node (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 7674512145478718750734) (lf 8523341883) (lf 8523341883)) (node (lf 909355) (lf 140753058873370) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 1646725) (lf 963872583764852794) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 1144031961552912470) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 7674521155976508391444) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389566565) (lf 140748494979108) (lf 8389566565) (lf 8389566565))) (node (node (lf 10134659219) (lf 138547391594616) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1022425977802244128) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 693636812161368086) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304291885280) (lf 882806688208945208) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12684894363) (lf 95665565499438) (lf 12684894363) (lf 12684894363)) (node (lf 101717040857240) (lf 1044917586317459468) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800609) (lf 972859989193064470) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506491) (lf 118753564786776) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 12483231802) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5570601027) (lf 5903651735997144842254) (lf 5570601027) (lf 5570601027)) (node (lf 2056395) (lf 7305703374689027883040) (lf 2056395) (lf 2056395)) (lf 3359091)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 14362116182) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1153009475066789902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 1153024869437767712) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 917511) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 1022398488803180558) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192777) (lf 1153009475469443092) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 127554489663526) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253525) (lf 138550008840236) (lf 1253525) (lf 1253525)) (node (lf 9002857885867424645268) (lf 140754334122032) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 6936723451720333836310) (lf 14564384921) (lf 14564384921)) (node (lf 3326221) (lf 7969930291925018607676) (lf 3326221) (lf 3326221))) (node (node (lf 4228128783) (lf 138550545711156) (lf 4228128783) (lf 4228128783)) (node (lf 9224227824150619963546) (lf 792710506405560332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859747) (lf 6789194537325686030362) (lf 1859747) (lf 1859747)) (lf 3359063))) (node (node (node (lf 303109) (lf 11678031918) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 15033368672) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 7674674275065304383502) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 1153035864554209312) (lf 958515) (lf 958515))) (node (node (lf 11745222795) (lf 1008918475777507404) (lf 11745222795) (lf 11745222795)) (node (lf 62125695672361) (lf 1022420479438716948) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 828743701605318676) (lf 1728707) (lf 1728707)) (node (lf 2072701) (lf 1153024870511509552) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 7896044228741662457902) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 124808529150032) (lf 101717107859607) (lf 101717107859607)) (node (lf 137453651968154) (lf 6936804516513626652694) (lf 137453651968154) (lf 137453651968154)) (node (lf 3195173) (lf 972881979425620030) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 1135006070466281524) (lf 15100813457) (lf 15100813457)) (node (lf 16980091067) (lf 1044949472155140108) (lf 16980091067) (lf 16980091067)) (node (lf 15638249672) (lf 1044939577489866778) (lf 15638249672) (lf 15638249672)) (lf 3244381))) (node (node (node (lf 598033) (lf 12214902838) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 139654889193596) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 1153040261392826382) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023603) (lf 1153018272636338212) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 119855693889626) (lf 14026940559) (lf 14026940559)) (node (lf 12282405043) (lf 1022413882771505178) (lf 12282405043) (lf 12282405043)) (node (lf 134154915823764) (lf 1153040261795479572) (lf 134154915823764) (lf 134154915823764)) (node (lf 14093884496544365527102) (lf 96763332231216) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139161) (lf 138550143057966) (lf 14564139161) (lf 14564139161)) (node (lf 31339772813337) (lf 1044913188270882828) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 846759199626461206) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 140750776680518) (lf 3473717) (lf 3473717))) (node (node (lf 95119098552483) (lf 9298140897932261146678) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 5682272792713718054926) (lf 8523341871) (lf 8523341871)) (node (lf 109412288176133264657432618) (lf 7231862355198526914592) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408231))) (node (node (node (lf 1384601) (lf 14362001413) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 1135026961187274842) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027415695) (lf 5903651739295679725588) (lf 14027415695) (lf 14027415695)) (node (lf 16980549813) (lf 1153018272770555942) (lf 16980549813) (lf 16980549813))) (node (node (lf 10403111059) (lf 8043564137036567134252) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 127558583844896) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 6051252714582900473878) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249059040) (lf 891813887597920312) (lf 17249059040) (lf 17249059040))) (node (node (lf 10805747853) (lf 1135002771931398190) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 6789122472035066576908) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 127553415921686) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 140751984640088) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8265123232001670463546) (lf 127005875314855) (lf 127005875314855)) (node (lf 8338874188302428700867) (lf 6789095451536813932558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 792721501656055840) (lf 1941613) (lf 1941613)) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 138552827412566) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1153011674090078222) (lf 5973286983) (lf 5973286983)) (node (lf 17114718439) (lf 1044939577892519968) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 16912449541) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 1022407284896333838) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 1044926382947483668) (lf 14027432081) (lf 14027432081)) (node (lf 66528305946681) (lf 828759094633889840) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84023517546404981246148614) (lf 9298077842039919706156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 127558584041528) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 747680007824130070) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195157) (lf 1153035866433257532) (lf 3195157) (lf 3195157))) (node (node (lf 4228079639) (lf 9298077846437966217268) (lf 4228079639) (lf 4228079639)) (node (lf 33539064504365) (lf 7231952416195958210572) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 7674638252865355120666) (lf 1892455) (lf 1892455)) (lf 3178841))) (node (node (node (lf 1351813) (lf 12080685108) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 983140) (lf 12550791339) (lf 12550791339)) (node (lf 1679563) (lf 1153022669206519822) (lf 1679563) (lf 1679563)) (node (lf 811091) (lf 1153040262600785952) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 1135019265209892940) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526761) (lf 127558583746580) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 1153024868632461332) (lf 14430134419) (lf 14430134419)) (node (lf 14020088513050675216444) (lf 882802290162434096) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825475609) (lf 837765195719196718) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841239) (lf 127558584303704) (lf 105015642841239) (lf 105015642841239)) (node (lf 68725987057755) (lf 7674674279463350894614) (lf 68725987057755) (lf 68725987057755)) (node (lf 3227943) (lf 140750239809598) (lf 3227943) (lf 3227943))) (node (node (lf 11208532131) (lf 112162400469046) (lf 11208532131) (lf 11208532131)) (node (lf 16980091053) (lf 140746884349964) (lf 16980091053) (lf 16980091053)) (node (lf 128108541313192) (lf 936833391197290522) (lf 128108541313192) (lf 128108541313192)) (lf 3375457))) (node (node (node (lf 79791760605869320014184452) (lf 963870384741597238) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 9371954907919625748556) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 127552879050766) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 7674692301558441803812) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1035951068523839584) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 124804905287706) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 140753058824212) (lf 1761367) (lf 1761367)) (node (lf 141304358887615) (lf 140749300285488) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550627475) (lf 9298122879135705120814) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 6493920523659648335884) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 855766398881218582) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 1044953874765119568) (lf 3178809) (lf 3178809))) (node (node (lf 6641602578041397330052) (lf 1135007169977974838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551833775) (lf 6789077437138304417806) (lf 140200551833775) (lf 140200551833775)) (node (lf 1941707) (lf 7231871362397781671968) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 1138699) (lf 14630821978) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1144052852273938552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1044919785877618708) (lf 13624729743) (lf 13624729743)) (node (lf 8121147495) (lf 1153022670817132582) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 98967589650476) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 1022420480512458788) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 6936696430122569564182) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 972878680890736696) (lf 3514795) (lf 3514795))) (node (node (lf 87971266199692) (lf 100067638165556) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178115550791936065562) (lf 720652912501719052) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622460577) (lf 6789122479731647971354) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260741) (lf 17181769820) (lf 3260741) (lf 3260741))) (node (node (lf 6715398561535624495238) (lf 1144016568390123578) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490495683) (lf 693632414249074702) (lf 13490495683) (lf 13490495683)) (node (lf 7584194605) (lf 7231952427191074488352) (lf 7584194605) (lf 7584194605)) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 126457528238156) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 6936696425724523053070) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389500973) (lf 7010609512704666730528) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 15033491552) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 1022407284762116108) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855844003982) (lf 6789122476433113088020) (lf 130855844003982) (lf 130855844003982)) (node (lf 8523800631) (lf 882796792738512934) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243022085866012676) (lf 112161729380396) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 134702591025317) (lf 127558583894054) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882121) (lf 720658410059857942) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 140749837156408) (lf 3260681) (lf 3260681))) (node (node (lf 2214813719) (lf 117659824472116) (lf 2214813719) (lf 2214813719)) (node (lf 103916399648923) (lf 738667311011233804) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589619360) (lf 720660608948895770) (lf 140752589619360) (lf 140752589619360)) (lf 3260743))) (node (node (node (lf 1597579) (lf 11543085061) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 14630649946) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 6936768483318561112078) (lf 14027399367) (lf 14027399367)) (node (lf 1958063) (lf 1153029267484344352) (lf 1958063) (lf 1958063))) (node (node (lf 11611021453) (lf 17046741118) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 127558583697422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229187940496) (lf 7674638249566820237332) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1040507) (lf 7231970450385677025328) (lf 1040507) (lf 1040507))) (node (node (lf 7896026202252887867526) (lf 9297969756748374245422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 1022431477373730878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 7231916392896497319958) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 103360401997884) (lf 3162391) (lf 3162391))) (node (node (lf 4228046863) (lf 981883682330198068) (lf 4228046863) (lf 4228046863)) (node (lf 1423205656064114740) (lf 7674692288364302270476) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 131407277777063) (lf 7231952423892539605018) (lf 131407277777063) (lf 131407277777063)) (lf 3359067))) (node (node (node (lf 581639) (lf 981883683739484212) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (node (lf 1794251) (lf 1044942875219492878) (lf 1794251) (lf 1794251)) (node (lf 2056437) (lf 140748226543648) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 117656670634070) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1022418280549646358) (lf 97318457409680) (lf 97318457409680)) (node (lf 14161584277) (lf 1044943975133790228) (lf 14161584277) (lf 14161584277)) (node (lf 1153060609606975676) (lf 936845485690978352) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416393367) (lf 117659421818926) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 17180680286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067596) (lf 1153022669743390742) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3359023) (lf 140750642446404) (lf 3359023) (lf 3359023))) (node (node (lf 12013887651) (lf 126456051843126) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705591) (lf 5682263785514463297550) (lf 69823216705591) (lf 69823216705591)) (node (lf 892971) (lf 84668704325658) (lf 892971) (lf 892971)) (lf 3514795))) (node (node (node (lf 1187973) (lf 12482723847) (lf 1187973) (lf 1187973)) (node (lf 103915728511117) (lf 9371927891819419615318) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 6493929535256949604372) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389599349) (lf 1044943976207532068) (lf 8389599349) (lf 8389599349))) (node (node (lf 1543675923) (lf 138547391594596) (lf 1543675923) (lf 1543675923)) (node (lf 6863008549520194945170) (lf 1022418281220735008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 7010456384819777716246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153061709118554302) (lf 1044939579503132728) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 981886983751221386) (lf 9371954891426951331886) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974297) (lf 6493929530858903093260) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 936831192174034966) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391803) (lf 127557308235856) (lf 3391803) (lf 3391803))) (node (node (lf 56628540203047) (lf 12483067962) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796011694) (lf 675618015739559950) (lf 139650796011694) (lf 139650796011694)) (node (lf 1958059) (lf 6936768493214165762080) (lf 1958059) (lf 1958059)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 139651667968076) (lf 3288670245) (lf 3288670245)) (node (lf 14430036163) (lf 720654011879129102) (lf 14430036163) (lf 14430036163)) (node (lf 138554371571884) (lf 846764697050382368) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 11476787339) (lf 15436128358) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 1022431474018287628) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418185) (lf 7969714097152671875092) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114783975) (lf 1044953871946547238) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220755) (lf 11543543852) (lf 1220755) (lf 1220755)) (node (lf 9002857885867424759956) (lf 124806381682736) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438467608) (lf 6936714444521079078934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244301) (lf 1044942878306500668) (lf 3244301) (lf 3244301))) (node (node (lf 2214780943) (lf 126455917625396) (lf 2214780943) (lf 2214780943)) (node (lf 105015911211163) (lf 6936768482219049484300) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 738675007592628250) (lf 843875) (lf 843875)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 94566926385196) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 15033204832) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 792711606051405838) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 936836689597956128) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 981896877879017548) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1022407285298987028) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 1044931880505704468) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 846773493143404592) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 8264961095818015064110) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 1022431477910601798) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 792716004097916950) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244321) (lf 1153029269497610302) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 98963563511860) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1153025967607234572) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076870068535266394310) (lf 1153022670011826202) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490139))) (node (node (node (lf 1630343) (lf 1135006071070359604) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 17046683760) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1044949472289357838) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 7674638258362913259556) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 119855693725786) (lf 9731956877) (lf 9731956877)) (node (lf 3691421747) (lf 1022431474689376278) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 1153035863748902932) (lf 16443285653) (lf 16443285653)) (node (lf 14093884496544902529118) (lf 972874282710007856) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877013) (lf 126455514972206) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651826838) (lf 5903597691702104670220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 7674692293861860409366) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 1044953874094030918) (lf 3309873) (lf 3309873))) (node (node (lf 55528894341157) (lf 139650191573046) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 666610816484802574) (lf 4228309039) (lf 4228309039)) (node (lf 811083) (lf 6493992592248802672672) (lf 811083) (lf 811083)) (lf 3457381))) (node (node (node (lf 1253521) (lf 102263507845178) (lf 1253521) (lf 1253521)) (node (lf 130304812884133) (lf 9298167939321234718810) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062962225558880396) (lf 675621314274443284) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 140753058955300) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 138546787581959) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1022431475360464928) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 693636812295585814) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249059068) (lf 882806688343162936) (lf 17249059068) (lf 17249059068))) (node (node (lf 10403094669) (lf 1135002771931299886) (lf 10403094669) (lf 10403094669)) (node (lf 833265998702641304) (lf 6493947545257412608012) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555735073) (lf 1044953870872805398) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522875) (lf 127557845090392) (lf 3522875) (lf 3522875))) (node (node (lf 88859811120685952419553286) (lf 138550948364346) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13356277955) (lf 6051225688587089690638) (lf 13356277955) (lf 13356277955)) (node (lf 2056363) (lf 7674638256163890004000) (lf 2056363) (lf 2056363)) (lf 3391859)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 126458199326806) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 7674584203072756809742) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 7231979448788838760480) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 1106032) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 1022399588314824718) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632368042000) (lf 6493992585651732906004) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 140753058971686) (lf 16577781943) (lf 16577781943))) (node (node (lf 1482901) (lf 139649520484396) (lf 1482901) (lf 1482901)) (node (lf 1499191) (lf 1022420481854636088) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 7010510428015306260502) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162383) (lf 936852082760745020) (lf 3162383) (lf 3162383))) (node (node (lf 6375612431) (lf 139650057355316) (lf 6375612431) (lf 6375612431)) (node (lf 9224218816401005428890) (lf 792710506539778060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382426180) (lf 6936768489915630878746) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3408215))) (node (node (node (lf 565253) (lf 11677319175) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 138553498501216) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 828740402936217614) (lf 15638143177) (lf 15638143177)) (node (lf 974947) (lf 972865486616985632) (lf 974947) (lf 974947))) (node (node (lf 783705509597364358) (lf 112159112331340) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695672337) (lf 1022425976996937748) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 1044936278552281108) (lf 1728659) (lf 1728659)) (node (lf 68727329235005) (lf 855780692532379696) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797333) (lf 8043618181331607306286) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669479) (lf 124808529166416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126020317460381850) (lf 7010591492808599076886) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260709) (lf 127556100259902) (lf 3260709) (lf 3260709))) (node (node (lf 123156108083344) (lf 102266795671606) (lf 123156108083344) (lf 123156108083344)) (node (lf 12685058221) (lf 1153035863212032012) (lf 12685058221) (lf 12685058221)) (node (lf 15638249640) (lf 1153025968546758682) (lf 15638249640) (lf 15638249640)) (lf 3277149))) (node (node (node (lf 335897) (lf 12214255623) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 981896877006602316) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458639373) (lf 78071634558990) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056419) (lf 828752497564123172) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 119855828107354) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1022425977399590938) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070428668052) (lf 127553281687572) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 115457101795695841518534718) (lf 127555160735792) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 139649654702126) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 1152999579327774732) (lf 66524279136309) (lf 66524279136309)) (node (lf 6376087639) (lf 1044938477709787158) (lf 6376087639) (lf 6376087639)) (node (lf 3408183) (lf 140753059233862) (lf 3408183) (lf 3408183))) (node (node (lf 99517145063587) (lf 9298167919530025418806) (lf 99517145063587) (lf 99517145063587)) (node (lf 105015911309487) (lf 5903633721598635327502) (lf 105015911309487) (lf 105015911309487)) (node (lf 1958125) (lf 7674584212968361459744) (lf 1958125) (lf 1958125)) (lf 3424615))) (node (node (node (lf 1646745) (lf 14362386518) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 9372081016405773746266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730823) (lf 6493947549655459119124) (lf 16040730823) (lf 16040730823)) (node (lf 2007221) (lf 7010591501604692099110) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 783720900679024684) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 138004279853088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108004270019068102) (lf 6125039690877872898070) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249042656) (lf 936849883737489464) (lf 17249042656) (lf 17249042656))) (node (node (lf 12684894357) (lf 1144009971320356910) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665770) (lf 7231844329804901122060) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600452128) (lf 140747555454998) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 140753059381336) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360931) (lf 981886980059775034) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613893) (lf 7010456380421731205134) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 1044931881311010848) (lf 7584194661) (lf 7584194661)) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 139652339056726) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 7674593210272011567118) (lf 5436416069) (lf 5436416069)) (node (lf 1958119) (lf 1153025968949411872) (lf 1958119) (lf 1958119))) (node (node (lf 9887797121270329483268) (lf 16912523388) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015105904783) (lf 1022418280012775438) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101206729) (lf 6789194534027151147028) (lf 15101206729) (lf 15101206729)) (node (lf 1693419988264583256) (lf 828759094768107568) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782161559) (lf 963864885774172204) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 138004280049720) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1044926383081701398) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 972880879779774524) (lf 3227925) (lf 3227925))) (node (node (lf 6375563287) (lf 8043744285419708792884) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860085) (lf 7674674273965792755724) (lf 68723570860085) (lf 68723570860085)) (node (lf 13208400242012121219142) (lf 792718202986954778) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211609))) (node (node (node (lf 1613957) (lf 12080021511) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 16912449636) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 846754801579950094) (lf 13758980291) (lf 13758980291)) (node (lf 811059) (lf 87967239208992) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1135019265344110668) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 138004279754772) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 1044939577087213588) (lf 14698569923) (lf 14698569923)) (node (lf 14020088513050138345532) (lf 882802290296651824) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5972959257) (lf 837765196256067630) (lf 5972959257) (lf 5972959257)) (node (lf 105015642742935) (lf 15234482268) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605901) (lf 7969822184643240591382) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309863) (lf 140753059168318) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 1135011022429913260) (lf 127552744833036) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15638003880) (lf 1044949473094664218) (lf 15638003880) (lf 15638003880)) (lf 3408225))) (node (node (node (lf 1187975) (lf 963870384875814966) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 1135019264605716556) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 140747018584078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 846766896207855652) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1135030260460388448) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 127558583795738) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 5903651740395191353366) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388927) (lf 140753059053616) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14698111123) (lf 981880382990008366) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 7674512144379207122956) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690051161) (lf 1044939577221431318) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211577) (lf 1153040265822011472) (lf 3211577) (lf 3211577))) (node (node (lf 774711505958748292) (lf 112162668904506) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015844192430) (lf 6936651389728249266190) (lf 105015844192430) (lf 105015844192430)) (node (lf 1941675) (lf 7674593220167616217120) (lf 1941675) (lf 1941675)) (lf 3457387))) (node (node (node (lf 1006739467) (lf 14630469639) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1022395190134030348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 1153006176934510612) (lf 16040648847) (lf 16040648847)) (node (lf 8121147479) (lf 1044938478783528998) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 8043591158634331406380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1022431475628900388) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270018969750) (lf 7010483406417541988374) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 101161378742328) (lf 3383707) (lf 3383707))) (node (node (lf 103364831690900) (lf 8043600170231632674868) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124557991190806554) (lf 1044923083875680268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 141302345441441) (lf 6936696432321592819738) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342661) (lf 17181769822) (lf 3342661) (lf 3342661))) (node (node (lf 8486285992611741450374) (lf 117661435084876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931139) (lf 1153006176531857422) (lf 13758931139) (lf 13758931139)) (node (lf 8389501029) (lf 7674674284960909033504) (lf 8389501029) (lf 8389501029)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p33441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf416b83ad06251f3e17b87558f9e1fac3aa50db8f9a20043a047f1900212a43f84fb79f6e190a86cc209160d435e1478295073142fe02e90bf013d435601d803f09b1434e25984d8a1a31fac3e750cf8d5e1acc14a83e4a19b0f4c4db47058ff21c1402e473580ba1cd40e850cb8cda17fc2c68311061e072c1cd85990d7643263e688011021431e0a3807aa18b0a440ff4727900e1c9a3f7c80f0fde190a861d0c312060e7c47e50c387420e8c4c047078e0e0172860c79f0e3b202438e4a5d8a7e297285fc70d0e0542f639781b0a17714fc29e88b4a17328e45108555142542de0a48122a16b1054245475990021d62859c671216320043f8c7f10c851e863fc87a08e2f201c38b50af8f1a1c36404870ca15b054c06e807aa157013c24250a981be01ea39ac7350e051c1e38381030fc21c827ffc05d1ffe1e8a853c7a10ff21e3a852c0d500f5428e0aa807aa143181c487509f845a0e841bd4f898d5a3e2284ec37b212a14ba84dc351069203d40a3812489b7083c0e844d389a6192c26d50998d62188c22386e90ca614c27c8c3b11f21425e17282e3087d40b63578625205942563b787770f61424e357868f0c3a1b8a7d7c6ab078e40ea3d3c5771f5e1e9a804c6b1201142463569008a11f16dc846c0dd036d1e664008798a11712cc29850898c2615543429026a10f038403d50858eee1dba3ecc7eb0fb1402e35583c72015420e35582d3078a0dda40cc5dd0bae12042bd84f88da320643b286a70da218ec1bb50819f62202a83fc4ab0a92149a83ec6ab02b21534295507b80f20b2a83cc65f0be541de34186170d9d41d62f4865d0a6d407e3e2901ea0e70ffc017507184460dca837c43d08d141b6218807aa0d711042598536a0471acc7c283971f0e0b8c1729022a0d30ed435986730dea1b1a833cfff00b93e1635985f10482090c7c250658e5e1d863fc87608ec71eec3b15063895613a2827c511209d418635983db0dcd417e2d685baa0bb184c82147df8c261b3a2eac7df0ba9416e08d8d76a0b31a44370480d8d66203429950578d66059429a85330be2203633083988df71bec40650158d5210ec30290148dff1bfc40586baa0ab08f42f95053887e17ca828c6b3047a0f6c31286e90caa0e62821c6a90f8a410c80f504f896213ea826c64d0cc21352825c6b3047a0f6c31283910caa1ba2822c60d2089412628184d4a08f08dc1d89045815609ea821c7a70d9e1bfc317880b0d71410640d87a6a03f1aa429585290b96407a36ac6a70da940fe2098f82a07b19cc363503b8d0e1b4a3e2c6a51032207437f86fb10161ea481d46fd8dfa1f1281dc52b0a52171431986b8a07303d409550378ce6135268bc4cb02fd0b1e25a84b7005d0b0e1638071058513fe08d83cf03ce345a27cc4ff0ca613e281ac449088a00ba819c6a70d06185c36845a38b1e168a818c5910c3e104c34a85b2a05f14442c25019887a4062816c3db0dc540ae1ee86e2a05316442ca81fea04f0db436747db8dfe1f6c2ea47af8dfa1eba812c80f0f51408e226844b005d10fe221843f005d3eb67d687a8a0430ecc3058276a03f18e4367501d8b261654017478b8fd61e2a80dc80d101e1f923a3cf8b0fc50a2e2fe828b0c561d1c40d87e2a03318347f1501788761a9c80ac81d0df61ea440c86ff101614fc35c86330a4d404e30990118d4e1b42807d00510311f5e40087d6851708ac158828aa01b02ac13e500b85a60dda367c6a70d9d402633986c4a00f1e9c802c81b1015400e0fe86210401400602681fd0c423f0a7ffc7e10e0d3ff6170866301f20d2a7fdc03f0116117c0564315807a08540de81e086170c2c32683149ff3013410b829103f93fde38e88090e5903c607980f10cc53fd616b83909fe7048c34c81249f071a5c7c14ff18caa198427b4fef9bee084c7014fed837a077a7f5c2210b753fa633b830e9fcf389420f8e329fcb2bb420d8aee884f109421384689fc71acc11b85f29fc3187c21e85f29fa708cc7e94001801e00041fd4fdf9bc608246ed4fdd8416378a7edc04d043201ea7ecc3df0c4a0f8a7ebc21306c132260b7817319113f56119860d088217ca7e9c621054d3f46027842b00f53f3e2c886af0d1e198a7e6c16902da0c4a7e5c17502f20c4a7e4c37100ee16f27e3c4350b791cd640487349f8708547e14fc582a206da7e1c04d037a08027e0c2150436396a3c0c8070f01128e251807a9f7f1a947de852b06f21e9c31a86ff10161b027dec6a50eca1db437f86fd10161ebc294852b0c6617143604fbb8d4e1a1c1e986d69f7310d403d4fb78fe220043b44fb589663e863588fa09f67189c2454fb190361d927d7c81b0f793eb637d881c9f2f163433886031f2d3eae16b83129f531a643314fa7822e05fa7d2c15906fd3e8e35884b91f43111c29845398d6214e27cfc66f0c0e0e8c35d4f9d8d4e1b4c36a862f0b821aea7cdc81d0ecf203c3b34f9985a20dda7cbc1cf0b353e5621885bc9f271a9c3d387a90dfe1bec405881d0d7217043674f91846e0e523eec2dd07cd14e622384b90a710db62ea881d101e1f721b5c36d00ea0daa7c7c6670c0a1aea7c6c6a902b20dea7c5c81b10313e2633986ca9f0f14dc33083969f0b14dc25f84c1005d3e0e2c8862103f616ca7c0c6930dd116de0378075059516d62da80790b6d) (ReplayFast.packedGroup 6 0xe4a8d4c7c50da5090e1218394a34f05641bf85d320f94696095903901ee0e4a31ec63d0ba9468e2f8827aa343046c3469062a33f3ef41bc519d829204a28cdc1c7005d46660398402a32f01cc0db51958cee045c26a51938806134a8c8c5d30a5d463e25884d4a31b401c295518b82a20dc28c4c3ff09a1461e03784a6a30b0b5c18751238762448a8c1c26f0be546060a28122a2ff0ebc365502382ca408a8bec44122b945ee3059179877a1b2a8bbc6270be545d61a986a2a2e708dc1c8517185ae198a8b7c397047a0f9a8b6c67b0cce3e4a8b5c81d0df61ae28b4c5ff0cda1ae28b3c2371fe94596120916384860b1a8b0c4130901402684585dd2011457e347861d0dc1457630680ab08d93e4e7c985270b8a172c35c900f0d9d456e7c585270b961b3a8acd0d10b2d455e25984d0a2ab403c35d5153838207728a8c60f0be5453e168839f0fd941ce08b82d920e613623f6c6bb21020de23cdc79b0fd945360bb84d2a297187434785b30b5e452610d85bea28f12c426840b3847e02cc1545145880613428a1c21b03f9450640a86b8a27f03d47f9513da04a149a89dc3fb0efe017289cc6690b2d44de3ca87faa26b1eec34f51338fde2072898c353061944be3d787eca25b023405b512b8df61ff2894c21f06e1449e0aa851ca24b19a43505123846e0e5a890c7bb0f55447e1d68396a23b0aa4155823b04011d3e3a78702a23708f41c8476f879a1dbc88351198936162288bc3b507bd445624d843d0901444e29d843b0fd144463129058a21f14ec84e510d8c4a1b9a885c5412213181435c5105a0fa401c35e50d78cce432e302853f213e401c35c50c58c46416285fc5051ee942d630486c4a13f12ac29f909d8876149a84dcc1503222faa844c0f5024541fe282869ea07708bc1bf502b844a16f280bc6230dc1120e2f28482a01b0fbc20a4fc9806242fa7d2c6a521953e66355909c9f0f1a9c8444c898092441240dc01b2169203e872909a85170ac414548098bf2405a403c2231f9120063598f868fff1aac7d247f98d5e40aa3fbc6b321ad1fd63558f988fe7013486247eb8d56427a3f4c6a920fd136e01a84da8fc3183480647d38d4e40ea3e5c16b19110dee355837a8b2f16342cb459f8b1e167a0e9c03503a5074601a81d087f700dc1fd409b8062026a04ec0310139027e018809e823b010c08e410580660412058c041016107ae02281ea83db01140f641e9808a07a2084c033021107be02281ee820f00cc08341038066040a204c0470811101e02384068817011c20546d38d4e1b4a3e3c80f0f951c2640d87088f2b206c3e9478790361e523bec7e10ef91cde3f087368e231f84388474d8fc21d323c2c7e10f0d1dee3fc877a8e7b1fe439e471f8ff21c7a3bbc7f90f091d163bb87448f371f1c3cd45d58fd617523e6c7eb0fd11eee40087fe8ea720043a947b990021f323bac7750f711dfe3ba877e8f4b1dd43d247938eea1e4a3c4c7750f111dce3dd87728e9f1eec3a7473f8f761cfa39cc7bb0e711ece40487b28ef320243bc477190121dc239dc8070e75190e3fb86428fdb1fd4321470b8fe6190a384c7ed0c850176385805c8e071c2402e47018e06017237cc70100b9005637c80148edf1dbc3bb88250dad16862c785a0a20f15641e6815906f21904353837b0ba618ec2e686d70f53207440787a90a5d0dde355837686ff1aac1bf43798d560de21bec6ab06f91ae635286b88d831a9436046bf8d4a1afa7c7c6a51f1d1b5e35386d68a571aa4295452f8d5214ba293c6a90a4d14a635485288a5b1aa429645998b1a16622cdc58d0b3542de02590b6a08f18348234f918d663e42830c62520c1416635790589fe7012c7f95001842a4002801c04d200540f6356903ca04308dc8105039809640e27fac6b31fe93fb610a8fec9f8308647e04fc7844e3f1a0fec04d03f907fe02681fe840301341004205809a081220ac04f08291b9635786e48dc71abc37146e78d5e1b9a370c6af0dc11ba635786e89f031abc7c04203809a080a0efc03d03bd14d635885348a671ac429943998d660e62298c6b10a6114de3588536a1171ac484546c78d5a1b1a0e4c59503910fd62c983f48b6716442d9412580960492093c04b024d04ae025812a8253012c09440b7809202da056c0390159048e02581228b6316442d845af8b2216ba0eec03d03b9079601e81e483c300f40f041e3807a078a201c03f08050e46359839087271acc1c943958d660e521cbc6b3072d3e7e3528f9e8d971ab436546c98d5a1b22362c6ad0d8929de3528a76a0d71ac483550e7807a439a83ac6b120e940a60269028971709341248b8aa20b02dc0479103812217ca880ca4d12aa0ac448a50ff882a164c1f98662a1fb198c07f90f6a1f717ac12182410cc643e625d84bd005d43de2f585e9012e407287ace711d320c7c69150f3830a05fc04380aca1e3012402682a6a1df180c0e78250a1db154c2ac8a6e94ef1aa43538a76a1d7013c27c50b5804e112485a50e9887a121a873c063003e0782872c04b009a0d4237fc6a50dfd438e7c587c88d17163c30c868b03ce1682368c6a50da1438633685ff0d771a9435d47438fd61d0a86fc353061539de0f38e768d7b1a9435e4f99845e3e62802c2570be51b4635d90050da11d962aa86ce8dff1bfc3b250dd8076)) (q (ReplayFast.packedGroup 6 0xa541645301a60218aa9b4cb1104162c1a9b3c07100de0dca9b2c07700f20dca9b1c5f725c94d867d88750a6bf011c0218acca6bb194432e84faa6b7174c29653598b2a4d5e11081e0a6ab15242558528a6a710b420153518a6e28a29a2c03b26894d3e5808abd05e62c729a6c42d01b6118c253534b8b22019403185b88e9f1d3c15c534982aa01ec111821f04f14d1e5738ae105e62ab29a2c0ef010e40720b1c7b1210a0de20afc16302be00ba9a1c6231f014d06309867b2021417e215905e9fff3ffc287533f8bae177c154533d829213c4093533ba676011c62580451846318482fc21b20bd4cee0238c4b0856318299cd2bd02554cde0de81dca66b19cc85a44e78956139a492c66f0cda2492999c1e1062a08842d8533185c609041c851438b66450c2d74e5f8c1a09f25d4cba91cbe092c758532f81ae11b2996c0d122594cae255852ea6530f647c053278d0e4042964d2c90ff54c962c8869523bf12c48ef5323a2aa1b3a990c53d1f254c7e0a28124a00f401c296531d8cfe14f4282931b8d7244ac34f5319859e1a3438453178f2a202a98ac8130f9a18a2989c06f02454c46209869509ed1d963428764a17b1c1485e530f85de16627f0c5911fc1478635991e0a26b44d440f530da10a2094808530ba5ae1662984c0c50572026c3868748a60f4b5c34f5305a02217341bb53038d424c063dd87e6a5ff0b741c852fd8baa1c2a97dc7fd0d414be611081e4a5ef0b3c38452f58862100a979c6af0d264bc616a8662a5df184c2fd92ed892218a2975c22d06ed4ba634b8662a5cf06f40fe52e58c2619ec9619010a2c7198495a9163072d4b8e24d906e888311042258402a263208440f90d10f76166435081cb22614b2e9658820a5c31f1c3f252dfa476207a96ec59925b74b5c35052d98962147296bc7c70ff94b568ac8802a5a7054c968c0df036d4b3e7c590109013184c2a588090d9d043616d810d061d4b362599194a5971f3431552c99f161b3a963c66f073e1aea962c16520d54b0e3a38628a583129c06a848a83a30bcc0e852bf9fc2105295ec0f901ee198a95dc43d0c4e471a3bbc0c1013a1c3c3bb8406a5734a9437c52b7829213c4092447181ce0412235c4710bba11aa95ac2e304820e5a959c10525630d84957c7630e451dfe20c83eb02061dfc1fd52ad805a100a955c0cb0f1e125a954c00501394a9e0a38219066a0dba952c73b03d20a0405b52a3886211d42f992a188c2100a277c5a909de105294fc5df0be211b294ec15101a241b294dc4370b7912261f583fa8907120c2444d63808e010c6b152998c3a1ba294bc5711ee94a562de929380ea1472912c07924494a4607084a6a51f01bc28e520180ea4802946c5650ac23dc2945c441211543a631190e8a513191432984d4a50f175c2f2846ca38f18348e3477f8efe1c92942c1530a394a0e03c82c8a5031a5c31081fb0b6149fe2ee85f104ed49f633a86ca869f117423285f2868f0d3c32a8346a4f7089c8ed52798276039c271811ca4ef130c2648662a4eb10f42365241819e4902939c0fb0cc549c60738102a4df01f404d430983820782078c221005203c418481e08e73016402a805b03a21ce4391871324db0414005809aa4cb016402a800d00224992935d25d03a149a62d485baa4cf0ce41968662a4cb026c9018102a4c703a40815261a4ba042292fc1ed0e761cca92ec7390e451c663868718a4b728e4507854114a9496603f80b0a4af015402d824d0571495632f8651069918de31b863f24a74044928cf9b06ed493e10e81e0a42740d4909524d8cee045c18783132497087c0ef52498a7a152c8d45247837607b4922c59d0b7541b601f906ca487430c4ca8915073a27ba920c085015948fe21e915ca47b12e427d523b8f761a828b6c55522d9139e33f85050a92139a91cc5c1202148de8648596a46b18ec1bb5233817e02f46f7523181960304601522f88462ce2916c0d3052a433c644522b866204a2914c6550cc213ea913c0ff005d489603b8370a01b10948065223846a17ca910c7bb103d487e0dd81d0a43b098c0ef50798d6608f43139079072d486e35982dd1f5147fe16e91fea433051409452178c3e07e42d95215820a1c7439452138c3e17ca908c61b0dad483e0cd8c08a41b177c1cb520b85ba0d2a904c23d237d40b61ed823d205a19541cc52078cce1af2902c393072a19542f386e2a4071c44390520180de0b228ffc3d7047a0e628fec67b0da547ee41191d6a3f307ec1a851f78c0a1afa8fac0f5024947ce31c85cb0a4d47c61678326a3df08dc1d88390a3db208c40a86d50da6170431786b8a3d7046c19351e98d260f6437151e78bce0e628f2c22f1f19478e1e689eaa3c30b7433151df8cee198a8e7c7b10f5e421441191cea3bb187c34a84130b5d476e21b85bea3b3073c3388598a3af0f4c3e951d5859e42c28e9c5d306fd47461ea86d2a39f0f3436a86d30b9a18ec1bf51cb87aa472a8e6c39f0fe9472e30d86d48ff31a4c31287f8a3930f2411787fea38f08cc2f951c58186027a8e1c15906f9470631283db0dd145be1d682d722de46aa8dfc3ad1fe946ae1d691aaa37b045c7f451bb843a0b228dcc3870cc546de21d907ca36b1ae480786d2a36743ec1cb51b1893610f48b0c61f22c146be30386b8a35b050c09151ab85ae) (ReplayFast.packedGroup 6 0x1d8c9c48ea50912491c18b81fd05424f469fe8c26a48f039474c80572565122673890f5248d0a7613f94131942015c072801902061c6c390873b0efa4f449f2844f053a3a9c210938309120fec754801308563f4482f85bb1ce216740f693e7028a054487a53e59942039428194011d563abc9ff842b08623aa49f28ea6a7ff4ffc2695401886a16fa9ffc02b08054f4602b80e50172036c9d58eaa853b039408187250f4a504c02b801d08c63abc75593ab084615ac05c80cb0a1e41b46f381452806348a13fcca128262e3c13f829d1d5a04ec2df805701ca105c21a93ff0e0d0a76a09805701ca007400c843709923a9c14e8d23025e505c03d80b90e0e107c755940d28290a7621b941300ae039400e8019029201ec05c829d0e0e1064754877789e24f1a14ec0f51b2e020400c8437003a052403d8059026e04e46f38e99281a5004068940f1d56309c26e84f11d520fac3bb427f99422c24585827f025e04ec09c8d231d5a3a64a0d92bc84ff2e3c65080e5003a0064081941f0172030c06380bb1bce3aac6138435281a01ec756814502a24f4469184350e361c9c011802b16122c2c93c827f21ea0fac05b85a7053a4a8c753541fa83e3282a10c44f082e0fe42018ea6a83f504c07280570e0e507620b85bea827010ca098d22868310dca0c427f883a0d0213ac2750bbe09faa0dc4f3281d504e014802b008e0114a098ea91ce2048421585ad0829504e02380451d524914738540d82a6037c9e0540180de4e8c06f8b8f08a63aaa9f3cde7019602f49f352698856008c00e801900520b1c0f082db0cee49a433140f18046007400c802901e20b1ca0981e0a7ff031c755434189c61c6c3c0840681e300a40f082db086e2c2c33b830f2802503a02bc0571d323acc1088e4d041a39c49ff8d23040e00a45848b0b281a03bc0788d970b5608041a0819d1d4950660a993a2a82f054ca0ac7851bcd503602b940d05b63fa2a06c02900ae3a64108940d1c994ba601481fd03fe0b8497445a78b4e16f2a09c67709a9500699285baa48b16b4100405780ae081c8c58de727fe348c3c2c1931d611cae0aa837080af500472682091ce23acc82f8056881305549e240579d52500472682091ce20cdc75982e1062e4ffc691805b00ae081c0728023003a00640148b091616504c21b940f09ba43e408e86630e5613243c28ea707d6491420454139d52500472682091ce20cdc170831727fe348c02b80e50046007400c802916122c2c75684e3023a1ca4395871d0f0a0b1c33194131d4e133c0818ca0a827016ca04c3eb080d500618b93ff1a46015c072802b28121a5c34c8eb3281e3ab4a088ea909c60474394871d28020ba41828105194150462158414a81f055421b93c6a81b081c0f0540b89c2143aa04d40116122c2c25b82fea80713847585401840e00a40f053ff840e2c24585940128063a6419a833927fd500ea01820d042239c418a8e4ca803081ca048e99028e5002a04c20700522c24585820d042239c47268eb3040216ac95e94078cee0c52a02c4df1d615006a00836ea80703b475982e91942081ca0185bea80350041038b091616501419a869727ff39c49ff82091c9950160a3820706e1500675982e901da328402d8057040e0394a0085baa807016c02b80e5280310ac21a84311d523aac75381050e421df424484511d5d4ffe07c802905fe07829fec18f0312348c07a8d96a7f705ac6cb53f9818e4fde22a93f5810202729f9c4510ef14fc6348939ca7df089c03d53ed82a64fae06881b6a7d3115475753e79d5611e461353e588a21dfa9f1c5dd09154f8695e8124a7bf053c9eec4330a394f6e19e83430cc54f1e28e93c71d614f6639681b0a7af11441fd53d581da04929e6c3330656198a9e3c511278e4f346f353d384423f429e8c4791d514f3e10d8eb2a79b06340c98d23274e365a9e5c4b30a654f2631186e6a78f15fc75a53c5844e0dca9e1c4330afa14729e0c019003a01ea9dfc1c105cd0c1e00b801b00f50bfe18382ff0cc549b6386926ca55f04e41788fd7255e04229dec45701394eee037807325b14ee61f88402a76f011c1f5913aa76b0bfc0f053b3a01a4ec630f85b0a75f04dc93153ad8112022c2f94007806606c4396872f0e3a1c140038102a66f085499b470780661c1a9d5c0330276108c38353a984d20b0a9d3c14923e94e962588500a74700e406b807aa74311d423d85f2a73f10cc2bd84a68ef310641f5840707f61de43c1539d8c461ba29cdc483087a120494393778c4e4dda9ccc6670d7511f623e847f0be50a6614782990be54e5e074877ea72b03a49c9c2f302094e4621885bea71f1c0c9c6c76306c1430608190c10a1d4e2e07a90b6a713084418e8360a70f054c9c2d1972509074e10481bb03a5000e3c290670006101a7dcc0e11f714e0e01b842120cd4e06046901ca6fb17ac9be50cd8092017c15682c8962f2bec4f883c5139d2bee1e690cc956b2ad457d8b1705ea2aca9bfc0bd15454df613e8afd04f545e6305864922f14366596841f16712c0686c8b00a6f70bd490f5379819e4dde04280b6a6eb00f401c827ca6e7020404d4afd8b2a493a55acafd156a0bbc5574afd85e20bcc57e473583761cd29b6d36d0e014dc606180cb151d4dbe38287010e1e49b638e926ca6db1c74084536b81a6))) (q (q (ReplayFast.packedGroup 6 0x16438e9273048e4be41748108a4e71c34110805900aa105c936809f05d2113c95681e084ef175c2f38276a4d3020c6a6841b1a9e10746a892618af635627dcc0831a9a355c20d8d4f083a354402c805b099631ac7dc8d0f24d2089c10d82251a6a345469182f3037649ac5b480870b52091c930921ea4d350746ab519b807e036c231807b22e3008420150a98e9a1cc27dccd57082e2c2611085be8b53036c58440838b523394041834188f20d02759c2251f7116a67598c6b0b5245c2565c095012617ca2d4c41707de020c5648acb1aae4a8423b80ef009e00fc22d85f3012600bc0e384cf098e198c2d485b49d673acc6ab4fe39aaa11fe06f80d508fe33f2759d19b020249a45b480831fc6343c1f7804f007e105c5658ac908ee3acc95085f3012600bc0dc8235047649cc691824b0e720bcc69a90a9044e41b40a88184a4e7038411282c4a4d311cc0414eb387de020c23b919b16d200fc5658ac9005245c42278eb308b611842f94eb3809e016475987210e221ca423c8bdea337020c6a4c16b19fa13be23c8d5508ff065c5ef408387de105c041840286832f7c0d18d5481070fbc20b8d4f084635446ab84c909de3f8c687804f007e2b2c564926908be119c26592772336008c07280fd01060d040bf408399ca31ac02c805b15962b24038821b044e089468a8d351a460bcc082871b0e461c5c9c6831b1a92020c5ef847f0be60a7c05b408380aa0a2404180b0a337013c9398089233549ce2f985a50b6949c616c802ea4d33f8c5b48d4f0846354468784cb24d231aa935c24b0e7149a62278d570846354402c8055082e49ec69a82f302121c84388809f0496348c87ac2250b7d3f8e1f7804f007e105c5658ac91fc643d46a784231aa2355c201822109de49dc0e09269250e4a7c0ef843f0c1a17ca87ac41707de4a845658ac921ea11cc6ab82210b720fbc027803f044216942f981bf24d200ba87ac41707de4a845658ac908ee11e423985f31aaa43d45ef517187de105c20150f58126068c67250a981be06127f1c3ef082e3f8c6a78ff588c6100a7f1c3ef009e00fc20b8acb1592108c6a88d5708060884277926924ee07040ef80a5005d3ace931810319ca0394049802e9d6305148544eaf8d6645c2756d1231fc63aa60b0815d20393a9e14c8ea581a63222155c073251d0a8e15585e7054539c62c786110fb5365e7fa8675184f177c3654b8f85ba446a585c5f70b2d1e0e2fc92c68913199c99141fd8472025a0fac5d70dd1015e0979270803b051c19881228027007403c8075002613749398057083a2c2c7544057802607f40fa801d2762122469180ed1942015c0728707008a1e0a0fac01d00f200ac00984dd082a16749d884891a4603b4650807500e2015c0728023171e3aac0608c27025202dc18b81f502060a04738871b0e7607ba5c7c479184e12246918eb101ea068c6cb47778e1a4fd2009c7771d5a004c7548b0b2762122469180ed1942039408187250f4a143c758855f1d5d1dde00987771d512c2e759802b0912348c07c80f727123aac02a93b101da328407a8d97003a01c402b80e50046086c11082271ce2393474c82f30eee3ab408287210e221cdc90f81d3048e50849fa8421171e3a9c584c46301591dde2448d23003a01d403c877680271224691801d00ea01e45848b0b0026107420c8ead1d4e13249e384f32579004e00e80130f074f3c73840138f063a649d884891a4603b465080f51b2e007475982211c9a4e5400e8eb3044239340dd87831d32004c6138071004602dc3138281080a01e402b802b16122c2c38d87810e76101c0f483eb06363a9c7528403053e10f495184808f0743d400e40138912348c9d880ed1942039493580130f06101a9f3c57d036d49ae02393b10912348c0768ca1006603d46cb801d00ae4f9c20383eb1d663a9c11082271c9a3a64179926b20ce1c849ca526ba762122469180ed19420074038805701ca008c06080bb1d562e3c23180ad020a091c93553e78912348c9d880ed194203943c1c7830e3a040a9d8c4891a4603b4650801d02723a6487ac2271d651226244801d00f2137403a90f524e74f1c7565247a762105207ec0fd24e543d6a0184888f0b1154394c07f248d12263948e9909121e146f3801d00e23f142c08eb48e531ca49f38ead026a0394081871b0e4e0d4c9f38ead026a046400e80e5023a4f3c87a53e78f0a379c244857d003a4e4e03a8071036d491e05d809c89133aac244812f0e5112262448729a48e3282244c01d01ca12249f387290e3a3acc11082271c9a4e4c74c44898f0a379c0638b8f09124fea9f3c4891b2e03f407d80e5023a040401987851bce010c08c8057005603fc9c487050e1e1e3c9f38c271d5e05ac5c7845500fe02729f3c7851bce046400e8071004602dc75881ab1d4a0a8487a8fc50aba125c0b593e9171d4f960dd81e8a7a310a403d5389882e106c7598ea916122c2c20f84231d4e3ab426484ef0cc5007600e80ed1a46491e0778d970913067c758401d803a3aca14ec44f27e909fe19a837083fb501475440f1836a147200ecca1003a09fc07881370276379c1a08eac81e309fc0788e4d1942007400c829d1d5a10dc1a08de703fa01ec06793d083fb00741a08de7086e015c0728029029205546918e9905e6041438d87230e76) (ReplayFast.packedGroup 6 0x1612a4ad0a30cc5524e01c803b02f9447e16b911ea923189c24351eb8d1a47aaa47c19b18ad5236026804f0b65522e2f88278a9131844315548782ca1292857d0af092d52161d890228b43184433e85a0a90719f435051e785ba0f648f39328a84f0f64a13548187824a62a3fc3c11f01005639f8014a53f0edc055929f208912e625c8662a8fb0b84017547b8a5a51e62e9837aa8ef07ec1a454758c1249f2a39c32f05512e7e3138480973b2e7c2288b9c9f7301dc7dc54718bfa073c96e85990c761f3aa37d37725c34b84314546d8ed214b4a35c5cf21614c062fb930127f55186055811328c1504616c9410a8d3187434785b0a8cf188ca2254658d561eac3d890b1210a17441bf4c379dfe068c61b54638e0a4aaa089c3b70366044ca2754618c1a179c9438e5f26ea076c251545f9c8a304c0d48d08a82308d4a085445887a5112a2ec03d007209d2a2dc62507ba3e02614c1971851297e2fd85f714bd49d624d9274a8b300ac0b34ef781fa059a5d0cef708a62e828eac68123a9515e06c80aca8ab37d46bd819f19f1514e11182c09c23076413e4c07980e33f40d48e10a8a303d400e5261981e34140d48e3e987f064c0c78c3e97bb2f747008cfb035230125eed2611a86065c5ee544f81560612a26cd7d1c02067c67d544b98ca32440d48bc896fb2df45a781a916c9459e1d59166a8933b540c98d2ca88f01c403783709d3b365474f85211d39511624d8486a8873a7c0c98d20872b08f41ca45358a6614d433085f1072d14de3298536a883117c23385f2a5bb17dc96e543f8bee4ddc970862aa87b1c243e4543b8bae1794234543984460dc2a1bc60925c5309e6138396a86b18543154b8f87ae2e3aa19c05d0f26125aa18cfed054a0ab410e9420a85f1e543f1542d8c4e0a928fcc14902493bce34b91f89a7f3bf469f84e51de550ae07082ca901b20342f88534a8533fc485b8500a84f4bfc2f38f80a84b11ac236803f087d508e1b88310a843034c165513d8eca12ac2aa913d1039507e86887cd0b320924315541d828e0492a0dc1fb0d2e0d241a986a0a82f173480844c18bfe19b42cc44bf8896057c299853509821134017444b897e112c29854158c1a11baa09c03d00d600ec03483710615463621d853f231a45a2a08c1d90391129616b912289471294251540f8bee43443e6937708a218a2a06d40d0cc214c2a06c5350a62192c25f830d03b2057a841c6bb2102420aa02d2df2681500e11385bea597184c2fb92cb26814ffe11590eea3d347a42f3916aa7fb08dc97f4f998ab2056436a86d30b9a172c31c8f98a47f126c91f53fb8ce24f3a927c60d1cbe493c13d5303a60618aa96bc6030ce24f3c96b91d8a7d348849a05155a2aa40429eac5f90cde19ec9a08821103e207486887bb0df6166435082ef0d754736963908123994bae168839d25d54f3e1ab86810d41001e09b8006a427164490951b38d6646ca04ac5ed012943062fc90c09ff317e47fc538d84224e329dbc419276d433603190cc8007011c00152b382724aca9e3c42f0b7d43ee35990faa1ff013c87f52698d0e49a2974d02925d1122633d8488a537089c94d5295886e4a5231bc5c90c6d1dbe2ac876e85171854145526585a649928a1c61d22854c9e309932689df04e4277519b885a466a758c04b1d614e5609c93948b4f086c2d3537b84124dea9e2c13702054a76113929c83a308440e853c38cfa449268bc0d91a2d34560a48d14a54310d4950527d877649f26cbc3af1b2d4ed60a993c2a763087c9da539182864f529c4c2212721491610d9244a6fb1a448e0521f8412487a9bbc5f722714cee2ec937ca42f1a5c90b52598176496290ec21d243948ce0609232a4630334918522b828e48aa3f9c2170fe54c360679376a5cf085497352a380824cea94cc68f253149c63048f88a00306f48004fed807a3fb2934c3c7261a402a932c22d078e0dda8a1c68f2285025607e809502cd49860c78193187145ae1ec92fea18345ac99350a385b649c284bc43f212e05741cb4ff9a2aa4c9a7f1c13b21813f461de86c89aab421440b86bc9aa317042e392529a9f1a5c2d94d4d8446428a691c403004e02b268bc21d04c60b2a68ac4f3024d33961978ff88f23182436541eda822167424b81ed0e7e1e42635c4c7099e198a5efc02501592da62ee84868e33189c242447f81d204ec0814009806e1dec382800907f50d06069912c853b179c2f8848a8107020c6a584211aa2107c6a792610106352c20c8d4d009e10846a88d57083e353c02a8417053a2da41a08c6b0076053c6a9851d08ae345c691847f00f6086c23c8d1517be0a2403f87290e3202c223fc0831a96355420f847f1a9d0d060418d4b083235346ab841f1a9e339401e822106823f8c7e84ce59aae105c6878ce51f7301d42df4d49a4ca1ce2672c0831a9610846a884191a9a355c20b851d19ca348c68bc4132055339614e8b691aae092c932873905d20bcc9e28d34853b0a7467280831a9610646a6841f1a92353a277c2f302110d060418d4b083e353c2108d5102a633f420c84ef1a990a760418d4b0832353420f83411a9d020e0418d4d0836353c68b80df24d201647dc8ce5083a35442658c6b01d2040c390871100aa105c9a684a7053a2da2947d14b0b69345e7dc80831a9a107468b8d50a4e7)) (q (ReplayFast.packedGroup 6 0x50f233ac22f06ed0ca634a94fe85f30ca47da83c705f23ebc9a08a330a96289a318c673259d148e2ee8f8886b3432435c43298aba0f1c17c90331f5e4d047da89ac85f3148c33486310cca0d64194882105f21e444878a051476184c7da95170876288a291c3290a4619d41ac82f9078e1a04169888d24fa1b1c2fa881d0ece1aac86f890f045a0dfc0ab8fa70afe4b340ac8a22911b148c194867505f21b34967452386b20ca440e87671042434440f83c70d020b4c33986ab0a46546448892eb1321148e48792eb13190d66194860b05f23e22194c2f90d020b4c1ba95292092547c19490c30d56548c4874329aa52199c40e8767103e0be41e3868105a61aac1ac85230652045ca918a050156060c0ab924906fe28bc2e89509216212ac50a432985a61a041e3866720920e7c40f87590652263441d85ff236a54844c84359aa52199c40f87bb05f21a0416986ab06b219dc08b95231446222444684b3259a1364281842f0d4611041a9940caa47199c2ff90de86b354a4824839f05a61a041e3881f0eb20ca440e86fb131a45a44c8952306b154b67da8988aa570fbc2015529aa5654a440e83c705a62874255855502b2474e3b3902523a554aea95952d146e54244ca552daa1e207aa95d5290d9a1574378854b078e0dd418b83e31e7954a67da8a2aaa4f184c3145525849a4c2248cc53d0a82246286fc677022e1634410881f21a21eec85884a9232a136428183f70b361a8c0e590dea36b152c29e91b4aa474d0440f87bb26c615aca884329808a010c19443598cce43049a0881f0f76208486886130d024b2ca02936326ee5444a0780cd06b60d649c187b70a8554861e39341103e1eec41090d10d020b4c355858d0cd24b2ca02936326ee544485880cd06b60d6421084ab1ffd505e26a84d90a32100a8e9d1d30a5d170e20184d88a47181429f91b52212170c291880b1f163ec4a0b551f87424122a8cc7bb2a3154762f2846eaa3719d436355198b1a19a43f89512aa2f1aac11685fd0ba9545624784931ffd544e9bb951107ee140c26855118cd21a7aa0fc669283d542e21784d8aa074904a2b8449090d26c61fb84d8904b14442c142f987360be4824882513624996a818994904b0e6ca859265210a20942a98faeaa1f1eec9e7c66b279d54362828572aa170e6ca8582f9209228da7ccd1071f363e62a85d50b2a1a3ed41cd904905f20dd41239265077e42144128faf2a1228ac2aa8a1caa1b0e6c82482f92a05542e1cd904913620be44ca5509896214448ca5507a10a20943b687af0956155436b95058b9614baa81c3b71229443e2888586a0931a043338d50936319aca8149a78a96443a17cc9a705f219aca8449a78736499484288251f5e154c1cd9265210a20947d7822d24d2185c30982f90cd60eec4d349ad948628cc51385550c8628624d3c9b1135a3ed44d385551342190e258950a85f30e6c1e382d30d02190c3dd87530c6e12a4339950506ae412417c5505aa120e6c34083c705a618dc116950724d2184c30b95050952290c51384ab1432542e2889310aa130eec1de88fcaa0f0e6c9329085104a541c7d7855307360f1c7cc8a20aa0f0e6ca82c681078e0b4ca80d5010c6d412635181012091540e1cd8681078e0b4c32187bb279d54062548fa0a9ff104c280500b819a1c026a8c2d3078e354435d900b26b5099611982a684ab095413285f2a82f505c1bf44438146110c23654fd8bde0aa2a7dc143024d53e61fb9306a3e30d5c8f854f7846e0b02a77c53128db194c370535b9aa24552805c80b0b9a3ec4805428b83ce0a2a91cd4ef0d893556169837e8b930b4c354815928ca51b49ad4537888e14dc80b45c3a472170c2e48d550d713fe63098ff8a9eb17e435c54f3881e0fd2a78c03f007211baa68d4d1268153be3258530a9db086c15154eb828e049a860c61321814d6e9ad837ea60f4c1c9bb54e9876a52e2a73c1e70b413ede2e985cf1f6e1ffa91cc6a50fde42c440e8811247151961e282d302b25192a72c67b0fbd3eb67d68764a9c7184c3b254e18b2216d45a554df8bee0ac48ec90dba1b643ba3aac1cf23b21d5417d54dd87aa40429b0c2d1045a073c1be936105f5494e1e5861b045e494a175c59905d61a82a6dc6f5259e1b2432585dd0a6153662fe85fb12354bee1a992faa9af0df4a6acfb10f91534e0ac86ab239251943b4946b0a5d534640e876725d5533e2f3827a83ef07dc1a45239a4721ae2a66c3f7287d1fd61cf87f4a9971bdc86254c982b23ef48f254c78dee424aa62c17f030a021c0b354c3879247328f2c3c923c953060b29122a8fb0b7ca3e54bf8d22198aa5ed4ad1fb24162a5dc1b7292552e60b28534a96f00f401d8312a96b0e64a59c6550dd14c1640a9108a59f1bd436351cf82b215648e785288c6f1a9c31b4d55a59e202a321c7691aa918de31b8643216242146aac81f260918de2e886368feb35543fa54b19882065c70a54af842e0b0282ac6af0c4a4152a56c6910dc94a0e03992829f0b05947c250979e5631040d48d58a08b08cc8224ead876e0b5c11b8ead0fc2076484b54ab8c464ca2a54c3b5171d529e0a981b6a94b08dc8b554a387b6446a97bc68125ed52863e687c2a93f1a4427b549d81a23222980c6152601526e09084bd01fd43ee34c90faa9331c7c3c754978936) (q (ReplayFast.packedGroup 6 0x56ae0649064ab53033c03d55a78b2216d20afc15f20e956964ab82b1122d568e0b8810f02f643da9e2c42f09a9002e00593c4a70303d49c04d4f8c3e104c6a754df8456537aad0c435259d567e2588511206d514e06e9452a14b10cc852523ba47655daacec9490562242aacdce431eca15a47bd55998bae2da2acbc4b10ce6486a7afc56d1ebd14ae2a6852a9f5351f47d4516d895645b2884c6050cce4c5488453e38bae4f8a98bc667262d5656311843d0915564e30e868f29195646214843309014f4e01e93d2ab1f012c0278500a8531954a14558d893611aaac5c69905be198aac4d16513d5561e26f84e31aed46b607691aca7a3013c9e854f18be2177ca785585887a0ffca7955838c161b2aac0c1651f2151e680888209f7f51e47df557f8936160aa83c39f1f31525609e90bca9231a14a834c438a7e4422121c0b7225a090a36bc18918850dfe2aa84ab2a0e474c1bf881d0b9a1b5a358c43d2921113633b86b10bd21134a4a557d8d061b5aabdc1f91a9d1bfe37f837ca59f16442dd525187764b3a808d0d123b11b4636890110c6a4942808d0110c5e1b42abcc3c7264d55de2fc86baaaeb14fc3605573aa361bdaab8c22103bd55be171824107310c3e33b8313061e087c8c5556d9ab2063c62055059f16410425585552a0a1d92ab5c68326453e4e25585550d0a3e4a73bc3cf1ced47ee3d791faaad3021c01744b98d6212e2ab3c677007a00ec188556587ce273aa11c67700d600f401d8069284516ce7f6842b8b6610ac2d84675a10219d2ab1c7fb2a21497e0dd925f243d1cd60228734aac30f749ce555f82b2470c3208528aabb12ac0ac852eaab70e843f59559a1024382a6ed15f29b952be2a68efea0ff19fc83f46198c32167a9ccc0d3052652ba895d12b27314fa633d93e8aaaf0f2c1e889b6aaab0f4c4e053e9a7d254428a4d1490b65094612980c504a1554eaa9857b0afa391aaa9cf690afe38c28add04122b5503ea07913caaa325748d88972aa9f103c2405065827a06c48328360a44319eca7292212a21485e194841322c2485c0909034a46b1b5436985cd246955360398077036d4856073812f242953762da8f7ea13f184c36a4d518aae427a3b8c6871aa11d262a987de85770aec3a48771074951de30d94dc9d5b1834756442b88562c22a30c64d0c8a51da756d4611d59552e2f386e8a6370f344f353178cfa17e498d45a18bf2168498b86b8a5bf19ec96f94e4aa93188c24055478902551621484148a474f2c84581710a45550e339860924e21364924c17b08dd3bde5658ef6a2830374165501fa406015a3e2c5051ee117063e2901f24921b543d7862f0b824502aa0c24d177954fe07a953d811a059a9f7c43527dd54ee62f818f1aed54e634287deaa6f15548654dd9839e3762a9ac53d22d154ce0a9807b2a1f10a42198482a7870e6c938473584121cd296ac42f007e01240698d4ca4b74b549e143b3876653e26a0c19f1a8144be06c82ca9fa30ed49384f858d52444c255912e87cf0f9c52a862d13e21a041da8a410cd23f44339951b122e293c96e81cb039e265c08b8faa90033e144004fd186a641e47e843e78c5a27c41f3925b22ca28b429f8a0f247e18b44f88681122e2904a8784c123b2072c4cb9531875a0b5ca97c1172a5319dc189550f8cce1ee4868881110063e7c3509529132d496e35a8a3924b614f49628a2ca2cb05949e543e78cce18b44f8868107ce283c88488110f764594a87952986a641e2a87c6670d4146162ab90caa2cb199c3408fd10d4141e61d68fe1822e1a2e33b918487cf1ad4377866707ce543c35c43e78cce22ac453862d13e21a0418b8813102243443ec87bb279e1a7c35089970a060d4c1d683e7122e1a2c2ef911f148213040e5830b02de3ca41278bbc8d1718b44f893cf132e0eb421e86b31156229c345823d0c4e41e475485f28d174f3c4cb862d13e21acc45588a712ae1a2c5248fe122ca46521f3c60d1d5a459c31383e6a2ef08f48bb53058f5e4c12864c4c1219245a2a91c3f702021362a87c5ff148153be26984b508054ec60738706a5f73ed451645d588761752316c2f90c5a4bec4cb8a4f0f06543c40852fb8c5a199c17c8a4f0bf24bec48b822d0742420a97dc62d05f2293c08b8677076e29049d8835325f60c3a9d8c1170cee199c34092dd03960c4c97dc661276118b617c92fb2a46290417c8fd10d0219a431692dd122e073c4cb52fb85f2290408b867705f20b4c35586810b1a19a452a8a4f077653bc25486610fde4bec187552385f2546c52a523ba4762042a90c39f132d4ec617c86810cee199ca778a4e9f330f347cc4fd58d623f5252fc5f914bd476630191d8a53b012494e52398dd648e286fc1c1276120061da8165072e193486f8800a573011495c51318cd244c2839c64d20e51e2e21a85bf00e2129a316c2f9149d11662fd84910f161f3422c824d0c59547e03885be88b310ec29d84588f9f180c8ec81cf0f9d546e1de94f98c163e22a77c117232a136428194f8a47353bc36292390c8a179437054ef8bae1774a7750b18bae41627e8c357132d1ec63058fd08ba31eac3d890b1210a17441be55198dc23f6437254ff83860812a06c6eb149946d61dd951aa1bf1774365504993223ebe49182b111f926b61ab89228b930f142e4488d8b1a) (ReplayFast.packedGroup 6 0x4b540c78a94950b034caef47778eee1c02541c0e90e0d2a06271850e94ff012caf447558ce21d52085c423092e429c28740afab4e02ba059c1b121520ae2057c10b0cba192426a810f016602bc5408b2d007e012c32e864909aa57c432890f708f213dc9c840af965a042c216865d0c9213542c980b30096100caf885d9015e572436592750dee2d2a059cb2d021610b432e864909aa043c08a91950b26100caf8803f0bd6165453f80af0166078c87395a3249d02ce0828591165a4d748068ae315a24d7caf88a93165a57c45568105017a164c2168403089e00fc2f085910b2a1ca43878705040e2c04542804d040200bc03d80e10166063c57c832f158d29fe085865d0c921354087811514fe2a06adf8aa694ff041459695f10cba192426a859126ba40345718a7f154e041406180310b222cb4216935d201a4d7c2c98403089e57c401f859500920354017807b00fa081c5704a7f94fe2a04adf8a82951303240618a8895c32b445704ae3ab722cca568c13f02622b42570c7010e1a02745408a83830e2a0a56bc4e31ffd2b36023804516052b0e8618a36953719a492d410b82162a9caf68b2d0bc217a42ec859315362b7c0b7846d080610942424aad806a00c45434a9b83120412542c20720522c0253dc0cb26fd29c60198035155d042e596810b14b317842f484808caf1154501410b809200fc328865d0bb216442c98649084a403420184fb09aa110caf44105965a538408295a70216195c52c8a71084a11e45664a598cae29640a58a7b159a01e408b837294f7052c06895d694e3034432b8a59029629c4aeb8acc94e329ec32b8a5902ee05d42168a7094f7195c52c81770c9217643658a8514f62b32542c5810ded29ee0bb804901a205d453d803f0b2a164c03c82c1021e02d40174a7b8cba465499d4a71a45e2cf45a08b1d16462ccc59c8b11152605041098047019a093422a8fc894b357b432bc0d102a615fc0db4111810a02340c1410bab4e0414a708657165a042c2c08a588217042c5388111036d29c632e86492be904462c9807315d5042e56b8a70820b195c596865d0c922a6c57a8431021656c453d810521fa1352082cb2d0cae2a6c0858af508624b3c5738ae504262bbc0668aad027200cc2c984310806012401f85e90bb2165410d822115c62b849a3804502222bc42368085005e039408287210e46419c9c68fe5063e56b456141118a0657b2085c59315ea10c42018049007e17a42ec859509962bc45428aef08da108c0678085005e03b40858111158641b49ac8135040e089c10d822515c22b9c5718ae5006a0c7c0dd80cd25712a162c98af509962bc42188403089e1644af884791f8e56c454285b915da2b9c5728af3040e011c20e8141265d51be024803f0bd217642c9842f02aa100cad4846ca65f03147e450fdabe210b4ad88af3150a2b9406285930806113c26595a1155a2b9c09c809f0e1e1c7c08482e926b24d1a579c595048e55c4ad74aeb880617a42ec80df265d2ba607f95ad09012b362f4865d0bb2164c3248acc95af01245534acd880613540ba846c951b17dca374657815e2cb401f865d0b2a164c32495fb151a2bb402784250806113cb0295f1093a2a1457986570e5206a40d6870f15862bac3b095ad01ea2bc426a9195003a0454ad191ad2676078c573807b062e2ba40a0820706c12a3659685932c0a10b4af88403089e43f454680df015e19743248ad7159a012c0a28a712bf92b5e394870f0e3e066c02b8ad702d22ada87ec593085a100caf880df015e00fc24d95f70caf013c328865d0cbe195c32490f7021e1354ad690fcac0b02bc52c56038e22026ab00c1532bff037c9f355fda7ce13529d8c12f276157ee05784050bc217a424555f9828a06daafbc65d0c9206dc0b495f582a61352af9c3a10d814f1632e85930c924f142014a71821e29c2af8c5931feb10b47fa43598cda17fc1ac55ef828a47d2ab4c04b01ea55a2af6c65d0c92135252cc5e90bc2121a48ec4292b59246e52c815913e513f6025804f09f9246648e8919123557ae03c851cabd303b480e55bf809256faab4c5950b2600e4ab455e7842e0a4c81455e58102031404d55e3854e0f7aaf0c7fd0d3d13be396871d09dd577e14a912cabbb09249bd55db88aa027aaecc2f5020957462f485d904ce5742aebc581036d57560638700a017108c80555d382a64232596d5a7165957462349240ab9f093c90f55cd841a0c7c0f455cb9446073c4854a71807629c2ae4c03b2b45571e0c78a98ab8b061c0c48a96ab87012402682aca03718ac80d9576960f2c7418d8b06ab8316442ca8217040156fe01d85950b260234077802ea33f05642a6853d233d56f603f9308ab4b569452755bb82ee1352917d22f167956e620e8b3cab6f092c7e455b5844650aaad9d56514a53aa62f5865f1d5153568ec94d525d5568611395a0ab630894967552194aa54844f84a7b8b22089c7ca4a5d94ba29eaad7ca8515ca092c570512ba2561a82913c65d0bd6197c2ec85950b2609e40bd80a102e6489a574cae115ce0bbc5744b31854e0f9257cc21104262be2597cb310ade2cbaad6c5910b2613c420a4ea99d520e5a3f9c6510cbe16442ca834b0fe64952538c17502d243da52eca710a7a2972538ca710a82296a0afc5950b26057a1acc3590b2d))))) (q (q (q (ReplayFast.packedGroup 6 0x136255bc069007600fc0368ab721a92b6e259803b007e19cc26c4ad980d200ec01f806d09a63e8c28e4ad5887a11ba567c58d21651e6e255879b23412b361268e50802f005c4534ab78962147426947a78f4e444a441c03b007e434a00cc5f90d7d005e0348067007600e400c8017007e2b34441855d113e06dc339817d030a13641da8ab58966059a441cacd156a00ec01f84d30032005c441889f24722adc0b38acf29252b3655a803b007e134c01c8019002e2b344418ab7159e05f4568cfb502cd2b3e2bf945b2a312b362ae86b5007600fc269806900da2adc28e945b0dee52f22e9d07d0ba6557a562c1a30336341a560cc11033e2f5a468c8d128252aee6e882f51bf52ae633084d8956f470455ac03b007e2ace3228ab18ca61362557cd81241e33fa555c69124792aa635a86f6954b199c98e486390c6213c1ab88ec919f230c2aa88ce90a722b42aa88ae909322cc2a588ae908f214c424854b108d2a8e8ec839d21b52a8601c803f2b19111e7da844691c300ec01f851109a5232e1de88ca91b70f34168839f26b5234633b82d5296d232e119860b26e9111e223807b28b621f42ac88a6888f516c0258049009e23447d9844711b6155c2a688cb11c2144427c48d7809a012c330865306a1234e02680490be2179415648d1809e013402486271f66111c14e90f1055a0abc1e0855911a6235c96588d0953f011468e8d6320be35d254cc4252a552a560e8925d27292a2e4ab8a89879a24ca53fc17d02fe09cc0564a7b898a133433148078d26405a399c6130bfe19ec3ef882109124b7c868930e8cbf4d6457a45eb815e0fdc32e864909a1178605783f70cba192426c40538186014c2f093710cbe2a4a029c5e1019602e405783f70bd629ecae88049010a579c5908b0500a61ccc56c8a8303162c9a399c595243a2bfc05783f70bd217649a28ab926f6091c23480ac80a7032c2f580af0b2a178490e8aff167229ecaf38b050376012401c8085203a03941fb95d100a2014c05c85910e661cdc3908a7f159e4a9418b831f100e2c6253fcb21007229fcaec8ab88bd7178432f80bd154e17842f595690cbe2a62543c68705a60dfa2f5c0850bc2197c2f5818d15bd2a0e14a80b68bd7178405c85eb15b9197e21a95b08bd7062c05b8295165117860648a890bc2064c58745e1958a55a456a818d161d02be0578105ab4e2d02057c105015e158cad38b44815f041459685e12be2197c5448a95026e2a0c2f593d9020a2cb405784cb0cbe2a2454a8137278a113c38e800b02122a2c17482f326b22a1a2f5c105165a02bc26585e12be2197c5448a95026e4f1422785ea9507041459680af09961784af8865f15122a5409b93c5089e56842f5ca9327b2002e386871d001602722f0c65f165a02bc26593c50bd217642368a9f2b4e178459c8b110bd6084c58e45e18bb2569c54f8b2d015e132c9e285e908da2a842f085eb9546011c20d8a828bc3197c0578b2d0bc217ac2c88595040e4da4a37820128e607fa541c105152a04dc54193b115be55a45694aa3965a02bc2178105166656b454c4aa1ab4e2ce254fc65f020a032c0648b0c953b03240d84a958b2216d459680af09962af232fcb2d015e132c21795b1157a041409b8b2d015e10bc2ec84cb278a17a432f846d2b62038401f8a950e1e1c7c084805705d22bf49a78ad30096353254acb2d015e10bc26593c50cbe56c42278105007e2a4c54a872915be2a9c024938115332d140c98ad2952f158c5a24a9581864ebc538d20327e9197e59680af09960414af88a710cbe2aec2b78ab88cbf29c45548173020a197c54a856f154a062456d4a95820a2cb4af88ab514e1197e082813714e22aa40b980d9165a57c4057842f099600fc32e865f00920214af3901d01ca03fc0a495ad00f62b345978207044a2a54383841b16712a565688a71955205cc59695f1015e132c9e2844f020a29c40658b3515722b649d787250eea150c2908b3694e32aa40b98b2d015e132c0828a97155629c40c48a9494e3165490e8b2d015e132c54b8aaf2be22ae4554817314e24f14227842f020a00fc32e865f00920214af392d5203a2ac455980ff008a082409e95ad156e106ca314a97955205cc59695f1015e10bc265803f0bc217a432e865f152e01240428ae920392a5e554817301b2165490e8b2d2be202bc2178105007e2b846a68ae5152e06245608b2d015e10bcaf885e10bd256b42424a97820a04dc59680af085e2a7c54c8aa3153a2a5c10895ad1542011c20d8a8295cb041408c8ae495c304140258ae115cb5714ae34ae1820a2a5c0c48ac09553036459695f1015e10bc01f85e10bd22aa496a90ab1a992aa60828aa915c215bc2b48b3e95c7106c8334ae1820a2cb455495f115692b4659695f1020a032c55acb350ac62cda554cb2d015e2aa408281370b2a48742658ab502121c8c3b180d92be22b4402980cb14f62c6404295e706c22c1418d80b7052a2c9a568cb2d015e2aa408281370b2a48742658ab5158f0424556c71d27b12aa659680af0996165490e8a7101b257c42178105007e2aec55c856f01962aa402581492b5a353403d8ab71566081c023841b29292aa60828b2d015e132caf88ab901962aec2b78595243a2abc5548aad0fe62ad455995c104222ac418f9064955b041459680af0996) (ReplayFast.packedGroup 6 0x2264034806b06e20b1431d867d107a223c1e0861d1f010b161a9803911a20e6c44c82c5111219b491d8892907b00e4468839b0fca219400b8835045e0b14444955906ed20a68408f8e8fcb218c01c406785624ffa01ec66f29e900e601d88a7002e20d43f2889305620abc41e8067007200f444f88290bf209d4a6183b110c9211e2fc94c2908717e4418c3c3239920be1d882748fcb224c16287e5107a005c44c88350bf20f043378615239a21941ec885506ae1a0498147e5907a005c9a18893106a215444c930111111bb61798dce8773155c86b42c580ce227a036ceb51736093c72a40678772005c0338039007a01ac46882c904ea01ac03685bf002e20d4444883d10520b1444943b987760ee22ddc5d70dc10ee61cd83bd002e20d4444883d1052537c44942c5802e019c01e806b048e0ac40e782c51ca500ee44c867b0dda20843e6801700ce01ac164803b10d6186c01e8893111217dc31582b110520ee4a2e9021107a21941cd85ba8ddb51dc435466588aa3aea300c6771f5516ee1689252807700ec44f43b9802e019c03583b90592517201dc5bb0d6a1b34033806b00da00ec22784a70dda16fc425403f8a8212447b2403b8b7600ec4498ab71176199433b8843116e1ccc56c8848807716ec44986130d6a1b3401c803f00d601b4235848d0c024a2c3768ab70b7e199433b88470bf200ec01e862919ba39bc3f282f50df655da300c06d0b761ad4366806b0dda16fc7bf45bb807200fcac6803b007e134c28186010b76220c4278853112622ec91088b68b773ed433b86650c02224c01d8039007a00fc26988e10a0620bcabb839b10a616ec45d884d29e23e7c72f88308b7748842dd4853807200fcac68852905f224c408880b0f763e2c417867b2a22233ca72482f9126184c463876511a91806300882e8d7305047ff46019126184c35c806b00da16fc35a803b007e134c4708503118e180446146d187421b42435c0171069218e33b90dc90bb1f7c80794f490b7184c315480f80864ec2404cf9f06df404440943238c2617e4991401786de2384417880f002e202419188770aaa435c44f484f807600fc258851109ad21167a58bc308ae3df2417cfb510f9180630986010cd219ec01c92212a224c1c2aa88030ffa1f3437d86291886114c46485111771203e01d803f06de134c281867309b21984254959f15b6202443e8889112619a42c680170cf61a9c034806700d601b49109511088e15543fd9423108a4bdc42e480991ca0dbc47088c70646005c01d8039007e1634300880911da19cc56d84d914962354254861308763e1c2aa8765103a409429788cb02ae20c40c1822d076a21ba404c32306de238446380170cda3ed4a9b88d48d7310ec29f913c86470dbc01c803f0646563445d432386de0c8c2ddcaa1116d0c8e1b78039007e5634334858d002e19ec40485030a22558c45680170d4e3e2c3c38fb5115e214c25590630da641dc3848119078222e416683231de6216a1b7c06b00da16fc1b785bb11122b8400b867b00d2019c035806d0d72111c940880f11711ae61b785bb11662b84444801700d2019c42d82f910d620bc42188e3117a1ae429e88af02ca52ea35cc5ff0cd21ae440887bb27f5212e01c803f17863d2c2298f6a905f0b5ca1145bb8b762b6443e480fa0ee19a401d803f103e1eec42545bb80d201b44448ae10b76202428e85030cd2005c33d806b0d3e1fec7c5880f11ba16fc8ee480f802e156483b4809807600fc26945bb9012005c2a5888915c219ec41785bb07822b9a2ddc82f101214ec4448ae10cd2005c33d803b007e01ac036880f15d223142dd89a7109e1a7c350850306a621b426b86770ce65184431486d802e19ec33084b1283621b2427c0170a962b8433d88890d9a01a401d803f00da200c3fd90d122b64764254884f09ae147481f8b16934f444c890907e918b20bc00b888915c2152c404853b0cd219ec57289a722b61ebc3fd882320ee223c83f88c495cb005c570867b111212a425588c515ca41dc4474ae59042207c86887bb15c92ba6417801711122b842a588090cf62b9e3698821103e207486887bb204a269c2548ae58cd200ec01f91d90d3e140c26b884f8cee19cc42748c5802e4774940886d90da0be442e480f905e202400b888915c219a433d803b007e203c326866105ae135c281869f100643448ec883c901f446c1da889e83f747fc16e903f03f61a5c407482f802e2224570854b11d22024462882e91d31804309849125865392462c8cb11d1202600b854b11122b84334867b00d601b48659015101241dc2df88c495c3005c366836f146a238c45d806700d601b452585bf094e1bb42488f6a95bf18e43ef48e789224c52471c673156d0dbe00b86cd15be1bc41b748c5918a4774521484b8d3e140c269436f80d601b42df8adf00d200ec01f836f146a23b42698f7d0a3a14f47d188d486df00f4035806d0b7e39bc01d8cdd15be005c33d836f11d2238c2ff8ae115ca212a1b7c03d1cde00ec66e8adf002e01a4033803f00d601b457388e70cd2134c55b85030cee4884223886306dd2b9e00b867b0bf22b8441e8ae58cee2ada1b7c01700d2019c035806d1e124b7c223836e95c3199c17a82f322552b7e034803b007200fc0368673266a134c26c846b096215ec28e4adda5b2)) (q (ReplayFast.packedGroup 6 0xd664a5866906b2255437b94dd12ae19ec91087330fbe14144918821103e251c33b90d10f7612c4a894359929617dc334858d106e20cc3398fb512921aa41ac86f50932140c28685050a16251c2589311293e253c2da84050cfa18445a2859f16061f543eb87d9059a1f1c3f3870b16161664314862b07da0334248820f227512664a586b90dee17dc3348573128e19fc4d3907f1196251440187fb07ee182421e87cd0f0e11a4273848d09321014314914b0c22253a2b9c94b0d721bdc9f883c10ae614ec4a292712a3651d48104573929617dc3ed894509223eac2b986110f82253c3dd8fe52a211f6e31186af0c1210f459f8f790be6401c2da46b98bee0d644aa8aa5218a251a1acc359266a25121acc94d0bee1aa42c6843b06b214fc4aa91b52a3640f41da892311e624cc8ec822d0f921f6c7388613129e457c4ab4359929a17dc3348837106623a44aa8c4321920d64409881107f21f343dd9011203a255c33d900f2a4e216c35095110926083c35c501189222a94a939023128d23a64a686692022252c4d3894711d2152c81148e98cd2252c4d3894711d2408e8628956a02340447be501da18a40744a35021876a23cc49194d5126540762ab94dca01f10ec309900f0ec940464a689510b6a457c4ab86130c863ed499a8947129225143b2843b201f503c4105007a062104c0fc81c322853f96340867f125607e44a34fdbaaae24ac1e389329f9b282415889449f9701340de84be8dab152c30b86d30daa1ebc8f9430d85aa0c323e9c3cb2421185e2a5882323fa185c52286d50c361b4c34287d312a6272c81f8a1a9f8f19041bc4eb18776264230bc6172af9353e0a0938e967b10ec621853f200d2ade9d680ac83f31a5c30f948d1a9e47740fc821b156e2cf4224940122c12ade8ee8d4f043607e420986970c3e523475884f7065204840a48b2d002e122a00ac045002a2ada2d5c5ab1f853eae2b994a10c513ea615894348bab1aa42ea459b8bfe166a226c44b0899166e336859a9f4b00b40df944108053e064ef839f13093d069bd82f50e6e1c842384ef384160c7c17892b2802f005c8524ea9802e3aa275ec017244d057e00b815e889b005c2264ebb802e4f42759c0171f513ac600b92169d5b005c7564eaf802e54ca400c0171001397e00b947c9ca3005c87d4dfb802e5212251c017094512fe00b84be9ba3005c7584dcf802e428a6a6c0171a99358e00b90229a3b005c7594b95802e4d225c2c01722c52d2e00b92129683005c8d94b3d802e43e259bc01720e52cd600b90f2965f005c8564b2d802e40d221fc017087d0b1e00b82c69653005c80e4b27802e3f6a017c017005d01ee00b807a95af04d456b4b219642199476384531d79199622b866496432e545c9845117212c3e10582131cf12c361268249170926c65d5824b1cc1197632e89b1015d2c1600b8ea91529231e9e788c70ff52c0e35794be96030aac9cf4aff8b1a19c416787ee95fb197432986590c964ce2300c01707563aa48b382d70d6619dc08b84a520f2180426a8663043e0ccc39541ff8c4a18740ff4af9802e10cc8434af3a136069c0ca8d0a95e304d4271810a95df180ca0f48b3808e22ca435c15110d5002e061800a86ff1a141bf4aed8cc250a239ac0350e691d563018754847314ec11c4aeb8d6645da544c3d515112a8e1168aa295d3181caf94ae78b2a562a572c20924bd2b8e2ab91a08b43199c2d048c9873a2322570c66911792b6e33b8fcc88e304bc238488f8332223a56cc4192811025e224809680d310a40344a8381a62a0a0fdc3d703f52ade10493e4897712eca794aa18976561254fc2e129352a5633b8eae821b19dc08648ed8cee4bca186c677061923960218a9e91c719dc9ab48e18cee44c246ec3c929a52356335947091a319dc7d248cf8cee3f2a3e7c6710f9d232e3349306919319c49b047f58cde1fd2463c66b25ed231633591d4918719a496e48bd8cf6501204ac5e9012922ee01b93b69173013486648b78a964c8201dc017086e0894856400588a60024387809d000a003c01d48b381962b8a457c8af1c3e391c0d68c14915f22bc79e819518bd22be0cc8197188922b637d876705a24b1c2e38376894b005c25283ab0cee045c0b08fab03b20b1a453c351069203e4a0e489f875e2e3a44ccf971475224ea7290e326ed12162eb85dd09091dfe073812f0efd223e024804b032a06445f348898ad638c2441c49b222a120c986928690fb0cf4331487781ea4c4c896486f83762a52436c26f04b611f213ec017009e40d413e43118cee0c42435d367036d21960688fc490c7005c7fe9052909b0b544264855849a5792429c01727dd213e069912d087a0a62426c69923bd1dde018877690970fac9eb46f9806202ec37c48498d660b5c992483d88664a4241ac41f1e81205e0a484ed0a391f9633f85052a211ef6046881a8c7710b42694279828203347ff42398922444c2a490410f7a5432052c60d0472029413c43138cee0b6c18945a582da051407a81232bde4cb40468b8f1f46059a04bc23f016a025a162c76d210a1ebc40b852d0b8a1afa13ed247082a1694243406b802e012c863406989e24cf40158414807700dc229841f227500e62eb85e704f9005e3f28039002e20d4432803b2ace0b3416a883d0786215201dc03b114e) (q (ReplayFast.packedGroup 6 0x2afc638814521510a1e1098011050e04e417481090e461dcc3b187210e22045c8428363074e0eec0bc816d15522c1c8498fc30622195416c86e30c4a0812583c6f72a1206cc2c081291ad22db467893f91ae52aa6ab286ef07a63cfa1d3c11705d246f418581e90cc23f0c6ab83a721261d7437b951b1fd90e9e31683a70d6a1bbc6bc4287822e31c465f8b1f17a207a40b681a118f907a60a2810d02450046583801103d20b548de816d1b5a067c78241e9960e004473d8117196e0abc73981e91dce3c2483c83df0502045c65b80570e421d34782828702da067c6d64287a37a3b84330875d050e06dc0a99194850f02e406b82b9049a2e920f4c2871dc206740b68dac80232c1c00880e7055e39cc83c82e925660c5c18e831f1d0a07a474b8b07171a2c721d4caa907512e3674a816d033e364a58ec6dd160e015c391877320f20abc17491bd1cfe19841ef875d0dee1ad4a3a951b1f120ea42ef824d054e49045c6475d8afe46520f4c31707c500460f48117193a2c1c1578e7305d22c740088cbe83d3045c583811905aa0d348de869307761bbc66e4011863e04cc17483610eba1cec3939079022e004466e8fd719b1004600881e920170a041ef4fd7826604742a884e1138615fc6694b1d963a32ec0b68d1f833a31f2143c0570e361cec192828703d206740068dad02d62e9412680c517792c76099831f1fae1d7439d82872b9a00340ce8c7d02d654945b14b07a0f2045c5838cb718e22c7408b8b0718e22afc55e90a5214e421c66e4b1d828a045c64e8abf157a0abc58f8bd105122c7465f8129024642cc1f14b1d87820c6c151892a960f426c18b9079055e2c1c6a28e7b163a0a1c1e08b1f05460f144994b1f828a03440db950902512c1e84d831700660abc739907905d204e408487230e3a1dcc58f8b07215a357c1ef8d791a3e011415782e90dba402c37b86b528ea546c1dd8f891aae177c1d482a7049a49045b6500b8afe16046b7900b1ad12c1e3578317160e0c6c68f81450252048c859c69105b6477a58fc31720f242cc18d83e3163d42ce74b90871a3d426e1578e7320f20ba484d9085163942b60a290ab02460eec08650ab828a04a4a8494ca963f357c8438f3e963b19dc58e8b1f1dce35140a290a521530f8c09481230d224af2852c677109a0d0c6c7509b855e39cc17483c1210a351484d90a5214f1a4c16a8348a14b051458e907f1e11428e387871f020d426e78490878dde1bd41dd9509021a4c7a842c1392562042283fc677024604a416d84b72a122c0c37a50739926203c684506d885213c40a4851ca0c71abc35686f0a0a74a347ba856b1ef5407e1319456980301140208c009ce739cc80f820b1cf5407e7508e73841a084c7394e7d9cfa082c7514f47866253aa7a2c34f015939460a48eba99730b747284cb38a0a2b8a576c2e515d92f9e6738d81031e2fda557caaf0342062c0ce8bd6955f2abc0c4818717c121f6276887c958b2b045628187031a2f9a560ccb3158a2b02659cbed19be06a46c44c998922241a5ded01f01352ede09c8706976732cc65c8c990ae6329a5c5c1770d8d114e5c58453177a11445d9445388a611547a34b8b9e8a2edc22b8f649363107c002406d80da2e2c4d8503f97a631fc0cd8c72a06b14ec8db502987fe00ba811c42d094d20a6414837ca04305648208fb123223e322e4c68d095614fc2e4501d8cee164434b92f0950f056454350118b0e160c429c15101be214a803c4ab0aae14a2368c22d0da1400e309822d074249a21d5c3ab171d005e02480169fcb516c37a478d843a0984165400188a2107c06384970f1e1e343bd870d00024ef27d5c64d0cc21342154c023016d024e0468093055108060a48219066a3aec10090031a2a16ba738c03326dd397607a941c9b1f4af498f4d7b89a610f49244d558cee45fa562c18915892ea65f98d7b031e3382344c58d05a21aac344943d23b12c360128b0c974f43fc4dc8414970f36ac63d82f31b1d2e16069807a96bf2e145af80c5194d2e1606380cd16b92e0e4b390b8968b012c0268346967f071c1228b0d80460b9a585d03f13d12b36026821b00f52a960e081e2953708b46aa49bb961a26ea546c4a1093e01ea537c5dd0bae0124027848a94cf2ea44fdc9fb0492093c5cb49fb959a2e1a4ecd2971ed126ee72e824b174d259e2a985510a9a299a49cc5df0bae570a497c037006a00c45c143c3925e27ec4ec83c312cd24be497893907a226ea497c3cb078e24ba4dcc02b005a0b9a4d3c1390282334247fccef031e2ff2474c983059e26e223ac29f08ea17ca456c67705ae0ebc61347718cde0e7c3b848378aa6427a2e0c3cd0aa605642e0483385b2077a3edc21321791d2e3a591948f8f01dc8c347c18442089c188478791fe0e844c1474b875a2e12385c2d1159d153e2a7855514dd1ae6a8584d48ae7092417788fc8a1b0a1c061820b26120ae4006874b0e7a07a2273c223043e09d224cc0c727e90fb61cf88ac86b30d641f689570dd648e480e894887db0d642ae86690cf6184c7da89490ce60fb44a2943707ee232c5469377287e03343e490d11f16200c3b286a10282042a1f6c6130cf60d642ae85f7106e20cc80789470962144432184d1129e0fdc54d88cb151a50fc0a082132a290d661ac8fb512910d661ac854d1295) (ReplayFast.packedGroup 6 0x31fe2bd849b0aba0edc1748173248236b463f4e638352305271dcc73031e2f4a66accd5199205f401180ac9c3b127c24d811729de46526dac4b72a7936b654e8ac09b27051c664411d81ce04726a4cddb1a122dfc107824b1a92203a68fcfdf20e6376c5bf8de3037649aa56bc04315ad33560a38b1e999f2b146e44c7f992a31cc0c38c7e999301ac1b28126997f243c158894c991f35e40c78c6098fb065c0c78d7498df373c01781bd2a512f460cb818f18dd2dae03f8197031e2daa582c16726620b1c5824bad9fba38ec714841d20e52e36a0880a1058d0206008808101be3f1408b801101022b1c0c18abf01be0544a84857d2bde46542698661085a54a410f807b00923dfc6bc81a918c12b1e06f81170cee2b1c219857d094e4d3405584d90cc254a4926821f003e5062563c117158d2c7618385a8957f037c08b86770b022c7455f9022963b160426984d9086612c494240818022045c0c280db15fa10cc0aa8b1d0102129c33080ab2a52493410f801f00f52c760088b1d0aba2e341748a9d1c912e36008811702fe061406d8afd08660554a848b1f163a325466d819318e52c7e03583650ec12c7657e8155086615ec96c808095fb045c0c28ac7a32a134c25a8ff4957f51d437b4abd921a0ac44a54a9d826e04247fb8a9c955304dc56345af822e16bc0c24a9182a6035c0db47f1863206123b1d1950cc21bdc1dd91bc8ec303d409345af822e19dc8de830b02fe1984043919509b216a428d81db23350e9ea3a8363aa36348a190d1bd0cc24b4c8ca431987761bda15cc2db022e19dc26c865d08c22b2c59b410d821a323c66a858119910436086857d0afe333a086cc8d0af63252040c1170cee06149a684d880230044040810d1c06032408b8cb7026e0ba4084871d0e5a06c42ae83bb0dee3c22086c32101020eec008810d05721bdc72442b983261bdc7bf410d864204cc1098081076e0eec0089079022e0ba42ae82b9021a324c8428057062e0c7418c871b0e46387438b876306c60e9c6c583df0542066c60943a7862e0e6c0ab817316fe0e9c97391010b5e376a1d3ce1d05020a8492c8c12821b0ba408b80110642157415c8133042602041db83bb20f2032454e90650e5a1cbc18b831d06321c743b0810906c632fc1d38c7d07be0a8408643a7997e0e6c0ab817316c60e9c9739101193616be2fc866704961fb448143a78542063c5e84321842602041dd801105d20c841d39085062e1bdc72483bb0dee35e42d7875d9b9a06347bf45afa71640e42589194874f004404083210776045c37b8cdc868b036c25343218aba084c17483210272421408483170e3a1cb454e8d09050f54241434321aa121574109811705d231c464980c920ca0c5c143cafd233a4652086c18917a1020600891bd021a198416a80811c0608540f4cd4503263c12040d1bd0022045c17481e9050e0ae42ae8080857304cc10982b9210a015c18f871d1bc61cb454e40818266084c33081170cee0ba40c284d901024d341908033210a015c18f87211bc63a244598e8c8643324c6668cd70ade0ae61098c9d19260c7cad542878022045c0bf8011022e0614174821300220a1c09c81090e3a1cb43908033237a0b5433081170cee465426c808127160ae20fac6f70dea07d47c442b99a12359406488b3036235a42ae934c8103013c0404287a37a0b54330810d022e31c410ad0b7232907a600891bd05aa195408b830b009a40047e185af0103045c0c2817f0cc2045c33b808709b20fbc6e74011822e0ba4008804d050e32dc0f4817902da2e946d68f01018a03a404081070e421c449b993f5277a092c22784551de23f0477d80df085a01ec0d984a683d3045c65b804d237a0c2c77086550cc20b5480082151f8607a455e85af1a8a2e9412680c5177a01f42088dce850f045c174828705720c5c16a91bd02da084c842830198fa067c66c42b9850e045c83c801105720eec0bc816d05d20d141d380570e461d8c390871107820edc1cd8133042642141b1832106320c0448192650d5617e433387ed0d7657944088a910fe21d72180c2e9050e045c83c801105720eec0bc816d068a19dc554874d0eba092c7378fc306023f3c1f14aa9809a198418881bd25ce025c163475d82f20eec5e1874d8eba1bda1d3c21316c631f41d3824b19364b9c150819b17a10e9e040900b26110d1655f80570e461d8c39087110266084c8428363063a2aa46da8bad074e3cdc062824b27ea398c22a8fc31e622c742c0909285730a1c008804d022e46f4086830b0caa198416c9001042a3f0c97385af157a0d1408b92e7050201343308215157a0a8458f80570e421d3480086551f8616bc10982150cc246540a98ebb01720ae41238fec963f084c65d8b6317a20934ade4345855e045c1a28182963b42141b194c715512af608b86770d722af255fcd1f197d0d1608b8677012613641f7802e850f084c00882e9050e0c5c8428344874f2eb4af28db4868b19dc08b865d157e31c442683451b1d0a1e0089079050e0e9c58e4b0796da579467843a782da05e41dd8677022e0e9c09c82e902121c843888b0707c642ac6bc4b1d8cee045c83c83a702720ba408487210e9a00cc109804d237a0c2c0f48661042a4b9c6ab828105422fa402080bf20ce105c92b8b6d157b50648ca43a7957a)))) (q (q (ReplayFast.packedGroup 6 0x335c6388c9b19a61154021820f049604d42118fc8860312dc258931e80b7276408b867702f2035c02d857f0dee51d4a8d80ad004a493433084d90d720e9a02dc01113b209341d4830107fa035c0bc80cd02a2045c8ca84d30cc212d425b9529043e10943898af700b6082c59d8ad71d1d2cee7e280e70aba3f8c27184e11ea52bde0738043101e4eac38ac41b1e9d1c4e2128cf11ae635bc07484230ad63f8c6b284df1ae91096027842500f50c061fe8117060231c21d4c24d0102004408b82e91b7e333407481070e421c441d48bb5018a21549b98f1b04960c0c73443a985d2020408b8ccd049a36fc07481070e4a1e944ec801107fa35a409783a900aa02fc62788650aba15fc7ae940b1ecd0ea60408117199a00444ec824d1b7e0ff46b4812f02f23c6c06b82e901d2041c39187730e4200cc0a887130752045c66691952512134c7ae8661096a12dc25895290e2a203c1058e8d15af38740de80a124991c5620b841d164e4ecc7a647138086054415a824920ce39a420b821f274601240cd8c4e87fb035c1fe857f2bf10ff60a89195096e12c4092424d802227640a88081022e05b40b583fd04991256af780f50929093633b865d05d22f0c66e80c51ed63df47968b4d08aa093404f870f0e3e11c40838d7901ca57bc24ac84d02450ff64ec801102a2136c0b5816d01021c4c1fe87150afe1bdca3a951b15ae033424a880f056a32644864495891e12545014ad79aae35cc5b68455049a241a38ac011010227641fe871302a2136c0b5816d022e0ba48ca8215096a12dc39087110e2a010c0738ad716762eec5dc856b15ed2cee0668bbd013e01f422a848f1c3a203c1058e9095ef039c5dc84231fc613845df4ad7819a0ad49d58bb9049a3c8a38ac0cd1aae2db41268cc689b757bc56b84b10d5a1d321fec71302d605b40a881170cee0ba459d8bb51e363d8c56b80c5049a35a402b8bbd0e4201f4006807f0e221cdc26d8c4f013e39a402480d108ae087c03d8f43082e1ae41fe880f096e31bc1058e8c8e2705ac0b682af022e0ba45af8b6319ae32ec666824d08aa027c38987150ee61e4c57b83a98afe0ea257bc11719ae334c211856b092d2b5e33b81170cba57bc426907e93b302044ec8e49022e0ba457b8ad69b17158c7b44af79ed615bc7be4ad79c922a7466e49d9822e2b5c0be89d915ee2b5c558cd091b16067c72249d995ee2b5c4ec801102aa045c33b817f07760edc17e86f70dde542428c8ab09bc731b40c38c7895631abc66780cf24822c9c441946921fe40345584af795ae004408b86770cba05fc1dd82fd0dee1bbc3578334914f1abc09286db25790cd6a848677050e48ac19a8339114e499a56bc9d90102004408b8af71c26378c174818506062b5a709c117030a0eec6d686f69bc72bdc4ec811705d206141dd86f70aba54249d38a9d1939331e5b695db1ae52eb67b381931ad12bde4ec801101022eb433b81170cba05cc0aa8e331926390457b8cc71a12015c390877d1bc6384c28e84b1109a136437b9447074d384e20b8429085e38a44258e249bc7045c64980570e421cdc0b98e1302aa146472281a918260124067807b164e087c6f195dd1bb538ee10f9528998f2bdc0aa8dad198e21349c54cc781ea1d8419c8cc69b5b54249d34d49a48e120a66cc677022e19740b986db01fa0bfc259942729892eb633b81170cba021c4ec801105d22eb466c8dad0dee418ca3a951b015a0aac426944699b3045c64ecc71032633625d6c08702e651445d686f728ea546c05682ab09e607d25d6d5091cb92b5e56e8d4919252766040811705d22eb44ec8117030a0eec64e86f693b3020408b82e915ae38ec6e68e4919ba2a740c689d89c772b5c64e8117063205fa56bc11702e6021c8ca84b5096e3874040811705d22b5c5d6ccdd1c76392256bc08115ba465425881172512134c9d984b7193a00441748cc7175a2b5c71dca9d1c7615bc2b88f6e9c773d8c2b68f5c95af333466b856f15ad331e7a381f4993b02042c24ad7999a31c46698c9d198e108c10584e310ea2b5a70ec04d18dd2b7606480cd1c650206008808101be2b742be8fc495bb02040088e1d15b93356432959495bb037c7e2463b8936100a24fc44f080508560848471027635ba040c01101020c0c1dd811705d2127c37b863b192a2b7410a8db48c77004424f8081077618ec21986f706062b7466a8e7b01aa38ea73dc215093e02041dd86f7191d38ee174813702121c8438884a7089e2f0c737824b2389335610a8011093e02041dd863b02aa10cc37b82fd075a045c33b8e3b002e0d9428e865d09622c0c1f18cc1032231ca56ec011093e18ec0aa8433022e19dc9a68adc842b004424f8081077618ec37b811719aa085473d48178ff2467210ac1550866045c00b8365102e05f407a82149cf705f468fd451115d335621981170cee4d3440b84d8999f333c562819319e118ee08b863b093a465463fc4d3096a4d4a31dc011093e045c0408c7f0c764b3418183ad077619dc17484d502fa1bdc66a8d1f1b6b2dfc0628d489a3f1bdc25b953d191d335664a8db51c7518ee08b863b028e045c33b806b09aa0d940be84b10ec131fe9a684d2893f00440408303076e045c17495090942126c24f8e1d0af605545938cd518fe33746d68d1f018a2dfa6d6c55d1539) (ReplayFast.packedGroup 6 0x2bf638f92aa80df045c2699195096e01bc18c8afd160e05f41d692cd02ce161400d8a8c960f161402dc42d00b52bf60378319232a12d408b84d300ee525c2014af1980633e40d48df490ab32a46538b5f18ce2bc4652406fa32a198408b84d3030a01bc181c3a7060601cc2008b34874f007c9264303896a01ec054840280df045c0c28afd09a601dc03783a70b0a1bda09ac1b3036a01ea049c093076e0c0c93d81348f8310dc28e43a9886e449a049c09324f62154049c117012619843e0831127120ea21f0cd8f15a9024e04982c3160e2c3c03a8677022e1ae48ca851d026a0eec37b84d927120c4416a90790022431437b83e11d722d8e7ed95b2961f2c1c03a81170cee13649c4831105aa0b6c0498135058641e40089509024e2c3c5b1816d07be34cc75c819d1b492d8e58781170cee13649c4831105aa0b6c58380752a12049c32a8093058641e4008901707c237e469981911d712c3e049813507761bbc58785b496773adc6f481931a492c762fc866720352c3e08b867709b24e2418882d520f20f7c94c4b07822e19dc35c85be93b305b456a48d1809208566198df9031e34ca049c11713b210dc46889d9086e500c08b867709b24e241858215012605e40b6809695ab36946998a81833e3b72049c1170cee13649c48311061608544ec8437150201d410d82250c4e024a54ecc331bf206246d240938caa196c1dd81170cee197454e80930c1d2a068ed89d8807f1d3401f853d14011d36501853f1441016e06d8b1c8023004402d927b1501169e56a84a680b7045c02d866100221f048ed8a808103176c2f6846c80d74384336923680b701ac04091b5076e169c08b867700d6016c26c801102da05e404b821480b701ac04091b5076e016c2d3c39b002241e408b867705d213649c4831105aa169c32a8081202d18867e689068b730ac44a945a7a20256941f08fdb0c423ba4660866704263fe4842424d991a31b40c78bcc81270b6c08b85b9049a05f400d823f011a0ae415380e31599016e0088a81086e0204157805b05aa195483c81170cee136410a809307c63f643704093822e024c0be85bf010a53b2049c08d0126169c151405b8022045c33b805b06211886ad98a51122627b480189ca849b093459b4215a712085418845b98e260936031824d0b7108562da8621042910c6389924084fb20e4158882c849b1884a46406b8022045c035830a842b1954218948d1b9e0fbc8a4408180220abc08b8677042a0204113824d07760eb417e83190dde09f421b929b02aa15fc2bd8fcf07fa05f407184b7096654f213ec11700221d34040424d8022020493d8303002108062bf81848103085400882af022e08041dd83b7150210dc37b857f0af605f458380810cc20932040c201076e0eec1578011150210dc37b857b042a045c2bf817d160e44040ab95090dde0e6c83c808106220b3432a82db05b209f458788299206241c4798913045e20a2587c2b11f9a24cc4a9822d105109f633b811704fa1362583c117160e234633088d0960f0eec37786250cee045c37b865d0d5e54241db907901021364188865505b60b6413e860f1dee12fc84585f121e109f694583ff0b7e4a3c0b3821b011a09f20dfc049011e06fc1634af78cc2465256bcbc718ea063c6314a9d847e440c1534a818022276608b919509a6198421888d18f8216fa10ac011042a49ec42ac1170e9b134c2189402817f02fc6064303822e46542698661271254a210ac011042a04d41dd83b7060610dc18c86ef2a12146c5848011022e0c44a8f82db05b219542468011159a0ff40318713248202b4013827d09051c4e16d866101462cda1fec5bd2b2601ea181c677022e1974008919509a619643308302842b004408b867704020eec1db865d042a0c443e080810cb20c0c1d4d1db09a50c0e3e083110862077c2dc8fa50c42093688088d1197d08560088201042a05e40b9811705d2198416d82d5232a0c642ae95090a36049c1268a9d1b0a340c0cf8e3086032c3c54e8dff1a06377c18f9084849b378c6464215822e085425a824d09a60ad62bd8318849b118c97a4215822e19dc8ca84d90af64d32100c011026b045c8de830b0cc2020608b806b8cee016e9c484d88023045c008824d00b6373403582e91786337406280e9020e1c84388937310aa092c73783031e5901ae4ec80d702f20204126805b1b9a00440a8811705d2337407481070e421cdc3be813500d63dac0668f7d1af2085410f8ebb1eae106c425880f1e96082c2178200842b3cb466e86772a5239bc330824926f61ae4100cb271d2d01ae09a82e9022e016c66e824d1b9a03a408387210efa1cdc4ec80d702f200440a8804b042a3df40358201043e5064728842f1eae212c7a542019e5a3374a9483131cde0b64124937b04023a5a035c4170836107c0358b271eae3d2c10f836509e24ecc1898d14842b020402d8f6a826b0ba408b808100b633741268dcd01d2041c39287a513b2035c0bc801102a2465426986612a52087c21281351ed63df47bb8f571af215ac09d8423150104d64ec83012329016e02d83a913b20044126811705d2060c1dd83030e9a0c0409a857f0ded04d60668135042a1c8438883fd0e26203c10782b51b2257945c447138846123c5dc84991b890ff65838b6d0496344a09ac0cd16c6)) (q (ReplayFast.packedGroup 6 0x197417482c3090a0a0432d86551b1e40fc5e18dcd01d2041c38d871724b22fac218c19f18bd0fc66e68cb11d9a30cc5cd8ed901d2428c3c243a780ea01c40db806886431ca424c8c2a85732b1c0ebc321237a15f457b40ff80de01a406b8179022e075c0d982b9232a134c33080fe857301a40d9914101ae05ac00882878afe146403d804b15a9075e03480d702f2529c8ca86611f8a46f207fc0b908022f7c92640b9874e01ea037c06901ae05e408b867700f2018c389830280d3024c05c811700d206141dd80ff02fa0234093806f00223b7c08b818502fa11341dd86ef03ae1b6c6fb8b3b033206446974215842a030c0658b92842b2dcc0638dee83af1abc62e412780c619dc08b865d0586121432d866105b62cdc6e784d907e2183c14c40ff822e01a40be80b900de004407f8215024e075c2bd8afc83af02e408b806902fa061407f8215050e049e07a8075022e0b0c24282d503ae54240934215822e01a40be806f01fe08546d68117030a0a1e008831915f90856034811702fa03fc07a80b900ea01bc24282d5024e542464a40ff80d201bc00880ff050e085405c806901fe045c0be8063012619dc1618217090a195433082db05b213640eb950927660ad65968fb283af196c038806300f2129c31381d6850f045c15a818483af198415c40ff81260a1c62640c181fe03040eb42878172024c008828704460cd2143c11717a2024c0088287066b1d846fb428780d201bc143809305d20b0c1408b7d01fe0304aa98d0303523032143c11700d21fc2060c0c701822d3a0ebcb790176303207fc0c3019602f45a94069817201d4038806300f2045c33b8287010a10c407f80690b52136425b84b1058e33240eb831080d303fc08b80b9050e10c4242806f0126004476f8117066a0eec03a807100f219dc32e83192a121bbc35788a725322eec1b28d9300d212dc95e84d90db23fec2404bbb8cee01d45c44a9d8a42150a07fc11701720a1c2189241010a0cd40b9807100c619dc32e80ff03ae0c4410c81c90bbe17bc2f3823b191103fe16384d901fe40a2143c0b9066a05cc5e48c7300222a741dd80750cee045c32e83192a122eec1b2828698e72f2405c833502e600445d447138e26198469184d897d3363460a819b1a152f2605c8117090a198433b807100f2136403187131a452e065e48c91034631d256bcac515ad0cd60388063022e0c0c3898b348173024c008833501722e045f494211dbd11360468049075a03d49d384f30899318e69981931db92fa608b87f09703045c19a809318c631cc64c82e917d2323c71a8b811a16390c60a847124061e1264ccc73017201bc64ad06d090531ce631942b00222bf2631c0b9022e0cd43f84b7d8162304c5be926117ba04e408487210e221e145edcd03035238c2447cb6b0ad215bc62b47618ec2063c0c98c2e8ec32f6c0cb8d2e8173045c19a8185075a0eec0be806f01260044a8487610a32146c024807b01a602e4a84811702fa4e9c2ae888f1bee0ba45544c5d811a01241d68677022e197407e844d82ce12cc2268530911f3214656819318cd1d8628d851918c63174071807b0096234428c851b01c601ec02593c1060e2c1c17486ef0ec22bc402586770cba223c0b38b3b096623b41ef4c5d8a360ba416182cb01721d842c44c4d991e39225f4cbd3192a063c639476185021bbca2d872b0ec22f440588c1316fa2f74930813902121c8438887851a0606a4aa940b1826e042438d871701622f8e5f4819318b92dae5f18193189902c65b580b097a3512c5e2cbd1178a064c5e74c69827a04c46344c638af650ac57ecdf91866065c76e433580de004408b82e9225e0cd46318c992482113c6528155002e2ef420b8ecd1bf232c476c8137021215bc57e4ca581263264920844f019e0044037833518c644bc08b883302e637346528bbd1d7610bc6fc8cb11d8a3b0c09b9396994b05246fc81871a653266008806f066a318c8978c9900de3294008833518c644bc08b817f1977347c10a4ca5802201bc19a8c63225e32644194c638632318a638cc711daa15a47634c718ade158c7644c638cee045c32e88330e561bdc8319475109a0aac59a4335a25e01bc00885190a362ef4631833518e232660b98a9c98e300440378c63066a146c1b882d50a320e9c03d8c6f81b6162219ac51b06e20b5428c8bbd225e19dc08b865d18de0eec0b986ef0d5e0cd45d44c6f8a360dc416a8519177a045c0bf952918de1bbc357869319b24e72637c57b2b323e22636c4e50ef1318e03785190a362ef4a84912f0cee045c32e801110660eec0b98a9d17772eec3774bbd8092033c03d4bbb97122ea65628ba8977331dc5e581a319592e263578129024a229c3498ffc961f02f46284b07a46648c46154431809210c2419c1170c770c2c41991bc80df465433080930022045c03783030776121431d86f71dbd18ee08b806f232a12d4269858500f218ea42accab194e2d7422a8854890b087411183108607045c71d91bc80df024c008806f1dbe2c3c0378093160e0c0c1d691950962196408b928909a64b3433b865d058650ac16580d301b205f42428b888dc7414cacd8f5f1c69121631286e31dee0a449d98484971312c49668b831efd0c0e8ca8661022e134c1818184961f01bc2c34b0780de024c00885b71dbd) (q (ReplayFast.packedGroup 6 0x1bc8ca84d30cb2198425a842d23161254a94935300f6235c22d804906420b2414b825480df0544aff4011812e024c03483b7048e004408b82e900de465426980ff0cc212d42588183060654a48de95ef03b2054409381b5084a04440df8b990cb64a7c24c849f08061c84032871124de0b1a0dfc11700d20edc03791950cc254a40ec81110606134c04b91bd02a203fc25a8127036a10940c19289259a19dc164918b0756025438c4111809204441634127a11a4a7c8cb840280df025c0348011022e054c0df81b50a3215fc0378cb1024e04d4025804907e22e6c0b58ad4824f0edc08b81db06060c4c18582d502462c9c093406f812e06fc2bf8519036a15740a9809300d20edc08b844d00de2cbc75d93c1060e0b240c1804900420ae4a1c84471ed23dec62f8bc1050e031c26d42b9876e045c33b9079237a059c330917d282d06fe04b8153012601a41db8677022e197400881bf057232c416c8183173606dc06883f11626125216cca91012d0ae6ae9809680df0edc08b80ab04c601ba0dfd57300d1025e03483b70022045c0c2817f0156029c07f809708664e7c25395090a3616bc58f8b27024e2a34037826311a1049e1db82470022045c0ed844d1caa3ad46998e751e8232c207fc0a101560edc08b919509a612d425b8e1d080601945c64097822e01a41db8185012e012430080ff0a3614645de81db06060c4c16c8107809212fca6240ff80d20edc08b8185014e02acab980ff00d20edc0498011022e113476f4097812e162404b85190a36542403483b7022e061405380ab02fe024ca8d80110cee1bbc357810700de01ec01094170cc246f43958cd911ad041e0ed844d06162c7c19a409780d20edc08b8185014e02ac0bf80112ae6025c07fc06f04c6024c0088ede80df19dca94830b0cc2055426c86b900dd025e0ed844d19760c2a037d17100f501a6037806901fe012433b81170cba004405c8107232a134c94486590cc212c42168abf024e04d46c7809713b20c0a093c677022e041c03480ff01a201bc55f91950962134c21684b70cc2196432e8011204611849d081bf15b60c44ada8d9315a9041e037806901fe034418c40b982f20ae2037c0930022049c76f8107232a12c425b86610cb2045c94492cd024e01a407f80d10092024c33b865d00220e9c0d98d8f00de02e416d8111030646f405b8167160a0f5c1b842db85d205b424285a905b6127c39087111b464fd476584551dad02e633b81170cba465432c92890962363c330809300220ba4103830302da12142d4849f0e421c4416d8da327ea1fc469487f108aa34b2037c107232a198408b84d300d203fc0688179248201bc20080b8874f041c03480ff10ca1d8a16dc0c70e523672083c06901fe03440248153020e01ec28c81b6820f049c07f804900d2004408b806f074e15fc5cd81070222060c1818dcf05b60b5c2258166820f045c0088093024e32c403482e902da373407481070e421c4438947f1901e123c7654729818e34a40cf8ec88e273b349fc8ed8874f01a40a993eb01fd049e03480ff01a2045c16182cb089a0eec05a8126850f3dac20d8f5681ff03fc0348117074e450414383211ba210b421984d28643037c0498011022e0ba4b0092cd232a134c25b842d0e260c840d98581084a0c1c394918b062e32bc24f871b0e4e3b4c69992791d891ca6008907902ce2b52190c11709a610b406f801105d2129c2278321186632c43949203093d1c4e00887130b022e6a389c11709a610b406f8011094e2e6c190d475022e134c3b186f302a2109466a431982a64f9a143c069074e450407f80930022045c174828703060c848ca84b12bde2e64389849f0e421c4461883191a5206a47644713893232a46538cab1796108c2b584db88aa42bc3c24321822e03fc143818300d20e9c8a080110642542410095ef19620fc45cd432180d2054c08b80ff050e060c1d391410cee1974008832109b62c5424a44998176031c6154321822e0044049806901fe0e9c8a08b99064232c41f8c4990e1e1c7c02b8d32864301a40a981b700e6045c1d386770cba418c1908287074e20ca190c72b109a147218cc7851a5a06a476a428780d20e9c8a080ff0cee045c32e801105d205b418c855d2a1206cc0da8287232a134c9448659084a363c42a849f0e421c4424283f117e630ac616845506410fc61f88d9d033634a232dcca9194e32ac2b58854863301a407f83a722820c6224fc057021204ec69543f18e421c443c283e19a5a066c6cf431982da0eec00883e10126004408b82e90632127a1f0c6f717350e9e034807100ea0fc41d383030cc24f9c8ca43a780d203fc1f880970cee045c32e801102da0e9ca8485810afa4654944865907c116a663b8c67033e32b2242cb6f172e067c5b3409780e2018c03c811705861214226866105b605b48ca857d094e025c59b43f181fe01a433b81170cba00441f883030caa198416b82d5232a4e4c10085a907c6113475c8edd035a30ca226c21d04460c2a1f8c0ff00d2024c08b801102da0fc48ca84d30cc212d4226449f9b9a32c407481070e421c4424c444d890a2e6403c82e91772368c07481070e421c4424f832087e301a40b680ff0126045c00882e9074e54242bf844d07e1126624c8c328b5323b4a8c44999d9a1e1476c444d8cee) (ReplayFast.packedGroup 6 0x22604192412a361bdc28c851b177a0af49bc4083aa1e02241a8855d0af6022c0b78173037e091458f8bdd0ec2084c5e281b10e5a1c7402b808302110c4e02b8312837f022c0b9816f06a215ec288855d0112041c00880bf0e2e2f74603944b05e203fc24183fd0b5a2bc41098301037e123c4c245af808616ba59fcbf9031e33a255bc623090e120c22283fd0bba17c40278ab725312cde6ef8dff1b0a21bc6eb408b86a215ec288855d01122b041228623090e120c22283fd0bba17c4045804f25322adc58f8ac515ae06c4396871d00ae33bc583c19717a92ade31186af099a13140878fcf1696397c17181c52bc5223e94c83fc8e2f3f9c7f7907286a3041c37b86732a360d440b7817309b24eec59a432989620ca21a8c6f70ce60d1408383510e2e053c0bd851d10671a440fa4717a5321abc26c86610ca612c487f848286a31bdc08383450d5e1b7438b951b0ce6197426c84b106a11c5e0bd83ff96d23e221a8c51d0556053c55b86c302fd022606c939f06a24a64044951b0dee14441fec623090e120c2228414811344bc1619457042e189404482ac86a303649cf86dd0db60d44a8d86f70a22146c22383fd07fe121a32dcdbd032633aa32cc037019620ca233c0430cb10ffe2228d48871738046be81a318090d8e7118c0b0346360a1a8c6dd01b24e7ca81424581922c1a083c10707fe028c05484c9085e130c008824502aa0d441fb80af0d5e1b6c59b8662848b041c94584630152132426184cb00220914288838b06c5117e2fc806a85374a64312945b2239091614d810707fe028c23180a90156132426184cb00221bdc3c88173076a119c28a836308be118c1fb80af0d5e1b7436d94410cc6071c122829f090d119e58f846307ee02bc21786af0a3a1a4458193f12b1e1b7472f9441167e071c146829f005e03945628ba915ae0324081871d0e5a06c4447818f032e33ba093c0cd024d0fc6178871686a30dac1b98b270d260d440318e5e8537041c00884cb09861324945829b07164a64288900d08c60e9a14cc29905850e9e054939a8717119c05583f7015e1abc36e86db161e5104331817f07163bda14dc10707fe028c05583f7015e132426186af00220a6c3488b0327e2563c72f86dd28820e2c0e38b3f005e0a7c07d8ac08537041c264842f0986132c28e807502aa16fc1ff829a817f02fc5834321874e0c8214dc12d00c2028c23180a901561bdc2db8791076a0a6c1b1d299201a4e6a14dcfef07ee02bc35786dd0db6510433181c7048a0a6c017829f0cb630040728c9307e248c4383408385e2020c003410786c614440839299201a10bc2bd8b538c462d469dc848095a333840c68d2e84e7061c0c881931b65041e26584c3085e13241b185110af62b4405083f7015e1abc36e86db0cc609cc0bf80fd071a4ab40838b3b169f013c2414b3b871a12fc0b34b3786560daa139c42f0d5e09ca597cd43031a338a059c0c901652b469208ad1253240342414ad180220fdc05786af0db62c3c331817f01f60e340438ad086270c4c0844b1f826e31a2589cd032aa6067c6c2427387ee02bc139825f277217ca587c6eb07020efa586c62329690e0635786db0702198a4ecc9d91c65140636c927686c71bdc21784c306c62a6415586910a0102fe06680be814f029c03d43fd844a0ff239ac133101e3204190873519052c166818c8d1c16375c7a08dde957f002455f8af695fb00dc021813322760024007870f013a2dfa46bc20f0426235c72d407f9fde01fc0998e0280ff010c0028af71c5e4e7c06a807f181d2bde01b87050e1e115c9de800f227501fe03f80310e0a1be438782b101351d363a68a3695e7366c0cf8ebe91a3010c698477791a23b2a15cc13d16421ddc01b800922761c3c00782b9013a2e4a15cc13d000a0ae45b7477797221ddc6cd4ac796e637ac67c8fe7017237ba55fc70f25512aee4688caf101e2aec5b3485591ae215255dc80f000a349a0f4c1e91c052abe7d0816693b341cc20d8e2893732a940f185950cc515ce73285731e1d235e18a8e7291a3107c76048558422394a419c41f21791fc66ea85731c111d8e58681668e532cb42f9471985de1c5e8618994812f0bcc04b41ff8d5e4ee420187170be600b410b81fe8e2f1abc9dc84030be626e436e83468df31be438b92588e272a641f792be8cb74d347194659808e011468c45af808a01045ec45a9883e032c2288009083e15bc22892aa89b7114424b449f96ca0014680449996ee4fdc6c144958422376a242c1331a1111365bd80051c41111e026821700f50c4e1898d0d05ea34d21f8c48d1fce106c9d98e28874f2aec17882f31ba50cd665b821119350c863e58c8705de3202183c30705e635140c78c3a8633342402b87210e223904609878516fd0c4e17882f31a1d0c4667a8cfb05de33f2183cc7d18350b6e008898a84cf099c161912f077e189410b823d07b60ab216cc0d12bf10ae65b9818716cd09565a88b6703362dba0efcaf3188a387c0c78d6083af08ec11981de837f203c0df804117ad06fe019936c824f032c6fb411181962c3a07fc139026e04bc67d40b98266001204bc13d02121c843888bb5013601fc627409380922e12037c307015901a65578be7032a06445ea401180d20edc33b81170cba025c00880df0172075c0c184e702a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a642da850307ee132c21793f1201a197c35892870dd219e41f886588d634a648068b528cb328d44658a2e8b6f16dc32c465f8b6a3fbc093cdf713b203140938b788cbb009ca2c465b801205f432d93f127bd196e004817d029e132c94c85b508d61bdca8d8659065201fa32cc2c30c4a1ba434882ab20f614721f8c3f11ece158c7b143298b6a151a18dc0090d5e1b6c37b8659063610dc2df85b500ea0ca43e046598ce60ed47c48185030217642628429871a198a18dc6f72a3619cc36d80090d5e004418d84c5021e148c214817124e23e242ec86630cb220f49cf80d50ec6516c32d87612b3a2af42a68a671ef214ec483465b9bee567455e8e410a76188232cc31b0dee10a40b88f890bba043c29186dd02ce023424345a988d62c846388a02892b3fbc10a8ac71bc910a600486f70636132c0c086c3092a0c8406a8428867751a47e781c5838a0cec173449580120c6c26586f708d6546c24a807f0a8f151c0c3818d1ae9151e67881931b9101fe7f38df71c4a2dfc6848add00fd125616182950853333c56043f18ad215bc7bc431b8dee19cc36d86dd00121abc0c2865d02fa1b0c07e8acb06362ad426c43218866169a18ec48308520ff218dc17d0cba1abc56580fd098610bc0b38319888214c2189cc3f15910c064a28a0d137a277c4188984856f072459640a9863202a214fcf3b04bf064c6af425d8ec22bc2124cec9032634a20f9c41b106907ae0f58ee51ab60c7c74141eb83d634f418d8d1a83d70c741928e788373193455c41078052059a067c0a916d6063c0cb8d6681532f6c6064089806600dc6614083a77e197c33140138b6a12547014009820e0044004936502aa4d9c593836b081251a400986f70a2215ec1fe8069a8b64de2009c69302aa1abc33986eb0a3a12c426c817b1f1207d42ec93cc8013041c0088083015602a4051928b001205bc0b98ab324e21bdc2ae851b0af614640448bbd273a081c542912d05420a048258167005203940f181eb163e004c0678aad00d1033e58f87290cb61c0c0dc80cf04923432009c0c901963a6c7278719002507ae0b9816f002207ac0f9825f132a430c12e8e0a84bf05cc0b7832084bb05cc3e58e09060233f20f9c0cd056e2c120f5cde71bca0fc4642408982e649c4a3386f680d30c4c5d94009810602ac083801100d20224288851b0af614643758623087a4b8c24085df0a8e05fc26680090dd6188c5de82070af615749bc945b20a207ac1a8825d165e06e499b82210d6107ae9bc8d17052a0d4413981b91a6e06646a141b9827a033c38c90c31a22228432c40cf9aa616a46a54009820e01a4044857b0106004422780ab0aba144428c86eb0a362ef421e862309020a7c2a3825f02fe043c26692e30bbe081c02480a301524de4140944d019e2b3411085b50b3a104401781b928aa1fc4589841f092e1e3c39e800903d604cc67b40cfa0a2516c7f386b103e60a8406746b18d5e0a94a3486db174d151e05583bf20a24de214fd399044a0b0ca348fe720a20a54067c41507d234241df85ad07f61dec3da80cf2186151c72040cf9c0e06746bf408980d2020c08386af0dee19cc3c8860902f62acc32e8623087a4e742f9829f26f101a606780690af60d445604069819e020c05181070dee19cc3c8860902f60ed426c865d011212c425a86af00d20d4436e8433069e1474aca807500c2105416381c323b651a2044c0ab096202240bd86b1086e10cc05f87168d6312c4330817b1566028c357851d00c20b1c8378623273a0d3c11d81c3037f0d341ef40cf8106028c083848d1582033c2ae85110a3206fc55b80cb17ba2b145d48ad7167e084c20f8006837f123405586b10585033e24686f70c1241ba044d12f0b6e57aa041c107010602140679241273e091ca8d86f70aba146c28c8bbd040e06fc044816f02e62c7c5598fb5273a2a1489682a10502412c0b380e50e521cd40598d288e6b064c7648ccb1e323a2c7798ef88e532c7c32d80b30e0751242d48d268cb7064c32d8eef0b523bfa32dc0430cb2331475f8f0d1de63a1a044c1bf0106033c9cf808906a3196c0c3818d1acd022604192412a361bdc2ae81bf0112146428d8bbd040e091c0839379050209745688b2f027a02ca12ec131030e064c6dc85a91b8d06fe04192412a361bdc28c851b177a081c2ae8247019e4e7c0838011011206fc0b7817304ba1c5c5668221160a0c441a88735083e38246458dd51e8237721a8cdfd190e0c0620f880e84bb09746f78d031bfe382c64682b305e24abc4918301063a0a8470c425d819a124c6f38de5190a0bc44c241bf8112020c920951b0dee146428d8bbd0a221574067939f010a012408386af00224f2c31181bf021e05ec594825f04ba0d446eb8e2f1bfe554c6c28e0b05de14844c443518c4649043578049177a0214594825d24fe120410380cf0622010ca26937902660a041a88acd0b6a1674208802f037216b401b841f00ba1c0c3c9873f092e07ac2288de08b5b388c0cf8d8286a3010c1038fe71c8208a40f982a1082a0fa41a8803708a244ea1a8ce230356385a188cd011a0a0c44228898484bb09c412e81d50e51097e58980cd28a906fe28c9241019e021402486af02fe29fc136825f1d7a11f458981bf251e1c5a0dfc0cd092637ac67c8df518da37b2045cab32739) (ReplayFast.packedGroup 6 0x24bc04a8005253216d4375855d0022002c13a81ed082202e4054801306a23d0c4dd81b1121e20ac483873107f2419a054c5b50571004e05c8275125e0c4422680130ae626c45df40138332097a005c057012a001494c85b500fe15ec0048013175a002403f857b012a001494c8057002602e42da855d015205c40dc8ab300160d2c37482071ce6189410140a9801201fc2bd80052532025402b8329002716d42db831b00263f9c0b882491c0639045bf8485019d015e04a8005253201fc37585190af614442ae80090d5e0fdc265900d015e08040be805707620e241c392770db2220c05440578cbe16d42db8b1f017206c4058872d0e3a1c343988011077e091c06088b3066a015c66340c18b6e02e458f81b103d232742778e66816316d45d640a987ee02bc9dc9150812b001494c807f0dd614642bd851b0a2200240088095015207fc03f85110a3615ec28c8005253202c4048888e81630044004807f0a2215ec28c86eb000a025423586af05860efc307862504021ba408786510caa02c444740a9a532060406080a883ff03fc1a083fc81ff412c8e08171156503067c89051058502c6024939905320a3c15b40a9877e0ff4048c0d301260af405b80270122025e20a9548812b001494c85b500fe15ec288800909964034100817d015202540ae83b107120e1c16182810c4a22e404b80c1178a0c1c05840a9801201fc265817d040214440029299201a16d42bd809502ba0ec41c483870586189445c80a9012f4e640e48b2d0901025603f85190012132c10086eb00220efc134825724ea0fdc05786af277207fc28085f2800b01fc37585190af6157400486af00221b7436d8097099a1314265810f125e11ac52f80ff012a02e4002815702e209d4307824d0b7e16d4947905f00c6081c2c88fcf15960b341c68b3b038e0b7c23e85af054e10a410a81b10e5e0c04382442984ea0d444dd9101218620a21a8ceab1c9e1c6474d4301891e0c02126c17104ea055c08786af049a0f6c1c681610cc62ca413e8b10849b10441e08011049a0ae646b84291d41093613a80b908d6297c497801106a23d0c22689bb049a0ae41fc890e889b1ddc46890bc86a302e42358a5f00220c441a8844d0eee123c15c444d84ea02e42358a5f125e00441268b21120d0c46778841f06210d4613a801106a21ddc20f857286a302e44978101002242f441f888b1192219a002c6eb08d6297c49783c10aba00440c085470b7e16d41038591161e0e041238351000a04c409e8b2e800b11ac002841f091e113415cc0b313be26148e68a0c800b02e415c8495000a2dc40c68ba2892b369c0c38d38857302e4235824d164221c415c444d95e6349a214c8d710a91046098813d1a890cee05c809f1de20c460028ba4813f02e404f824d816642f4433883f239a228204fc0b911a20ae204ac0ff001201fc2bd8097099611ac08784c5099a1b6c36e86eb0a321abc008810d0cc6027c0b8838d04ea183c56581ed0b7e018c59d81c70be63ed404a41ed863611ac24a8fe71c663fbc13a83111c06390402184850fe22bdc5bf409f80fe03fc04b84cb0a32144400493cb013d04362c885b515e9027e2bd831b08d61574589809f0b7e16d4947905f040e1044124841f021a51340998b651a0a341c66f8cf719ea115429081bb03da0d6c52b410d883e0432124cd831c46067c680410d925e113424f80430e0a16b43c784da813f0c6c7f38fef125e380c68484850086027a07fc00900fe15ec04b810f098a133436d86eb0a32144400890f501fe0cec2d4810c842b04f45ee410d802206041df8269021906fe04983fc821b1b7435783fd052a3a943f983de81ff1abc1ed82c30762060499d8428819f115c55f409f889a1c04386849908a200146848afd16e9025e36d807f0dd614642bd855d0012004410085e102fa0e141df8247012e027c58f80b9021a16fc2da928f20be01c410381bf03720d3407f80cf225a0a04059824881ff2c7c123855d042a44b41408fb52a7a039407f80b3194626c45ae42159fa60f7a0dfc3850a321abc26184c90632093407e953c821b02e458f817d070a146428d855d175a002c1038e73066a013403d80e31f6a54f407280ff955a040a005cb1f193a06c4003872d091e002a05cc0c90429027e123817d0a32140c0df808d0b6e16fc2da928f20be081c2ce8fb5247e059c54c80e50636027c0868dff1bae340c6ef82f3063e2b9204fc09f191631945ac8c87083e02e204fc0ff02061c843888659083e123c04f8b768cb3203c383804519ed0c6e10a80cd018a2de20dfc519015216d4947905f1fa609340dc81be849b519c54c409780fe1bac0088009040205f41c283bf048e178428c857b0aba2a1413490f501520c6c5ee809718fa3164623800116a9025e060824d012e39a22d4ca8507f90c6e1c286db0dba0c6a054c0a919250c6e35784c309920c6477b407f8636196c03f85a902e220cc9ef45a986364a642da829f00120c6c2d492990cb1002e38e800b00ae2db232fc033006a00c45ad429f853e06640c88d748cb316d42dbcddb1c0637dc64982f31b6916a637b951b0b6d01fe18d865b253216d400486f72a3616dc32c846b00fe16a40a781711f1207d42eb85dd0d22564428e45a9aa364a642da8ab30dd218941f8c5a907e22af232cd51b0b6e)) (q (ReplayFast.packedGroup 6 0x23620e3c8b511be14fc46641c5838a0b9c0e382a6867731446e0819b1ad50cd625588dc86530f8461643219c9237340c38d7886371f1c28e431397d20c4c5ff818f19e50c6621984a6862706240c38bea807f00fc00943119b8e061c6b84307805a491a180cabd220214f4ace42b7887a182423642ad98fa2f8a14fc087015909be2ec85e908d1015e21f902900ad09b66e78fe884cf03b4a7d4261819e0bd41788e4a84bf0764017425b85220b22126c2951f650926225865c84772b440c981871b4108561349004840b01e49494201827a22ea0ffd00d156507d6112809283e710f4a0a41ed8966112c94585c283d74d9c476944683d317748d141c18bae533a0dfc66b0fde5782093c25b23050436306846c820f17dc334930b2a2102e61ac894c816716e44894005817200142bf815301661b740db86f701be03441ff40b3a7e202ca07fc3a3120d038e31282a6819f393474c82f319410306312911c817300142bf815302ee06dc03980df01a2188c05984b10dee121c8748673088a170a059c00502a615fc9c240b18a7628aa054c99d133214f44cd40a787b2482a04dc43f22b9022e4be83a3120102262ee948a810717e42fb8a3e80133a7c6ca81a3184900160088009000a0dac34983312739015e01782c707e90026004800502921abc0088057099a131408780890249015e00880050116015c004809b0a22020a04dc0110012001404580570dba052409280f5233a4ca404186eb02fa05fc13683be8113144427980888107020c37b4009800a052405384370012043c09284f1251d0026045809b000a02a404d80a7086e022c36e800502920044288857b0dd6049407a817f0b6a43d42df928f20be16740388207025203d4072945b26520aa41df8247001202c405980b9183e305c61a886f17f502e60cb81891b7902ce5e6818918f102c60048245062e02c4059818d1872308460c886f179d02ce5e38bef17e22fd41798ae4816301040cb81891b7236ac63d841f176d00265c0800906c602fc600841f176e0e2a053c08b000a02c4053906d01361b6c36e86f7016646b40a4810f024a144c26284cd0d5e21f42f4954325822ce2059d1ad091a546c0a4810f024a1334357945b10fa0b0c2ec810d1f1205ec1f840b1800a029c045809b0153052405884b101521362058c5e1114e02a633986f6814f022c36e80050292004428885190dd60494011810f01ea05f40bf80a71506099a053c12900960cfc9948229014e0efa045d3f1000a022c08791f88117022c04dc005029210bc02b809b0dd64fc428e409f990a1bb46f2409b800a0fdc05784c902922e2428886f6812b329c74d82f31c9d015e1fb80af0992052435786db114e4af443e90b6802728342488a3680132cdc6464005802200140048155043e0dca005c025020d002600280090022015c005929900fe0c5404a84c5029e043c04d85110af61464054801302e2004494c809f1f6a188c1fe87bd02ce03fc896409f80e2038c0f0808d26622aba009c57b0a8e004c7398fe71a12010c04f40a9a53208740df409b812a053c00580050022196c0b886f703ea546c34895eb03c9025602b800b0115020e339951b03ca136403c807525b101fe21b8fea8017015c00280090d5e004436e86db00fe1334262810f012a1574288857b0a320c5487389b9048e020c0c0933b0cc607041848b3b2666081c10e8221004e01f40468415002616bc00580a9082206c4396872f0e1a1c1404d8037176102a6009809f9c063904684813316fe2bdc712408380221abc00286db00fe1334262800900ae043c04a857b1372091c23586eb14be439c18a855d0dba0f040b8826104b609bc1d8808324aa0d342f981c11659020e3578083277e198c057935921b24da401b8411013e0cec58c40958db61abc044d573137101fe36d86dd00ae0014004801100fe15742bd85190dd608040dc8315069a2c24357801102fa0e141df826100261c5c58f83151ce6178412d824707be0a041538095011221b47398467001642f204acb1f01662aea03fc0570db61b7400486af030a17840be83850dee19cc36184d901fa2b2c55a4057800a002400884cb2712061402b807f25324fc480683151ce6025414f8126812b0fdc057842f0d5e15ec04a851d08c2116c03a862303c2488c0f240958af62c0203fc009099605f40c283f7015e132421784c3000a1abc00886dd0db60e0493b8aa5063209bc77b405787ee02bc357878d04c20874069933703ba0b0c8a9823b0c4a49dc36d82ac802702e418d400b83e63d3420c8f42800b0014005801126860daa005c011001200140aa86af26ce0dac838840928b60f640058185030209d402b912d0bb22c4457a8f892202430c189400b80220014204815526ca4d9c593946906e6018c004800b06d60f64a2d90710d5e004c288857b0dd60efc75e805702fa44b41fe4057899a13149e64013802210240aa907106d64d9c9b286f70a3a19cca8d86c309624f3419083f115e9002e0aa86af07ee132c261842f099202bc0c2836b26ce0dcc34993cd00c61ba48f093f10bae179c28e8b950dd60efa002c0090a06004403f855d0af61bac00292990b6a025402b846b0162002c0f69331284e412c20882050152004c0f58bb51e8626f44e389cb139a115c98b40b1801201fc2bd805708d6) (ReplayFast.packedGroup 6 0x13b41fa839b1efa3dfc04d816d02e239242b18a35024e43142148a5d0c2619ec87681990bf2199c8aa41278a2614c49dc80a588a6280a04dc3f500ae0cec83685ad27da120a040c33b00ae41b41fa83a7266a052427984ed009611ac04084c924ee4af42808123109a2b9c04d83be80af0cec83680570632035422683f5218a10cc1a283631f464b4c0258011014a03d4457838507ca002c15a40a5a5a613b4025830702fa11148d684cd24363acc0b383be80af0fd419d906d06c63e8c969801100ae05cc0bd845d0156119417385b915d63df41808ede80af16e419d814920da0fd41b1801100ae422418b92d3014a0cc41b992a7043e392476f8bc31e7e3a5c125850c814b0cec0a4843320da0fd41b1801100ae113c7d192d30096137424e807b040e02942648461071608041c281991e7d029607a814909e613b41c4953d089a16a44574057a5a613b4025830702fa112412291ad01da133490d8ae7077e015c21f812701490d8e99a86730b5e0c6219dc5c107ea16ec0bc93ed294e05dc0b6801100e24d9c8ed8f7d06c60cea2e0d2d30b7716e41fa8e491af2064c7bf45b98b6a16de8ed821b206116be36280d527c516b63ae8e488b534af443e81228ae70edc756425ba222205a10bc21704b5151e0ab8ac48a3b0f1c543406b8bfe01aa280c2dd15d9136e29e85c089b317f47d4411d825e0472053c693014d12ee0a2908c888b111425d44c5968a218a261c54d0ba5127e33788da893319ac39944958c224422242ceb91b4a069476e424b9cde092c5e1447d8326065c5f2447595162a241e489f087ff3adc6148de887170c641ff838a88c338ac3bc8e2688b74cd41de9240889b178c2f6848a8893176c2f6846e885319cc36284d92772175c208ca9909010ffe21984a70c12169a1fac0050de90e2635991b887034afc0e192468403391c7838edd1e923d54064820086c733746e68bc30702498c22a8321818e29c218ed2e10b310c6e027802f058e0fbc26c4311a0261d1c42d430789964d340be42bf973a115422b8eea857b0afc15e807a84b30e8c1ce89f283fb4cdc18381e282cf11240fe407f8bee17f4487403f800a00fc9c8807f02ce05bc05641ff8b6a116a0b3c03f03fe059a124c249062206340c98cec8493361c682819f1c7d07fe265824882cf00148af85b5000a00fc7da810f03fe059c80b869300fe194432a862327924e4412c84610559059e8af90612a7a19740b3800b2a8a006c15a426b81aa44b212cc03f022e001480b869303fe05c4265939104b23b7c422862084b30dac13a83151d2e3c244228d79063e26f20ffc03f000a01fc9c880ad83fe02b2124d58d06c507fe1fa8187031a35da056cd8d1a16067c723407f807e132c00293c92722457c9da831d08220a540b4817502ee02b403f827508d60f82056c0ad1b9903a610e90e715f1036636386c90c8a16ea056cf7f033e35e201fc03f000a201c8ce4091886e40aa01fc249007e0364002915f012211f480b4091849200fc06c80e9000a457c35790170c46024432286530ca2162421980ad04d609642f98445282d02b6920881b0159024618d8090810b065c0c98bea807f0924002803f202e0ffc00290170ca619443228623279200fc12480e908ea1abc18d81ff26f202142339061089a29fa0ffc03f000a405c3118433049203a423a915f103602b41908173055a01fc93f81ff09150c8600280e9062500fe002824901d211d48af8589040a4a541908c4d1efa392466e808726f201a480b93c91f6a41841508173071210a4395903d007e1cd46b5447d87120ffe2318ab2871307fc9cd40e9849200140a9817901d2405c403865507fe0daa074c24901ae529c2be800501d202468af8091279103a6002915f202e07fc1248179000a035c0b594a70afa457c18e93c908220a841c48dcd19ba03a456a8e971e5a3c247798d7888eb31bc155446da76a0c721fec0c3013909261fe8005049244641fe800504921abc15593350bc2188c373846d02fa0614008912d070a4aec1df446d800a457c12486230dc22acc806959487fb00148af8249276a4e1c1fe846988d6403488a44118c464ed418e80d1016e009c2249546855b0ab4a2f42879a16398c7234249850e1044002915f202e4f240488433252206140be83850492194c322941688c32a1414a922d07be4ea49064091863a0a54161928324020242143c28706361044002846088cf11d46444461a02e194c32293c9030a05f41c2844c88b7151c558431b88660c6a226c249282d0a1e2268411000a16241558287233a47e43fc82a8850f0014208915f0b124a5466e8205055611340be912d011a405c9e48fb520c21fe4150842915661cac739900d08ce0a1a226c00522be0c72214c0e501ce03a40b38cf2850f2f0c66e82870852112e06280c71d9910a64078bb71a8d10469da800522be405c31186450ca62acc35c900d16a10ffe7f491292a510ff62be928687eb33cc0c98dca847708eca2a43f1886611aa1f0c45300da241a130d56d1c29033e13080ce871707cc1df4389886e4a3a05ec0bd01862d5a058c0b11419030684987f901810e0609781391a8d09861308c9f05de325a1b1d3df099611aa173c2e702fd0d46306827a85cf05f405583be848b175ca8e40bf848a02fa00ac1bb00290a9e0e388bf0a76))) (q (q (ReplayFast.packedGroup 6 0x196eace8a26863b17dc18e43c389560f0a32cca0929ca282a1e8c90107a223ca328c4ab0f51193e0599377197d191e4c489c106ae28a2313c157167917f633394f48bdb031ca1945db817225422e9c2b1128d02e605c8952844b44dca414217842e0894a344469a50e11a226bc65309ad17462aa92208b87199c34f41bf85a206fa175c7bb0cd617dc1758ace8b8350bca4445bb9f8e51ea2dcd42f0c5116be3d7881523ed16b625a91888b533c946ac84e11e550dfe168837e8ae30b4433586ab0ba115be87090a10d75158611e94f68a9f2af451943cb8fa63e6c1e541c984820b8c0e4404180821be222ec5f12969111e223845d1c3511162308d810356337a214c4290abe11122a3c20d042639d2298c2c7206d14be3e392d08a2b53bc81b41dd843e0772286ca1d13c20e7c4c3449d8d161974136430589ce09d41828372888f1174223442d89a610b48c94445888a3b5223ecf292a823b6223dc3cd13bd1196232818b0dad11966d9819517f9117622e827319de06646734461833e069467f445d8316061c6ae41d583aa0722226c81f0f76208486888e10cc2544a052c0a511d1112633782d10dfd111e6c4819d1a0d1116768856d1be910a676a8ecf0ace37ca207c65309a10f2e1e5903a87eb01cca8f41fda5f207f2042c0d301090fc633b92f0877b141446542db879a0f544a0424b8cf64b2435040878bd6021c15a824b077a3e2493894f90bea284c5108a39145e24345018a330d0a1aa4255858d0876184c7c38765045620744a58b8f05b6270c57f898a877b3e2493894f90bea0ef21e1c6131f5a14ba1deca131442279451c8a2f121a280c519843b0b1a08b47c3438b8b1a1aac168943d1f2d0e1e1c3838a874f1aac38542dba32a045c25a84d323322cd212fc25f074d0ad637a82b48497536c043c24b1ac60b6c50989e5147228dc5198685079a184c2fc86d1093e2434043898a85b71bcc15ac2b505b50e9e78f8e0f0ae23c5a1c5c38b074e159c2b48f58871738dc71f85651c5d0e1e1c5838684bf097c2b6856f1e290e9e7b085711ed90e1e1c388891c710e2e2af85630ac238b21c3c56d0ade3d6a125c24b0de60e1c16dce431ee2159c7bd424b84961bcc5c18f2a84970e2c12586f3074e0b6c1de874c85b7243451983a305b50ef63599047015618340c281812722213c04043a7946e0e2e37882b587160ad21b1c9890746242a15ace470ada3dd212fce0d0ad6382a125c36304960ad2043d195022e3e9c33084b7096a0614a94808704bd0e2e2af85631c790ad650e8a550a9e1bc485f8a5084970d8c15a824b143e1bc43e28a5284970ad41258a110de21f14514424b856a1bc412542b5856a1bc429e8a2914221414792839f071326240088a26870f284c5108a39146e3e4c3368a2e86c70e1c1c486f106c50e2651a8a13144228e451b916d0e9a279451b83a1022e513c48643878de20d241b1d0b91e550d2651b89e5073e262a1a3ca4b13920d5c4c84345ab66278c4e082f914510d06057845708a22a3a183c553079a0c1a19dc81f0ea6208486881cf06333e5ca9182fa860f4bac7cd91fc860335c4a478dc681b7036c7a240b1816214f42a08a00856b27bc29e89e28533181c11686fe852b10bc1f8428f88f64a1a146c3c90fe90a1e4f5862d139109a60248b4e849b2cb4243424b8a963dea122c3cd13dd08562ba86fd0c2d034e4f583cb12a1029616982d112fd024e8718f96810b27f41e4897680af021402b4091a1621b1202bc0570126574c1fa85130ce61b142ee85d7266a12c40488429090205c427880ac812709149f886f300ae574c04885130a2a0044457804901a6024c223821d014a02341a0828f057a0efc0ae83870392092c09340a580ae145428995d327e21bcc45781f501a6111c024801120e202941a38215016a0af41df87f72ade1404172824b881e00ba10ad5d305860ec412540a580ae574c9f886f3115e012400885150a2613c405282bd0499029602b85132ba64fc437988af01a60b0c9bc80b704d2009c20182150149091602b95d301221bdc8628245052a120c278808084d310f4086424b842a092a126c3bf0a021fda125c3c31e7d0856acd82151b1638d210ac5610ade391a0efc5f920b9024602b8433252210f4048860903be4fc433986f52169077e356824d01d30a3414b85f28123015c219929125a60244125843d01c2077c024847908f614540088aa1274a111c074864f0caa3a9c10a85df05860efc0e480b50732057401741dfa7e21bcc0ef40918dee024212bd26108fa35c40c78c568123015c07082172062092c9698091189a0a54867847b27523a92125c05708664a4421e84f104961ab430483bd05860a647d9424d877a0b0a125c0570866092c0708149088e012c6a684f109e613b4948843d25a6093416186271f6602d4147825700220efc28083890fed095e323864d1e8a29ec1a4938b02f90936969805704964fc43798149009634741348257169a4e84457424b89e2015c2199291087a0934161824b0d5e431436e821484970934122c2c307620f92100c1a31811059e0b38201033a06845f5420197fe069c6794167988a35840cd8db6824f2cb45cf409b8a8e2b0447f8193160d015e02b808587ea5382040c287010a54ea02bc5b900ae05cc04d40578b72020419d80570a26) (ReplayFast.packedGroup 6 0x202c8688f8b1f2e25c44b5953912b10436086923f0586126c1348511292e46c4a8481b50366220c2068135056e49d43999599016e009401181e30dde16d434893f10dda0074091833f04510ade288949702f24de493894670ddd043615b8955021a3ed4a1b86eb07ee3f4449e8943126e24d42aa893b112624fa16dc01112450ade35a8fb5093610f437794672a920b6c91f8949056e155c4a342dba8ce126c9bc846a856f0b0c35a86ef0c46403434792990b66254401f8585265a4de447986b513f6299c15b83d900220efa15bc3f707be0eb4492836b0ade204c868864f0e0a3a7212cc49b087a220c2439599084e178c2f38713287504367da849b087a0964086822d056e25bc4b1897505b6117ca3389792a924de4202846b07ee4ddc3e487951f620fec7c6948112e50ade086824706ea3ed424d82b7266a49c4375839b05860f9440b89652b4a11d40ac81731b31205e7cc894885b70dd44b1897512f6056430982db08be441c3b794910d06554222fc39d0022249a086c25908be126c21e810d0e6623e222fc2591f6a4de4a33923f11ea23ec47c93c31f31096640b845f04b2206a407d23f11e5096640b845f101e096491f88fa84b305642fc822d04b20044494480f88be203c1d08f98901f117ca83923f101d206e1ba808512d60564aad923f11ed205e22f849b087a188ca33848126f2101493a810d08d617d41fb8817045a0e8440d8a4b12d6199c0ac90832ab651fc498481b845a0e8440d806b12d9206e333856f1026202c86887d91f624ddc1fd896929023e3240bc8f7121e01ac1cf880f802223c222fcfb5093610f4407946708be4de41d0810d11e9203e7da896512c20f343098059247e23d222fcfb512be126ca33937908d60fdc22f89608fef138c2708ef48feb278c4f090d713bd1fc67838e050326351a3cdc7590f8915ee3cd80ac840308043f88a2c888f111c2bd47f38ab21fc62ad8a10888f15642ad8a64840315642ab8a1e82bf111c100815e8fdf0e7c4c447d3873e26da3e5cb2d2a9e00ba237c3d508dd187e1d6868a897b187c8b09311082655ec25e8b2c8c4f0eb431347c58d0247c23e0c3d51289189e33b82d70c7a2d0425486268f7b25445c789c88c7f18fc2ea47a99b7633bc2718dc28f4f12c4a4f479ba25a02023c9c26b0101014e029949c8f1f014c9ed43f180a60fc2074c05301d1036e02980da8703014c1c0478d80a64f82233c05308cd1c4e029871283d7014c0f5477b80a629ea3bcc0531b1d1d8e029884c8e1f014c57544c580a61312385c05316051b4602995968973014c25c46cb80a63bda35cc05320311a3602990548d13014c7ea466380a64aea324c05318d518f60298a9481fb014c07e42ff80a60bfa317c0532799186602991de8be7014c95e45eb80a647822f4c053238d178602988ec8bb3014c93b45d380a6486a1a7c053069d17060298c888b4f014c7fe459f80a617ca2cac0530cc5164e30994e51f7627722c8c3cf139d0936311824c8af729cc2ab8a6c892b0f4c993446f87a624b2232c66f0cda2632214c66729ea20443dd88130f9a17e498b85a1092a5224a4180450416124c2144461887617e435294f5167a18f440944498ab203ea222c67d0b821862112c22507f719f41fd442982821bc20efc55903bd0fee308859e84e7174c484415f888e057c222827319cd08060cc8444834308040d081a5033206b45f641a1840211946c481a1182108061fd842904023602214c18d032e2fda1fdc4651c350f0e02993db07c50e2e1e9892a868314ec35c421780e2085a137c555078509661cf8448838f140c214418f8ce20e2a093c269024d057e0c68460820b19ec38540fb8a7e40543ef862f087618e49828526815f1a343cd409d8ce21a2203ec0fb0ec5016630386d0802b00d400a40538c9217642f480af07ee014c02c857b0bc204140bb816902ea1b2c83a846f038d016602985d90c9201f402c86cb02ee178203ec0530bd615ec05783f70bb2037c21985a702ea178202cc15f2b4e04142bd8053015e0fdc13785e1022e05dc0ba933b1d520d0448c80a904b22c8a029c05326962bd4029934b00962b4c024818f154d014e08285eb0af602bc2ca85930bc2569c57a8053021e045c017807d0b222a4c22b809d0e1e1c343bd872d00b22a5c02981b080b302bc02c813107f62b4c1f5891d166516462ca8593005e2a5c2ec864902f602843658b231d522b0a2bdc5eb0b2215eca7045918bd616442c98a590a2255123bbc0e71fc50a9e7f282c2838f071c15390bb0a8222c23a6d21d030902c6058874c8ec309f444b475d90d221041cf88a28e8f019402f84a68e7f0b1c26a45478a8e39f239ec1e104e91cd699a87348e2b108c38a47358ce6451202bc057007d135e32284d68e67182493a470b8d021c2a398c7192b651cbe37c89848e5329444ca83571399192e27d864b0cc22d02381ca350e06262a38cc67b0d0e272a38bc6ff13011c2e33e89da816702cc525464b8c8a192c27d4705925626b44a943d187a2245a305d1790c151c0e1ab89c28dff27b41ab89b68df3282c1ab89bc8de3108c7ff46eda09e1bda305c2370c1607040f485f28dcf12cc26a4253839e180c12946d780c601841b98b448d73152424887a6867719c419d46b18d4e186c32fc22b204d197633d866710b9)) (q (ReplayFast.packedGroup 6 0x3e425f84850f1e0cc433b8ea3100e04241798e5511c63b7a084c99f0ab626aa06fc173272234ca05dc1731a6602ec658939102e634cc05d8cb101be05a428184dd1db2369476e85210b061574084850f082e108420e8dd11dbe3b0c7628221098e133c27a83ef0e6a05cc69981690a72050c076812302ea05dca8485eb04ea117c75a410982e634cc58a81691db2369476e8521028603b42ae879f0f66150c0918ff302ea2e6c22b8ec30c920cf424240bb8176140c0b98d330096404476f40bb9d4602ec23f8da501be0424178816d1d69037e28185868177140c2c38ea301762e6c76f87210e6e05cc699814501ae037c0d884351ba22b3410382211cea395402282f32706487c761824708c6348a06fcea301762e6c0b98d330aba1c943d28edf0eea1c8439b850300aa143c26e95ef1b4a160c06b81731a66051476c855d086a37445668edd044239d454e8e55089e05ec0d18c328177157439287a50eea1c8439b87110362037c02a80bb0a1e30cc23c8edd09be3b1206fcedf086a3b6404c81731a6615740618df9028a037c6e882b7159a3b741108da51cea148472a8a9d26e6151417981d308ae093c03542b7886a051406f8dd1159a088473a8e5505e6487c0b6806c8363140c2c14173837605cc0d88ecd0aba05ac5cd8169089632c409780e7056e3b1420d8ed908aa125ca4c8102856f06c40b5832d1d863b747da8a99104a0adc100432d83623b342ae816b1736000476c41b19dba0cb40d481b0865b3b742ae857d1da63b1420e832d19620ce60cf81691b490cb627087768377030c6fc41b188f230ca0b9ca811b49030e63181d1035e2c540d88ed31dba065c0c68567033230cc6d28eb901ea00740b991ad272205bc34c833f067a2e6c2c385470062030c44290bd084219247614173835e023407a801d19623b4c76e8567009607440dd81730b0e262c966849c82e705cc5cd80c3155106ee65880331d4603d47698edd0ace0bcc1788e551d6a05cc1c28b9b2a7a3f2c0618e750a8e011485e908b09a6105c22041b1865a3ae419c8149162a3b740cb818d1866369407a9089227e47d495b833d067e1dec0dd8b9b018606c20ddd3791f460f5ca9e41b19962151c76e8ea3173600cc762804703a206ec0d890bd0e5a13bc20c8e551dbe49cc7614339865a3ae4a288da5031a3b72196c1991db9074658a813f027a04c409b8ed31d4634cc65891ad27220ce419684cd09da16520ddc5631db105ee9208247037605ec0e88cb082f749040bd82471d6a0bbc90f441f98b63124628841f10950a5e3fb8d3e81c31ae42f283b10d3a4cc48ae9047052e0ec411b87e1043a038416446b185ca0574891469d846e0ec4055924e8ce32bbc47e465982da412a31dd23f11f918be86b89928b7318542dc94e68c0f155c4ff45d1873205b497f45b389ca137c6b7451b98460c7c5f544e9864e1a74274447b8c4651b47d043358aae0cd2234c5f3216d117e22f878707460e7c482445f93f224841ce89a888b7012c875444d8be604aa213c4b10ce61c2a206d1230fba3e421fcc0cd06be1bc21acd583121d0bdea8d890705ee282c504835929523f3450287c125950d665048011130a282ca8d890713be11eca6842f793fe1a143668a0b10e626f431689df100228042aa86cd141618b44ef83b50ce6546c7c489070bea28145048659089a4b5c4c241ed91c24d020dfc53d0985063e405957682b712ac2ab9020821b181c35d40af831e07b4525867b0ce6144450c917b122204342bf85190a06056c51d8a270cd202bc4c88eb1022e51d47d38b3502ae01c4a82863b0ff645d2057c4ab149628ec33486030b1a19ec35380af037e27aa057c5550d4e0ed49388a0908761ac44a894a913920b3c05741ed831e19cc8bd85190a22140c0ad81ed1216242448985d1121d07b628c815b0022063c28881ed1326286c51e8a2928f2538a0f6c18f0cf6004428181ed103e1eeca88898d0cd61a7a16dcfb5138107b60c7810d0dd61444a728fb50401063e08686eb0ce645ec2888503149e245c50f8a53002219fc4cb866b0d3e200c86891d91481056e339852303d904367da86730d8e0ed499a917b0a22056c01f810d13be278c4f389ed13c2403c4f8410d8a2219cc8bd93350d8e0ed40ad803f0d8a17d48da86ab031e294c48989931416286c5148a3d0c2608b4168843b0d0a12ac2c6810c831f1444339917b266a1b1c1da815b007e46d40c78987132e26144c4900f1319063e288867322f64cd436383b502b600fc1cd818f1446290433d86130edd063e288867322f64cd436383b502b600fc0c789071216245c8078908831f1444339917b266a1b1c1da815b05a200fc36285df0bae0e6c28c851b23b2535411681cf29be2a8c3aa87c907820d6415781011f6250c499f82a506fa116c0ab817d036a08045668e6a82b71b142fa86c70736292c7588a0913d628ec4888a2714322254168866b0d56163411681cf095619fc0c783a70e120fe43a087690ea243bc128837d05ee0bec109815b176d0966317836a8453073c083410d8ce24bf2049c09309360434412937904b1024e086849b104a0adc23583f7247e4cd47da822912ea25bc4b1895d12f623e400894e30126249a15bc49b22be11a2114c49b08d60fdc08688251f6a203c100822905b62542114cf9f1026) (q (ReplayFast.packedGroup 6 0x351a00fc269009e02bc0108869003e09a4a8d804f015e00840f786d7078201bc44d8841105a534444b40218ce6008403283b5184e05ec7d54269809e09a4030804900964b4404d41ef80de216443482f91135038e0b886e6809f07bc027888701c6228c0378fb5110214ec439927107360ed47cc886881c714f42a08881251621ca027c1ef04d2013c4518fb5110214fc14e404f82ae01bc134804f009602bc1a484f90b0221ec44b801f1082038c440826f08760a7624d887281c701bc342889b02ae013c0b280e310d2156c17c82d107960a721a4c0af0b0e05b453786c8853b21647c1883883df0124025825700de09a4030805f009e012cb0081b709f216040f78f7b0ab23ed446041ef809e012c2ad8d711ea2138c7b6406f915601bc13481ef0b02564c071c06300ca16f4024804b055903661d1882c80df22ac031806f01b20d24ac9804f009a012c03288391122225c42c81e7218a16f443d803f1d1216cc74a40d987b60e92037c0d901c60e6c03783bf100e564c02680491146224444b886910b2210430888431072189413282af163a226a071c06f100e52f406c875d00c601841b4804b01c6218442f803f0b51038e026804b1ab23a0418f8ee281b31ec402f80630596013c026804927920a7440380d901c6445a1dec66f002221021a4c69307b20d221d2c8d312721a321a4c2dd21c906e625884fc803f546c00f802100ca0eec08b817b0372493219cd0090966148c002903686634a242698a9909ed0cb6a588f2a862719ec89a9340830f51345978193030e36aa10dc5b723b9047e8ee90310436116c08f8a8d09790bd616195a500510bbe00281c71d9e3b442b18df0859319fc1de42b7aa6a28ea10bc217059107ce05581f283df012402782692b2a1d1a05ed1cd03de02f2131cfb513c5093e4c389bf06ae286a102c2050e5508260a8836883df54b40eec981132a07bc1a481dd09b6261ca65899683df2654921923f1f0214fc2ae883b03ba261c321898f132610a44c841dd932a490c0ee8349247e3e042ab862e83bb26044ca853d131a45a4405904102b24d520e9cd510a7e16ba0e8c54b0f5a208456f852682130d0c08441bb82b240d484a8a9a8363154482d417ba4e2100a048c4b10ce61ab43488091000a13ec8c791ad0f1e4fc20b9ca3d131a0d5c4e2416fa12a40d20a7c9e3060e242a0a1c0b3005104c61e289ea825b0ed4613411193ca3e6451c40c388d213cc8ce40bd8cea1aea040c43b04dd016e07a9180806b1914207401b80363104025803502da020201ac04b02f62faa00dc04f1896012c5f5802100ca006c60a803502ea2f4c05e82e908e21c6c39087810efa030c08883a1105a02ac201805b1891044600d8c15006a05d45e9804b17d602f417484710e461dcc0b5805f00c60e941238869223e158411e87610051037e8808028818702f48da88a280b7107c02d84d2817b006c60a803502ea2f4c0268c2300962fac05e8f41036102f600d8c15006a05d45e9812d187a007c12381dd183a0bd44204035806a045c0968c3d00c2018c1b9403596ae0134611804b17d6007c5e98035183a01bc9ab8c6080df004444b405b809e312c1f5841900962fac030857d01be101a01ac24f1e81006e00d81b100962fac098804f18960134611806100c600d4104806f189202f40888bd31e82030c123872100b622cc62841118096050c5f540bd80de31240268c23041200d40258beb0262013c62592a316ae02f41278f4117a607442658c5b18aa138c2b68ffe80df0134611820900962fac098804f18964a8c20c806f16ae02f41278fc908ae316a037c1af009601bc0a78bd280df0134611804b17d6013c625806100be018c0328f41048e01bc227877e8037013c625804d1846012c5f5806100be018c032811717a605bc05e80c9022200a400d8c1d1e82091c02d817300dd006e0278c4b00962fac030801b00c6098c80f805b02e7113c3bf8c4882df0ba40258beb022e2f4c238871d006604c40d7839b009a308c00f92a318c205bc60e81730e02082c3a6802882e7013c62580630832107462493c718a905be174804b17d6045c5e984710e421cdc0198131009e312c0268c2300c2018c95182092b9e22cc8338b5718a210648cd8c48829f05bc189414382de05ca096c04d00962fac28d8143029e06ec0968bd283a3106420e8c49099631520ddc1171082053e174814f0363439c60e417b88622ffa0b9c18717fd053e02582f305de2f4c620817702e20c4a0a1c04b17d6013c62584e518bd04b690a811c81bf137427193dd18a9030e17a84708053030c6fc80df15aa3b640618df901be34cc76e81a918660ce465880e7005206ac75c88651d464cb41508e75063e04cc2a3828102d62e6c081871b0e4a1c9c39d8775023a07bc26e84e50aa2155c2ce8ec50a86403423c86648247053c9c5913f02130cf43bd40df828a00a40db83f51dbd02ee19e91ac805305cc699802901be3b4c0a08ea3027632c4076801d0176121206fc0bb090a00a40b98d330a224e449158cb102723a8a05dc02902e634cc06f81091bf205a4658813b1da613c42be80ba8213074401440df82e634cc07a8029025a0492014c029037502ee2d28482805302ec769851101763b4c76e81731a66052476c804b162a57bc6d2852101be32c498f81290052) (ReplayFast.packedGroup 6 0x3c942b3813f0196137408584511e51000e0018f131e56007470a80171e4a159c26e8047089e01440078f1c80a304fc065810a808f000c54c8f128083000c789801d001f38547958479032e3102001c01d1c2a005c792813f1e56159c26e841d0a1e1e743cf87810e1a2b642038f11001e000c78e80411c2a113c23183fd1755010626e80171e4a107400e8e15027e3cac2b3850f0f3a1e0420383e915b23c4497a8f2c8007137400b8f25083a007470a813f1e56159c287879d0f02102c2ce8ad91e221e8c00182071f2a3cb200bc4dd003a38542788f13002e3c740208137197a132c79493f31e21010600e8e151e56005c78e85690196010428984f11e26011c0a48b2500aa01440148199031a3c2c6d8812328a232f477180330fb5015600e832c80a307d479640178292007470a801701923ad402f8f2c802f007470a8f2b02ce01040a4801d1c2a3cac59294b10332063400b8f0b1b62081c0918007197901062788f1309e6007459284191e22132c2ec84c901ee42dc28082df00c60ee200ec04102d236c400e8f2500a23c742118f2b0aca05d47948bab08aa031c85793f4808300747928cbd0276014478e84231e56159402084dd0a1e1e7c38680551b6205ac2d28bab18821e14794405582ae0152028c05107d5015665e8db11e4a3cac794855f00b90146020801d00a236c40b4849b0661014602081570a723ca4795855d003a3c9402e8cbd00a203b47958521028a2c940ba8bab1fe601543248f1108ae280202acf2b017603ba028c44f1e56007479280410aba3ca402e8cbd0a4213742a187b50f6e1e84388805127ea05d45d5405180aa0144287405d820211fc39283310eea0392020c01d1e4a3cacaf78db1263e4e440158cbd0082157402e8f2908fe1c943ba842d01cb113c54e405d808200742c14041abde36c479581a305b2310200ec01d1e523cac02095ef1b6215f478e855d164a467498f80e501ee017478885d9068603be0d28f0a80bb4e4465e8f2b0a4211442a181a50f6a3c2c38f922b03790106288801dac0203e42788f131e3a106c00e804709e6137459290b7018646b407b8677197a00cc25d8029019a17647888ad90f1221ac77180ef0272017200eca91175604240c18109197a03e409084f11e2613cc7958b250b4a31040d68f0b003a0cf419f84bb1dc63a04014854702720a2402084190bb23c42084cf2b164a04240b48f0b034a36c207cc14501f204920dec10302723b8a07cd5ef1b623cac07c81bd01a20aa412d8fa1170506f60d18c4081df3b8c106821304223a0475a8f2d01de39820cec1931ab1059e2b18f2881e710742108f1307de3c42077c1bd280e2c9407781e11dc6339478580f301fa17cc6d8819d1ab103ce19b85aa81df501c10e8b2501da03bc07992e905260a440b341e186a6008c01581bd043a09b40f0449d827600cc21195d486430c8493144978d22413a242c78f23590cc62588330861b46b40c241c387de11dc950924503860c320d4c1a90346067c5f041a997ee06a467344718e062f72179c0111309000e0658002801b010c10882f31ce211c439c8721001a580a239c6230d7101661e6805888d347643dc87e709b1119e37982f488bf155caae421b84364c42147c28f00a51136220844c88b70fdc7cb444b87ee2262220d19d235a4a2221ac43d0e1d05060e788c3063a041c0a0835d2a2904a62ab87a8814b02942258441025215444f041298896516c2208435089e27ac4f689e1136e124401f850502363d6c6b687c70251112e04889ea888310d44f240a5886a1bdc0524435814a1bac21a43b9a98a03f40bf40a5877227bc7da84410ff25464322915f2a3646d436385b5073602942ab8f7e814b24144fb89830c8e02943e743b98d6a11ec4f689ef08960ee4220444b8882137422789f9086a27d42a887f4888343144f0443593de113c20f89e11f6a10d421fc66f0cce264c0088a4a886b46144f14431a7224674095812909a600ac03b8402883f12c42888691066213eca2d91ac83e312cc2888331235a2aaa0eac1f103a9105e1e689ec874f08d470842ad8b6a0ab213cc3cd106d073633485f70cf6208440f90d10f9a1eec1d393770b32549c42d9511224a12ac21081cd04f1104e2ac8a26861b11cc2cf41db86ca076c186440f85ee283a1f5c14525a1035606a846682c70564168839f02c64caa1e5d1cf0c820f348d3417b82f6038208fc4130436047c27c43bd858600a21d2c5e70bbe03542e0437785a60dda00dc01b0c4d0da600d87ca849b006c12643498036214a163c01b0e7d0af600d864a853b006c29840878036021a13ec01b057909be00d942484db006c1364135803604d2134c01b0e9507be00d84a48373006c300403b803600ea0bdc01b0ae5036600d8eae80f7006c65c406f803637ea032c01b0945018e00d84be80c3006c6a6405f80363472027c01b1729013600d8b2c8097006c21f404980360b1a017c01b005d008600d807a803f3dd4ac38f548037007c134806f00360dd445188970bf2184c1de801110821d743b8802110b221ec34c851103710086342855b2645006e00f806f0d9a018402f804d0092018c37788a31136225c33385f90cf6184c00883731082006c16580d90052455413e83c10545006e434804f22460b7442c83570092006c0258daf0336))))) (q (q (q (ReplayFast.packedGroup 6 0x2422095d44509a62a6424140db8d5e1b6c1ec83db070a0e3409586dd02c20e3c0c180db05860594375825704ba196c0c991010a7e18820c9c3db0d5e1b741c286db071a5114095d37904d606143bd858481b704ac9c580db0b09060e1c6838502ca0f6c1ec86dd0d7206e436d86eb0d5e060c9c5877b030a4de40b341838dd61614135814502cf0dac12b8bdd0c8e0546394853f0e5d05168d68144829b30dc6d441499b52350477f4145866210c209fc3b7058104f61ea859082770e2c4ab4099845a0b441ce91d902721d543e8815702021d140c1809904a504e616891d9045a0e74a6b41378bc653f2097c15b101504967cf890e823b45740558088820f0d941b38020820b466414f40d7a5b644e2065c4b10e150316258918f0ba646b2050c04b047e167a04bc2df03ed011e0d481ab035a06945ea404585464c34152402d808a09dc93f802d256a08dc1cb82e5001e02843268175209a580418d8480808b003c06b802d256a08dc1cb82e5014209c404b8045008e58042414097816e01343874047801e00b411b839702ea4132022c00f046e00b41cb92b505ca02843268175063500b60b5800f805a003c11b81050caa0e441cb8045012e1a2c1e086790ca609ec2fa827503960d4402386ef005203140b486ef0d660dd472380c9020e56cc80e80ca820f391c809855902ca28a44708a228193293cac48412818b1bbc001821305d20dd412380c9057604f417482370caa0e441e08679018a404c52988a5115256cc52083e7020e1a649c78507143d031640e86fb018a28fc5028a3d0cce310ca438a22818b208486888e10982294204bc00f008a0414329802d008e1acc04b901d0dde16d47844097801e01143458237020a19541cb802d008e46b437781690fe1021e08e860714b5011613a8105005a011c377804507ea08842da8fb923b6500434a80870b0606da022c125005a011c377800f04ea0c542a381050cf2072c12380c50dde3c2404b8044818b0c5c0624125805a08dc02386ef04ea041432a83970722194c32286b3024a08849c491db006904960b48f7f1c9212140c98d78820b003c0168275039608dc1a88047038204140928315085616d43778f091efe04bc1cb85351b9a0b7439481730c8e1484864412f9efe05a40b28f7d0402443c0584125801e3f82082c00f005a011c0e08275048e1a2c18a842b0b6a39cc08283170dde03160148f091786337404b80c5027249b43af8360820b09d40e0800f0d160c5421585b5005a072c0238247024a264c0828045932639cc37780291e122f0c74b8cdd2b661ca40b98347018a011409c926d0c26199c18e849d020d04963778f09012f000c1788cdc810f161c043400f846e09d486f839109ce00b41a8804703821acc377800f012e1914329833304b21cac8c583710b0e1f1c3718123802228ca04bc23721be0e44215832f0245003e007802d046e09d486f839707225144273835103d207043598097024a462c0a88b8f06e64cb433b81d905fe03f40b0802f07e6122a092c00f0309048e359836b03de0bfa04bc3330d361cac27c8a9909ad00b611b81250c8a195432986910d1e0e5c016904b265a05a423684d4805b08dc09281c10246529432a83970d2240e436d904b005a511c2bd402d824a19548de8125294a08dc32a83970d2240e4347904b03d20ab4896809700e200b439e41258382048ca52827520964b9c11b835103d204941cb812b025e05a4215813700e244b4156413784ea070411b81e906a2048c092812f001e46f411b82750382529482592e7085607a40238351024604941cb812f02d21b8437b812b0e7a00b482782ad012f44b41358073012d04be825823704ea07040f4804706a2048c09283970dc21bdc0c2932d0b02121a095c05b061904963268661071a0b5c184812527260602092c6e1030215fc2c0841109a1048ea59917282430c2ca9482d50e5504762ad89fe82130eb416b907906061cac8c585848207332c6568cb516c233445af8423042600c4a1940f9a0fa42548e140f5845a0e842a681591f7a06fc1be87af0c6a205457440f382b2153490380ef9f7a202c82081be81db1b5440e87670c2e1ebc1e540df8586037a074c3bf2486000a073c0e9058503964e0811b1421035640383de819716d472440bb953e00ba02fc273143101761e281ba80ab046414b4051862e0d1a023c6b30c15010e2f783a4808308d40ea40338f720baa00bc02d0701003e0a68304801b15f4aa34003801a3c94020800f001a3c940018d59003a32f4073812f164a3f8c081842308421074079871b1e3a3c447968f1325421c9c23b811d062e070c7408325063e3c2c77180d506920982007c00d000616a2006c00f002e15740018d59003a32f409780330086054c2be8f1d1e563ca484b819f035603446d88f0b265a05ac54282a1175600a474080c708aa000410594331e22106c7898f2d253a4f4c7718e6100da003200bcf2b0006356400b93ed0006425a00ec00f003a000c6ac819f1e550106795855f1e5100760b48db0802f064c70a400f9c2a3cac0ce800380064e4400e832d1e56007470a818d1b62003c00180170b163ed407a953f025647a45c14017801e00742c3800f003a134c9a68184801f000c00e8e151e5606349d38db08007000c78880411e3a3cac00e8e15002e) (ReplayFast.packedGroup 6 0xf1404940db80b6003c01180c3078a046c05e80db01ef0bcc50440db80b60f1408d80bd0cce17247da83888187098c4f585f90cce030c4f084ab0d4a279c2c688c700222602061c681092e14448d689e7231e134c33b83f713020d5c06b40bd87da1d5c3e2409389563edc049406580b6199c00786eb143217e403287ec8127117c255946480b7003c4f686eb14a2008c4e58fb514520f140ac805b247e28f4aad891280b71bac528800f13da3ed451481590046282c02d855714364fc420f83de80b728a48c68a3c8047008c349800f00b6292ca0689eb1432199c33f80932ac22542049c093144e4614504815907920cd416889910bc212dc00d891107421fac840810c81271a4c35784b32516516c1f88a0912a2264430294c280b73ed402d800f012627b421f80bc8127003c011805b28b6199c0498615017a27844f1918513be48fca33849b13ce240c034846b0562533205ec02300b61bac007945b012617e4a61808f0186202c7d880bd23c9030e047800f0dd655dc05ec01103b9024e0498947129246144a2408f80222622032c0110a19016e34986eb00b655844aa405b8dd6008c50e800f14a2004433f89ef132a3ed4168866b066a28aa011c00f0dd61abca2d80230ec614443d3840500b601945288955132a3ed41688a2b23921dac3ec83fb023e291a032c5110f4e1014032895312460b443c1839f1026202c3ec8fb107f6253c94c83c106f2055c0ac8539129101962fc83c9108e264c33380bd0c82263403289851f4626240ac8b3c80cb0f24945898902b2556c31d405b8d5e1d8c375800f0046516ca0689511322530c021c5ff1475006e1db81db0226006a018cfa313c5008ea2d893313da27ac4f786af0ec6260401182b3023e14443d384050cce18542fc84dd0aba27a47da867d07f608944f187d50fae1f641af86fb0fce200c621862902161a7a011c5110f4e1014a2d893313d617e44f68445023e27a200dc60d015601941d3826e801f52ac018800f0086057c011801b068e003c02180310dd642649f8939d007e1614a4b84a1251205c4825824302cd010e0078103001e2c348288031001e1abc2f386e90c8a030c2c28043034100c60078581006205740da816d2662412c121824c8063023c06d4023801e016c8d5803100b6008c063c3ad02d2060a011c02300b700c402d91e702da509a02dc031001e031c8c0921900b603dc348954b0731031e018836b001e15fc2c080c720a2203404781330bce1b641cc866109f63e440954133901a414437494b50d2208dc09540db8c461174243408fa0a2034405b8623011e52d2063c0c70cb24cb2063c15d02da4cc4126403181b6003c063803117ba040e9f894ab2071036e063800f0341031e063800f01b6479c081858527e246740af410380862c3206dc00f27e200c4063800f01b6029c0469299016e09ac84c80710b0a080c01f89c90206046c0998d430aae2892099c11b1cee350c2ab89608207256c73b8a6a81b752ac43b40c7a0964704828801b018e036a02ac0551a7e350c26f8d3a81b705c494440c7a0960e6c8e0867928b6003c94c937d0c4a1bac281803f1496031c33589c90d46290c50c940d0ffa1fec2c786a50df64c647c7810d095628244888689144d031e4da86670d461ff437d90e1135d00c600d94ab06d500961ff8025035a06646014025985e06546fa401b803654c2011c3ad284d006e0079167237e090408b924b0c3d003e1ec83db01b6003c00d8025075a008a012c36b004a46b40be937900622fd46d581971af900c60188c05031a30e2018c18903463802012c36b030d006e00780db07b60f6400d83b100470604011817e80370d4c00780db07b60f6400d83ad0c3e0604011d1ad26f2026a00dc3d9068e001437583d90e52003c06d83db0dba1abc2c293cb0c8e006c8d6817d02fe0e0c1a7814480370b0c124823b0a7e126c310400f81b60f6c1ec86db0dba1bac357855d0b0215fc0d981b500364de402993cb016e17742ef8027004a008c240911f23020dac00780c70c8e1ca401886ed049d00c61ec86af07b6014c2ef911f068e0b0c1b580b7004646042ee84810bea4de4255855711ca00c41cd817703a6269c0818133016636847648321172d04ce20286670cfe1aec409881121a21e64275811b09a60fdc9bb89c480630f642ef911f0aae12ac354834707b60b0c9bc8397059a10fc7d583f7084a081c8c28031016619fc65f888d0c9d00c64728d2f1d923b445cb8133084600c42f6400f87b60ec400782bd2506085c20a40c78586053488080b30cb6052429f862108d6109424b81e3040e017c2ab88e51dfa2e8c77c8e590a12108c06395b6829b365474f819f1a41006e2c080db07b60f6436e86eb0326006c0a88009223e17c4243400985860dac00491010c42053429f93cb0cb5006e2c080db0036054635883b1256a093200dc57f0036459406d83d904d2191a00dc57f0326036c1ed83d90db61bac0a8910101661884333853f230a017c00d8347028a0c040b0819f03462f920a8c19302a215fc1ec814482a30f6c161819301b60f64375832902a215fc06d826883271b74a22418385ae0c3a095c2c30012196c02f85571b5630e40cd8d4281b70f6c36e80db0b0205a42bf932d025505863758729092e10fc38286150e5e14fc8c284610456)) (q (ReplayFast.packedGroup 6 0xad2066c7fb1f16154c8fe80cd23c503ae0189068819303240188a23145203ac4f18a21025a28b409986d11422259c2829221144d04ce5148a2325ae2702096ca23039e28a4096864713821a044618a26825b288ca2d8a2708d22522075c0310192091c5108a232b9603ac096864728b6196c551412d94460e7416887ce81d7180c2c68a290cd621fc1ce822d05a21aac516867b23b22a8c3e787550f921f44868821306be1c243a2880301d6094434f850b0e0d0326a8d890a81271aa404940c5868e351c08d89c8815f3dec7b484511e9100c60628031015e160a062c673006242d405780c518fe1352062c0af00621b1c0bb858681330afc5d08eec80cf0b0c32d8028806f0ed44f640338e860e6c4a98067147900c67da80c9018a00dc00780310da20ecc04c8a53122e290450f867f145a12ac354899700661f9c26c94a912ad026601880370da20324062855d0132286c0968fd113fd04b633d83b3121221d443c89870c2628543358140813303140188fb5076600dc36880c9001e02644c48a291216288c8ec87c91f160804a724099806e00c404c8157018a184c1d980c90eca20848688081026604b45058913286e116c51e41339fa22612096c0c5006e00c404c81570102184c3b2881f09561a14353867300660ed43c88a04813319cc16e812c8063051400780c91f6a546c09c86c3029200c44c98a2912260e747cc4031818a003c064951b02721b0c0a486130bea1aac0998fb5006226144c688fd13120f342c6822d08760db49a04031801e0314064951b02721b0c0a48fb5026619cc2ae80991056209c4858359120e073480780308133534404c931a8293265c48b8099148104e67c48139001e546c48b822d0192265c1688a530cd63ed4516839b0ce602bc35580370d5a470c3b4876d0f5e040c50f86992b3e12c48a3817702e21924914902f1fe20f0c23c81a082733e241cd951b1f6a032409c80c4826704cc0a2c0c5001e546c48180c9130227b44f88fb513c61564a72882121a247644f34133818a546c7da80c924e20e6c0998139879a3e644c48a2929a2242a099c00f2a363ed40648997122e28b40ac81391481047e33986e720d605c493840cda13e539420b40318cf6404ca7283cd0ab200c44f040c98022031601b800f0d5a292c527867b018a27ac06482d524fa0eec2fa8a3b079a1d8c50c855b11c247f2064d51b122203144f5800f149e26441ce80c91f32289a064c991149619aca8d8911018a27ac1ce82d1001e293c33d83cd2a0103160628991001e293c525867b006e0c5ca8d83b529d224443de8a27147651dc30d822b0b1a180c41090d10baa3e5c50483f7286d031601b8375001e293c3538a4b0cf619dca8d83af1aaa227c3c889110bea28ec2ed8a090192163430d865f087653a45134037801e56cc01b80c5023e03345258a19026619dc1d788ad1b2e1e441e08a0902ae2864a748a27088e10ec32891fc82670dd44c880c907a6475c08d879b103d03360a2836b023e031401b800f2b66052440f80cd147a05cc4c68a1502661a9c2aa84ab163623120a4c00f2b66047c39883d3202503360a2811f018a00dc00795b30e6253a440f87bb0f3220843e690d1103a17dc35381490cd24ddc9fd859910b6549c8928989130e083c066835b040212ac807811b117613aa0a4c993143628a42558afe828b031401b800f0e6256cc33b951b075e22b46cb82d70f2201fc0ab83c1202605144708a0b14360204a748a28828b055c50a8a05010204cea748a22823f00dc00787312b6627244e5811f001e56cc4e48613018a26fc4e580370d4e1cc44be89c529d227043b284ab0066207a095cae125964d8c9f4835d07f1047ea8d83af1b2e0b5c03f83c103da2712062c037076a02bc339914724e23e240628a99103100de00795b3006e27b44e58a3d14960f1cabc858d0c26208440e8767023e04aca8d8912825712a4a8b8a9b087214940ab9350823f003cad9803713da292c4e59579103e28f416986a70e622b3c0088992806f003cad986a70e620a1c08f8afb15c24d04965936327d2208440f82130846033428190d126ee0fdc01b867322ae451c2688345095200cca1b812b05f2278480789de8257215c6a7411f93ce18b44e2411983f62912089c2270e55025e377800f0ded00be04b85a7098a08fc017410b879a05641bf41038cfe12aca35845e81b719fc33582d1066900e631291bb0071030e35e86bf0c6618d42e382c506f902f66d08d2f033630ba032c05f0051016e34c84b880874e4490c903905ce10c2011c0a51265003e02d8023001e1bac021940d002227bc4e683c505a61aac03286810e5226547da866b1456024c50e8497023246b419384d30eb60fdc0419159147d0196288803e8087016c011800f0086272403289bf017a00444be40bd8cfe26dc33386a50f060b4440582db00d74104255845f0b9e1c22032c4970a2246b48c784d30cee27141fb897d0fa601aa021c05b0046003c06183c505a6036c0818065092e046405e804307110196508815900c9040e02d800f0046030c06d82d3078a4f2c94581f102ae0192021c0db0086016c375800f0046030c16983c50cce056403287ed092e14440ee91ad0cee463a021c5f90085036e007802300b6030c1e286810cce1a9408d80bd01b64a2c1c4809385a6) (q (ReplayFast.packedGroup 6 0x1c51a854d2a36244c1ce8f26804b00c40038a350a9a546c489839b006e0b44116815923861da43b686730f5e14a42548633004a28f2017c0312a36001c4898a350a7615b45059271073600dc1688f99045a470c529876b0ed21e64525809114362b8c4e5945b0065002e0188007146a28a42a6951b12260ba4017853b141649c401b83b502b236240058a3d03c63762017c031000e28d42a68e3e804b073c3dc87530631001e7da800701d600941cd8007006200bc5108031022100960968007806200bc0038a32802f00c4aa64007800e00bc01880570cd60ba400b802502d20122012c031005e001c174866b002e14bc012811502ee06dc7c480d12b310096018802f05d219ac00380172726546c8a0804728b62af4014852f0d5a19cc0488025006a21ac02b904d069a0d2c99b86dd019e02540bc86c300a60ca432b8254808f0ba4017866b000e005c0188057008e0126024804b036d01260398514808f00c417487030a5e1ab43398091004a00d49c9951b228221ac19c8175022a043c0bb814d036e3e242a780d107ea175c06491c10536071478286490aae02644ff403580624e4c43580570ce61a3c349803525123e54381811517163c140db86db01a2011a012c4310d261de200bc0310122546c012801728b62af4161823b01224e4402b86730d5a01243c6804b80ee145200bc0310ce61ab400b40498d1e1a4c22081fe804b00c4048951b29b2015c01286790d1e1a4c2208035201a0dac38183f700aa035c5344025806200942eb83390122015ca8d86730d5a03f437086c300924e4402591c128b654f41b58470809700c4339951b00ae00942eb86e10d86012404893910d5a03f419c8abd05860974896953d26ce0fd49948703288637da024c4d5030a134c25a8104804b0ce402b951b0ce600c43568f8921220ed40b8800b25120a74365808d0c4a1b7455e82c30049001e02b86730d5a182408f9271076a001c0b892890c461b2a003c031005e0ba404886730d5a012c003801786d61c0c2268186800f012c018802f05d2024493883b5266a015c08f86092a3619cc356869328b6026c1538abd04764e443c684d509a605f403b8075028e01a4051934d03ca02fc024809517720ae404f80170e2a001a025c031005e0ba4048927100ae047c304951b0ce61ab49c9886b2b7645048a6817702f2194c25b84010ef203242df804b28b62af414780bd0aae284a025c03100ae047c17480c90c12546c35687031d3a153c312804b01420a72025c03105d21c0c30486ad002e0154509402f819a012c048802e80af00c402b8005207900be03f867f005e012c33585050d461fec03e92710736033401f82e92a36047c1da80c900d6240c46a89e680d71aa4035407f80fa49c41cd802f014e012a03ec07d00960334335807f13fe546c2488909142a073c18e861528b6251a03fc02f0096033401f866b05d200c4282867f0aa21a8c401880521a21bf403f85791dfa06bc9b29367094e0e1a03fc4912a36241c8ec8a0480fb00bc02580cd007e0ba41b580b900fe3ed4508807d295d02e6174836b005e012c066803f24e20e6c03f80a7aa36242446a8a1480ff14142a88efc805f012c066803f0cd60ba41ab951b005e093c480867f00fe047c938864707360ed435484ab020626da03fc2e9049e1be411c80e2805f029c3048fb5019a1a4ca8d8353009600fc33582e90d5a19cc3c8839b076a16b4064854d0266045426a84d309520fdc09c82d100fe18941ee802e80ff01fc05c861511ba0f24810867f0fc609cc315413993c20b244f34133807e1e4434986ad0f1a04e41ee813282730d2c330904d2b7605c40af4133aa360b0c3048791076a026c01f8edb1ee6141402f409b8d2600c43568fb907ea16d43c681b70c3a516c36585c10135029e3398fb52a360d4c02580cd006204cc09c850513fe28444848491014e05047b2878b1ef9029e2a684910d261ab40d787790aee029c3e187bf13c21164812876709850506018951b28b60a9c13981c68273012c066803f027228442a68f6c827315447b641339f6a546c025807d0a0a19fc099890704522812081c2d1045a056408141339f6a0ba429d80c880fb27fc29d8a1080d70b44035404b819a19aca8d89111f6a289c354804b143219fc255807d13d60b440ac822d073a040e1be857102061da203ec3b524e23e2451d8a090bbe16348b58f85059e2722025ca272a3624441748427009627ac36883b505c60dac1a392711476078c50481cf0a76395a025c427059a12c4513854d2a36244433982e90d5a0dd40ac822d073a0df43b5876d21a21ebc81a8a0900fa2b9c170804b0896550a03ec42706d60d1c03e8daa81c73ed432340cd81d6546c06689f125f619cc48b839d05a21aac11695650cd61ab48e1876b0ed21db486887af020640d450f8a0f09621a64573859505c229040258f9707ee550a066c66b0cf6154ca8d812d073603341688307079a3e6448591fd0c6e2074254876706f2055c29940cd81c60d5c075951b025a0e6c4db8903019a279c09987e513c104ce33985530cf61ab425886990b2a0b3419d91d120ee2c2c499412d806218c2071c0eb019a04b433d866b00621a8c28186732796038c318412d81d6546c33d866b0062053c339863107363e6406686a30a0614144f084b12b76) (ReplayFast.packedGroup 6 0xf640264131802200c2054c0a90a7e15044d2410f97063dea086c01101c103f6091898881e34eec0f580cc81ab013400780d481cf239c88540c787da20741cf923521023e7200fc01f018b019480b40ad82de1ffa03ac43b0a55011e029804700de28a2023c0111326015402983b100ca0abc8238a0b006e00f440989530c2a17e41578b430baa0a0c1428e9318b64de418a882e806f14fca5c8a28806b012400fc6910d26011c007807507b6007c2c3919d0b121e4c056401f803e1a4c3489219008e003c01b86530c8a031c0b48035007e135201ac36b0189007e023803500ea1a4c348921907b6011c00780370caa03c401f80e701ca155c6e5801f0336317c23c858281e3272408d80e79aee155c8918066810f031c8d54075809a011e03a80370d261a444e1811b008e1b6c7da8a210aae11046bb40478d1e01d45188693146a021c333865523de2434023839b075a043438188110f76520a023c68f00ea28c434989c3006e1a4432a94a307224694023894a810f017403ac0750d2603c4043803701ce1a4c48080370aa203f41cd8f750caa528c34986910db63cd41c991a51ada06440d38e39265a314a07ec0370aa21a4c33c8f21075a272c053897d1f3e20443dd85c281e3021c03a80370caa47bc36d80f10aa23dd2078c0370d26039e28289ca810f1a4c3488655010e0aac8f7919d270e1b6c1ed857a810f021c3488693233a0aac9c390610af5021e34986910db601d401b80a7040a41e48ce938720ae24040af8157138214f480387af102a3e7c4be40758d261a4403a919d00ca06c401b4075806e1a4c34886530c8a01d436d81b104ce135203ac065279101ce29e836280a701940054047a9fe13fa01bc037008e1a445094047808e1a4432a805307b647bc48440538d22251c348868f001e1a4c023890908e627fc01289bf142e286c50c81e70b4211ec29f8a10809b003c9e44047808e1a4c3478691137e285c4a383cf05162862023c3db006e1a44509800f221900de349868f0d22195401b8a171436199c0238909009a251ca51839b021a20443dd83ad049e520a026c691008e0a0400e4047806e1a4450d868f142e1a4c4df8679009a251c0238a18809b19541ed91ee808f17e4a7385b903ce1f642d088030ad6170a01bc69100490076032804680130024039814b01e100260ba811702ee05a4a5384cb0afa11ac2bf814b003a4f2c0878075009a4814004802d224600dc32a86e0801315fc01f90170caa15fc0b4902d240a47a4359877b072e1b7c2ef8053068e0022026c519026a03f4026857d08d615fc043822107c1021e2be846b0afe01a622980871efd01362be82c3256a1acc235839500d2013407340fd805a09f420640758afa11ac2bf80fd0afa11ac2bf803f08a63e0403a40fd82521fcc2298dcb1f0203f200ed4a70afe007207acf810171022e04580a681d314f407a404381d20ef2010c43702aa0082003c007008500260038008825b001c2334129800e5482091c00703b9047e0038728822b001c1224111800e164a082c007248502c600380b08107001c04140a9800e02a2009c0070025040e00386f681fb001c48d40ed800e532a075c00721d903a6003910081bf001c53b40d3800e23aa067c00711dd033600386f28193001c51f40bf800e227205ec007122902e60038a0c8167001c45040a7800e2732051c00713a902860038954813f001c531409d800e29d204dc00713ad02660038a46812f001c4ee4095800e29f2048c00713dd02360038a5480ff001c526407d800e0efa03bc007132901d60038a6080d7001c4ce4069800e183a032c007012d01760038a3680af001c5154055800e2942025c6930093003c80b404185be010201cc00f218900de2f285d70d5e039c06e8038806b003c0b285368063001c0744025800e287200bc0070de6037a005c2c30285001e00580072a362442005c00b002200d4003c00b000e005c0188011130e024401240319f6a00c43568037149e28cc5138a1928ea1a442588763141218f44e4805d13d5001e01886cd000e002c02586730c620eec024898080971b3407540078d9a001c01883bb0c610126024800b079a3e64076839b0a761e444c240499f6a002c4c440478586019200bc031002e048c003401780163ed41c486730016005c02380251322015c02486090f22264c4c685050cfe232c1fb8d7a8093002c4c889850472264a023d4750022282451d91130f56292c3dd87e4802f19cc00584dd002e185c3d7911305ee1e44a3a839b076a3e644c040178016005c02383d51245011e1e080111b2e034a00bc6cd0ce613740188017081e444c3d792510d0a152441187df006d005e366800b0c1251d421a8016806f002c4c84035aa3623f2003c031000d00ce09e813a805f04c44e44017802e00960058996802f0f344c04007946a001c4c5400b801600c40d7951b000e244c51a802514a6292c0488339143628a42558017068229145059271006e027451e40178062001c005802514a6292c19c8a290122286c2ab80570ce6005c174886b035e28d4a8d86ad0d1e1de41a08a0b24e200dc0bb816d02b204a40fe8b86804b00c436680eb0c6227b41cd816d1f324f2c514400b9f6a001c514800b005e009401989ed006228d4a8d8631207a412c16180b305de292a019c0250062)))) (q (q (ReplayFast.packedGroup 6 0x46c2ab89930cce013c33f84ab2b6622dc8eb8703103e1e64275840511061cba027d185023d011601d811f0cde010407091850e5d010608f83a312260d5c045403b823e048c1cf86fe806714f436a400382b2000a017c53d01e500b67da80fc8057003cabf40278a7601d200ec03501a9003600680ec8037003c82c400d801e4442001cfbd06f6171c7df4001801a0074001803b02b2009c000807f149e006c4c8804d007219bc16883c114321fb42e281628007007401d8159004e000403f8a4f001e013400183c1076e2444aad8a3a803b00040158991003a293a015c027007601fc168802b0b8e1714016853d01f100ae03f803b004e4b1c40590411f6206fc519401d804e00bc01983b70d5e1d8c349803b00fe019421f86e50ff200ac1e0812f003900ce0328002805f00ec1ba802700fe272401782d3233e28ca013c03b00fe0e6c006837502b20e7c0a18123003619dc08b8a3b231a282430680ab074e06140d7923f146614f402087bf0aea15dc281848d08860b1a006c001149e00ec03f80270a7a0032013c03313d600d4a558a33004e01043cb89c9007632cc525404180fe1bec8b48a3a80670004527401b8076155c2a68001149e28cc01c8a18800300ec2ac807f0066478c00090150da618e40224001806600ec0008f9913d5000601991e3008200ec2ac851f00fe0e6c4f58a0909b6031c0a18a3301fa02ac00d867705aa045c8de8185096e000426a403380820c5c01d855900fe00cc40e90150df6282451d866d21c254d41cd8a330f7a05ec30d89111f3e264483c83530496292a019c041007615648e590770065011629f91ed0f5e4272020c9c907a600ec2ac86cd00fe0104022950923ae207480a86fb009e01440328ee907c626447cf8a0902f62442027c041008a54241b54045939200ec2ac807f23ae207437d82b71465010601d86cd0a3e01fc02280cd0082043a022c9c90076156403f8045143228248fd8d50808b2724022803b13d6147450c404582f62724343803b0ab201fc8eb881d0df6011402784ab13221bec3528aff0249013e03f89a11f3e247a022c03b0ab227248eb881d0df6207c3dd882121a21a1c1e986cd00fe045c16b916f075a41e40ab952f06a646a40e580450d6e28ec2cd83f709a6140c3518a4a808b01fc8708a3a808314f4519403b9f6a289a019ca4303f62542016c07f0bfe29e2015c56f00fd009e50c8065218900861e680c6801b28cc01a89ea801347fc2068042800300840da80010a320182000c027004215fc000800d00da016c0a98009081200ac9b2802c805711d479f4009804e0084006806d0afe002423a802b026a089c79f402b886e3cfa004c02100b6054c01380010afe49ec0158009005a01e4090803302763cfc6bc81ab1efd00b611981b5026a2c9c02284e6805700840da927b0afe145c083803a804f00ac02d80010042003403683e5004e41141f1857f000615f407a81291f6a144419583330fe62d242ec80ae80570084006806d07c606d40424027804206d4111936b01b10036000805b005a03740309365244a0eac941400180b6054c00083b720e1000602d815300f6016c1db806d24f600842bf805b07620004119800c8003016c10f80210afe01b493d821906d60ec40bc80890082018c0bb857d023a05b4027807100f2017c0008265001b11d41f28f3e800315fc2be855d00020f9400680270056049c1b4900d00d1003605a80bb0019000615280b708ea009c7998f39175e100c0008f2e809f01c403c804f00b5017e93d805b00be01e40388219076e0dac34b85b1009f175c2f38179009d01ee1db837280db01b4010804d00720024357805b0afe01ec111821f04ee1b8432286550ca654a412c407b804215fc09a8807244901b602d83b7004215fc403836a80bf008402d8135076e4d9202dc05b043e01b202dc0210a22016a01dc04d010e00ea02dc05f06d600842be857f0226016c084801107c6546432a865315b614cc4f58a2702b237242ab8a1880bf002402d832b00f60cbc1e080210afe03041eb81c928a6018c01480df0196007400582f50086019c02f9049087e19fc36984ab19b62d1c73682ed2265032e01081b50afe54a4467813e818300840da857f0062021628c810680f700842bf813328b600c4a9488cf036a04fa02dc05b01ba088c165405b8042013402d857f00da089c1b2802900620b742e8823d00be3dfa036c0210a3204d4010405b80b600842bf806d02263cfa036c021009a2c5c904836a80b7514c010804d0afe016c0148f3d00bf0bd42ad805e80b7514c010804d0afe0f4402d816d02d601b202dc04d16c646ac1b5402180424e1a019c1d728590086010810302a64234065939327da21ac0199209026e03043b1803b962e3cfa019c153211a040c014886b0cee06dc01080cb0a0606bc00894ad00660eb41db82fd288e11d402d813c80673cfc042803300f64bfa010c0f101964a6c8498227004203441d4803b0812044c3b18849165604dc23a413f820e0d9409f83b7086610bc14a81408197054c06581b6827b010c32d812d0a9e152c29e8214819704f4065944682870e8448841418052114c31040cb81ba19dc432832b06660cbc9c393bb0c7a186406585e30bde2cc209ed367294d04ee0a3821904fd03c611380f1004104e61d082988267) (ReplayFast.packedGroup 6 0xb400680070a7e004400a801f001e008c4c080370079003e006802d000e14fc0088015003e004c00c880b208240d2003c011002a007c7da8025144200e4007804b000e039401a836b1a8d009600a800d1f6a023c3378011003e278c3f7802d0a820a344a4802528b62702012d10b10163ec42fc83c506ee17340734015801a009400a8fb5005a1124047890b006320245114025802a008600689170022265c4048a40802b3ed4016800d0bf200240108a2d13e214fc0088013132e19bc36088131022202c3ec875320823ec44f882d1005a10ec22f84c302b247948e18a1f147214b42dd85cd046212c428886430c7212b42578b17078a0cc45248699020213dc17d8405002a168a010c0091f6a00342fc8011004a26244f192c710163e2c13c8021079a28843f990330c862892012c00d089200b2006c0310d9a007c006806500aa004409880770cd603240418025014e00d4340803f01ad009602a8031003e0194008807701221fe405090c5004a036c021805680630154046801100ee19ac018805f104243443e692ef005a03240418048806301540088077011a19ec30980651f6a015c2ac86cf103e1eec020800900624f3c053404180aa023402084dd002201dc05f80b3022a04ac064404180aa004403b866b011a19ec3098065004a017440f87bb0d42010401880090122042c02d405f8cf61d2202ec76500b73ed402b4049802201dc2cb91d907ee07cc05e403b8bf2157437a928b1ef614f4516861300761224514403b8a7a004403987ef021a278a01bc61510261f342fc92ec802f157428f853d002d009e0ac853d01de030a006c08d006e010c02b800d004a029c048802700a9003634880491f464fc4048800d00ae00b405083c10bf608bc30a805d206a02b431f87ac805b02e40168a0f00c226f4025805b13be3ed4500815900be004c0008a03016200ea030c05b13be3ed4500815900be261433780010bf20f148a7405f8022000202dc02d003e283a016c0011f6a28042ac805f137a016c4a2802d2395017e24a802d903a1bec016405b8172281433685f90c26017c5c781fb073655ac503402d802202e42fc805f0012016c016405f80be3ed42ac8a0080bf277c05c802101ed016e4c280ff0171014649180a1074623ca00bc01f0dea002400b8067025a002c2a5865c808f1abc31285e8808b2794423894a80873e8432980c4806f1a4c062402d88ca1aea013c55702b212ac33f82d30126046c1e291d30eae1e5c2744013873e00b2004c1b90002007c009800900865302004c01f002628b4070800908ca007c0098037008a055cab28a0f114a310c29f91851016287c8208027085207e45244045803e004c891804385ba56ca01bc01f14a5004e00484650bf203843098013006e010c1e095811f22055c1e989d113a6156429f904280870ec40218037803e0ec416e8b8f081a282c01b94c102ae077c5144043941600dc86089ca802701141d8800908ca004c9ea9341103a1beca7a94b9008614fc511401380260ec45c783c12b025554ac080090ab203ec021401380120ec4009804707824ff4ac0844908dd011e00980450762002423293d52682207437d8c432972288a009c3b12972010a004c0e101720ec411b804725fe0f0402d801300de007c004815700aa0114335855d0bf6015c04088bd25ca0c4c1af835d092602fc05986f0808f01140288097059e016c34380e1013e17ec06980cf002601bc04e8613048e15641e986cf0622208440f80470f9a1d641409527091a123c249805f04260d543a7405f87a647ac02f8a1a80a3016c03780450cd600d402888bd07a6028a02fc0651049004e009805b803e0232009c0e101720384022806f00be17ec02d80610782004c97240618cd60ec49fe809b06ae0f4c45e405b876201bc03093fd01d6044402d882080c30384037805f078217ec24892e480bf007c04a809d013e28d421d853b03a2016e3e692ee808b01dc4c9805b00de0114021405b9326007c07083b100b652e405485fd10163e2c9a0899680b7007c1d8805a808b007c1d8804500b70f049fe899707a625f2022c4650aba007c0228851135614fc8c284291346190c4d94045a682207437d8c431311010e07080430cce19ac035404381c2011416e8985008602e2022c03501c2280402280518c2615641254045803e03845074043803e038450791ef07824f540708a04807f0fdc0f9403b8a9a03bc00c403180861fe405e808d0c2600ec03b803123fe07ec0b2809900ae1a0c2ac86cf104243448ec80c88077010c01d809903f604c201dc0430ff2023401d803f2412045201fc59d0b6a3cfa01dc04307ae04c2004c065001100d6071802f808200bc01c8045049e01341e0811f08ca00d438b815b031e0002015c001007e00aa017c70300821abc08f8fb50c8e153429e80510e5e016c331801f023e00ec38b802f01d2244a02dcfb50c8e047c382805b0076532438b405b803e0102028c0411f6a191c21d801f023e14f4232803b220a1c5a020c05100820002028d5b30ab2038a020d5b30c26047c23280511f6a1cc432387df01f600ec410872f01c201040b986711325014638c8322809f1814aba40458076047c1278045132625f4333804f0e5e0144381853d19661e5c37d80e1235e23f2028c03b006a047c127804512fa)) (q (ReplayFast.packedGroup 4 0x5c244932300161a0c08c401780ca000c070800d07362e3c161805300a200a41ea8faf05624f54487401580220194017836b1e0d004e00f80051472000c91f801f00410016006853d001e153400285cb0c22006400a89e91016410429387e90952086c4f04005801a14f40028013002e157400f86f50036153400186b30cc608f42fc8e432726423c00e911f041200bc781401d82ae05ac0b6904308fa245a00dd1ff171e05b47214013800a1534006853d0006005421e88150dfa15dc246915d0a9a003429e8011020a01f47934005801a003c00181af0026123400c8015087a202c7c5801b13e200448ae8131020a01f4002825e803714f40ef818b00650056006853d0029006600f800d0a9a00ec0014013801a14f40098015887e53d2009c00d0bf24c52007c01102b20dd4001800d00260054007866f05a2006491f80071f3204e448b4019801a0dd40098015001e000c21e800d002a0b44337815906ea000c7cc8045027228e4023890c801f003c4c540158a9a009a007c003001a48fc47e8007132e184c02c40078c46006c0154003801a00b400a801f0022001c29f800f0032004c00e898b009a00e41e089870aae000a00ec1590a7e19bc027880b20823ec42dd83c1078a01349a189c28033003c0168015003e029400e89e4801f) (q (ReplayFast.packedGroup 2 0x1e001928b001600145168613000e0034514867b093e0014047400b800a010c0038003001a17e404792c7087a288ca61836f1292011c485400784c60016001800f000a002c4f28013000e27c2009c00f0016156400680111302279c24c89ec8017004c2ac8011001a1194032800301c2004c30985f9002a) (ReplayFast.packedGroup 0 0x2001c00192c500220024002800d121600c44c440098012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33441 : (runProg 6 (evenMask 217) (s33441,get4 s33441 0) p33441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h78 h96 h103 h106 h110 h111 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33441 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z967,(R (R Z5590 u32 32) u96 96),Z967,Z967⟩,⟨(R u106 Z1749 106),Z6933,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2759 53),(R Z7441 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4440 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,Z5962,Z1129,Z1129⟩,⟨(R (R u103 Z2024 103) u111 111),Z7068,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u57 Z3003 57),(R Z7596 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z440,(R (R Z5089 u32 32) u96 96),Z440,Z440⟩,⟨Z1319,(R Z6394 u52 52),Z1319,Z1319⟩,⟨(R Z2241 u111 111),Z7194,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,(R (R Z7728 u52 52) u110 110),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5327 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1474,(R Z6792 u64 64),Z1474,Z1474⟩,⟨Z2500,Z7298,Z2500,Z2500⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z5625 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R Z6968 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2845 117),(R Z7464 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4463 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,Z6074,Z1172,Z1172⟩,⟨(R u103 Z2065 103),Z7108,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z3074 u52 52) u64 64),(R Z7641 u52 52),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z535,Z5170,Z535,Z535⟩,⟨Z1351,Z6546,Z1351,Z1351⟩,⟨Z2299,Z7227,Z2299,Z2299⟩,⟨Z3417,(R Z7760 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z719 15),(R Z5386 u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1509,(R Z6835 u110 110),Z1509,Z1509⟩,⟨(R Z2635 u52 52),(R Z7340 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4264 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),(R Z7000 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2928 57),(R (R Z7484 u52 52) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4592,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z6170,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2128 121),(R Z7144 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3183,(R Z7665 u52 52),Z3183,Z3183⟩⟩,⟨⟨(R u4 Z566 4),Z5233,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1385,(R (R Z6694 u52 52) u110 110),Z1385,Z1385⟩,⟨Z2362,(R Z7244 u110 110),Z2362,Z2362⟩,⟨Z3530,(R Z7801 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5435 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,(R (R Z6882 u64 64) u111 111),Z1553,Z1553⟩,⟨(R u53 Z2721 53),(R Z7387 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4356 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,(R Z5703 u120 120),Z1113,Z1113⟩,⟨Z1962,(R (R Z7036 u52 52) u64 64),Z1962,Z1962⟩,⟨(R u121 Z2944 121),(R Z7530 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4672,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),Z6294,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z7176,Z2196,Z2196⟩,⟨(R Z3258 u111 111),(R Z7695 u52 52),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z633 78),(R Z5288 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1415 u32 32),(R Z6745 u111 111),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2456,(R Z7264 u64 64),Z2456,Z2456⟩,⟨Z3583,(R (R Z7837 u110 110) u111 111),Z3583,Z3583⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z5512 u32 32) u96 96),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1601 u96 96),Z6908,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2742 117),(R Z7419 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z6937,Z1789,Z1789⟩,⟨(R u117 Z2787 117),Z7445,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,Z5982,Z1135,Z1135⟩,⟨(R (R u103 Z2028 103) u111 111),Z7072,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u57 Z3013 57),(R Z7616 u52 52),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5118 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1334,Z6454,Z1334,Z1334⟩,⟨Z2252,(R Z7200 u52 52),Z2252,Z2252⟩,⟨Z3357,(R (R Z7732 u52 52) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5344 u32 32) u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1481,(R Z6804 u52 52),Z1481,Z1481⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7304 u111 111),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4138 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1018,Z1018⟩,⟨(R u68 Z1853 68),Z6973,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7472 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4467 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,Z6102,Z1179,Z1179⟩,⟨Z2083,Z7113,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7645,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z544 u79 79),Z5207,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,(R Z6590 u111 111),Z1367,Z1367⟩,⟨Z2318,Z7232,Z2318,Z2318⟩,⟨Z3424,(R (R Z7765 u64 64) u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u15 Z723 15),Z5395,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z6845 u111 111),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2647,(R Z7349 u110 110),Z2647,Z2647⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4286,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1087,(R (R Z5646 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7015 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2932 121),(R (R Z7488 u52 52) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4614,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6194,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u106 Z2176 106),Z7158,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3208 u110 110),(R Z7675 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5239 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1389,(R (R Z6708 u64 64) u111 111),Z1389,Z1389⟩,⟨Z2402,Z7248,Z2402,Z2402⟩,⟨Z3546,(R (R Z7816 u64 64) u111 111),Z3546,Z3546⟩⟩,⟨⟨Z859,(R (R (R Z5439 u32 32) u96 96) u120 120),Z859,Z859⟩,⟨(R u15 Z1567 15),Z6886,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u53 Z2726 53),(R (R Z7395 u52 52) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4372 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1117,(R Z5796 u114 114),Z1117,Z1117⟩,⟨(R Z1971 u110 110),Z7042,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2948 57),(R Z7555 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4714 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6310,Z1288,Z1288⟩,⟨Z2212,Z7180,Z2212,Z2212⟩,⟨(R Z3263 u111 111),(R Z7704 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z679 78),(R Z5298 u114 114),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1441 u96 96),Z6754,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2463,(R Z7281 u52 52),Z2463,Z2463⟩,⟨Z3593,(R (R Z7841 u64 64) u111 111),Z3593,Z3593⟩⟩,⟨⟨Z938,(R (R Z5516 u32 32) u96 96),Z938,Z938⟩,⟨Z1659,(R Z6915 u52 52),Z1659,Z1659⟩,⟨(R u117 Z2747 117),Z7425,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),(R (R Z5617 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z1803 103),(R Z6943 u111 111),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2807 53),(R Z7450 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4452 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R Z6021 u52 52),Z1160,Z1160⟩,⟨Z2044,(R Z7079 u111 111),Z2044,Z2044⟩,⟨(R u121 Z3037 121),(R (R Z7628 u52 52) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1338,(R Z6486 u52 52),Z1338,Z1338⟩,⟨(R u106 Z2269 106),Z7207,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3376,(R Z7747 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1495,Z6821,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7318 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4178 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5633 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),(R Z6980 u52 52),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),(R Z7476 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z304 u39 39),Z4484,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1186,Z6118,Z1186,Z1186⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7117 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7649 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5218 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R Z6638 u110 110),Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7236 u52 52),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3472,(R Z7785 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5408 u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1534 78),(R Z6861 u52 52),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2661,(R Z7361 u64 64),Z2661,Z2661⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4309,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1098,Z1098⟩,⟨Z1935,(R Z7026 u64 64),Z1935,Z1935⟩,⟨(R u121 Z2936 121),(R Z7509 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4628 u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z6214,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z7164 u111 111),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3233 u64 64),(R Z7679 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1393,Z6719,Z1393,Z1393⟩,⟨(R u15 Z2408 15),Z7252,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3563,(R (R Z7827 u110 110) u111 111),Z3563,Z3563⟩⟩,⟨⟨Z885,(R Z5451 u124 124),Z885,Z885⟩,⟨Z1571,(R Z6899 u52 52),Z1571,Z1571⟩,⟨(R u53 Z2732 53),Z7400,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4423 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1121,Z5822,Z1121,Z1121⟩,⟨(R Z1976 u110 110),(R Z7051 u52 52),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2955 57),Z7568,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z421 65),Z5057,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,Z6330,Z1300,Z1300⟩,⟨Z2224,(R Z7186 u52 52),Z2224,Z2224⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7710 u52 52),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z684 78),(R Z5302 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6768,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2472,(R (R Z7287 u110 110) u111 111),Z2472,Z2472⟩,⟨Z3599,(R (R Z7845 u64 64) u110 110),Z3599,Z3599⟩⟩,⟨⟨Z945,(R (R Z5520 u32 32) u96 96),Z945,Z945⟩,⟨(R u65 Z1692 65),Z6919,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),Z7429,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z6956 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),Z7455,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,(R (R (R Z4458 u32 32) u96 96) u124 124),Z228,Z228⟩,⟨Z1165,Z6038,Z1165,Z1165⟩,⟨(R u103 Z2057 103),Z7089,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z3041 121),Z7633,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z493,Z5130,Z493,Z493⟩,⟨Z1344,Z6510,Z1344,Z1344⟩,⟨(R u106 Z2279 106),Z7220,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3384,(R Z7756 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u15 Z715 15),Z5355,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1499,(R Z6827 u52 52),Z1499,Z1499⟩,⟨(R Z2582 u52 52),Z7334,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4204 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5637 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,(R Z6989 u111 111),Z1871,Z1871⟩,⟨(R u57 Z2921 57),(R Z7480 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨(R Z1203 u32 32),Z6146,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z7131,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3179 u64 64),(R Z7659 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z5228,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1377,(R Z6666 u52 52),Z1377,Z1377⟩,⟨(R Z2347 u111 111),Z7240,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3495,(R (R Z7793 u64 64) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z811,Z5423,Z811,Z811⟩,⟨Z1544,(R Z6876 u52 52),Z1544,Z1544⟩,⟨(R (R Z2715 u114 114) u120 120),(R Z7374 u111 111),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4320 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,Z5685,Z1105,Z1105⟩,⟨Z1948,(R (R Z7032 u52 52) u110 110),Z1948,Z1948⟩,⟨(R u121 Z2940 121),(R Z7519 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4644,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z6270,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7170 u52 52) u111 111),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3242,(R (R Z7684 u64 64) u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u15 Z615 15),(R Z5279 u114 114),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1403,Z6733,Z1403,Z1403⟩,⟨(R u15 Z2417 15),(R Z7256 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3575,(R Z7833 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z895,Z5493,Z895,Z895⟩,⟨Z1592,Z6904,Z1592,Z1592⟩,⟨(R u117 Z2738 117),(R Z7408 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4435 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5839 u114 114) u120 120),Z1125,Z1125⟩,⟨(R u103 Z2010 103),Z7062,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2999,Z7582,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),Z5071,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z6354,Z1311,Z1311⟩,⟨(R Z2237 u111 111),Z7190,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3325,(R Z7720 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z692 78),(R Z5310 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1470,Z6787,Z1470,Z1470⟩,⟨(R Z2479 u64 64),(R (R Z7292 u52 52) u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3633,(R (R (R Z7849 u52 52) u110 110) u111 111),Z3633,Z3633⟩⟩,⟨⟨Z958,Z5564,Z958,Z958⟩,⟨Z1724,Z6924,Z1724,Z1724⟩,⟨(R u53 Z2755 53),(R Z7433 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,(R (R Z5591 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1761 u114 114),Z6934,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2760 53),(R Z7442 u52 52),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4442 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,Z5966,Z1130,Z1130⟩,⟨(R (R u103 Z2025 103) u111 111),Z7069,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u57 Z3010 57),Z7599,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5102 u32 32) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1325,Z6422,Z1325,Z1325⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,⟨Z3352,(R (R Z7729 u64 64) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5332,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1475,Z6798,Z1475,Z1475⟩,⟨(R (R Z2501 u110 110) u111 111),Z7299,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z6970 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7465 u111 111),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4464 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1176,Z6078,Z1176,Z1176⟩,⟨Z2067,Z7110,Z2067,Z2067⟩,⟨(R Z3075 u64 64),(R Z7642 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z5195 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1353,(R Z6562 u52 52),Z1353,Z1353⟩,⟨Z2308,Z7228,Z2308,Z2308⟩,⟨Z3418,(R Z7761 u52 52),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z720 15),Z5389,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1518,(R Z6836 u111 111),Z1518,Z1518⟩,⟨Z2639,(R Z7341 u52 52),Z2639,Z2639⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4266,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z7006 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R (R Z7485 u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4598 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6174,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2164 106),Z7146,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3199,(R Z7666 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z574 68),Z5234,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1386,(R (R Z6697 u64 64) u110 110),Z1386,Z1386⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7245 u111 111),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3531,(R Z7806 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5436 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1564,(R (R Z6883 u52 52) u64 64),Z1564,Z1564⟩,⟨(R u53 Z2722 53),(R Z7389 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4362,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z5705 u124 124),Z1114,Z1114⟩,⟨Z1963,Z7037,Z1963,Z1963⟩,⟨(R u121 Z2945 121),(R Z7537 u52 52),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z384,(R (R Z4678 u114 114) u120 120),Z384,Z384⟩,⟨(R u121 Z1279 121),Z6298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z7177,Z2198,Z2198⟩,⟨Z3259,(R Z7696 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z634 78),Z5290,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),(R Z6746 u52 52),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2458,(R Z7275 u111 111),Z2458,Z2458⟩,⟨Z3586,(R (R Z7838 u52 52) u110 110),Z3586,Z3586⟩⟩,⟨⟨(R Z915 u114 114),(R (R Z5513 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6911,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7421 u52 52),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1790 u39 39),Z6938,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2788 117),Z7447,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,Z5986,Z1151,Z1151⟩,⟨(R (R u103 Z2029 103) u111 111),Z7074,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u57 Z3014 57),(R Z7620 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z5119 u32 32) u96 96),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1335,Z6456,Z1335,Z1335⟩,⟨Z2259,(R Z7201 u64 64),Z2259,Z2259⟩,⟨Z3359,(R Z7740 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5345 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1484,(R Z6805 u64 64),Z1484,Z1484⟩,⟨(R Z2505 u111 111),(R Z7305 u52 52),(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4139 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1027 53),(R (R Z5630 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z6976,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7473 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z274 78),(R (R Z4468 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1180,Z6106,Z1180,Z1180⟩,⟨(R u57 Z2095 57),(R Z7114 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7646,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z5209 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1368,(R Z6600 u64 64),Z1368,Z1368⟩,⟨Z2319,Z7233,Z2319,Z2319⟩,⟨Z3427,(R (R Z7767 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u15 Z724 15),Z5396,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1531,(R Z6847 u64 64),Z1531,Z1531⟩,⟨Z2648,(R Z7350 u111 111),Z2648,Z2648⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z7021 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2933 121),Z7501,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4620,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6196,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u106 Z2177 106),(R Z7160 u111 111),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3209 u110 110),(R Z7676 u52 52),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5240 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1390,(R (R Z6710 u52 52) u64 64),Z1390,Z1390⟩,⟨Z2404,Z7249,Z2404,Z2404⟩,⟨Z3547,(R (R Z7817 u52 52) u64 64),Z3547,Z3547⟩⟩,⟨⟨Z864,(R (R (R Z5440 u32 32) u96 96) u124 124),Z864,Z864⟩,⟨Z1568,Z6889,Z1568,Z1568⟩,⟨(R u53 Z2728 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4374,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R Z5807 u120 120),Z1118,Z1118⟩,⟨(R Z1972 u110 110),Z7043,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2950 57),(R (R Z7564 u52 52) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4721 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1290,Z6314,Z1290,Z1290⟩,⟨Z2215,Z7182,Z2215,Z2215⟩,⟨Z3293,Z7706,Z3293,Z3293⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5299 u114 114) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6761 u111 111),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2465,(R Z7282 u64 64),Z2465,Z2465⟩,⟨Z3594,(R (R Z7842 u52 52) u64 64),Z3594,Z3594⟩⟩,⟨⟨Z940,(R (R (R Z5517 u32 32) u96 96) u120 120),Z940,Z940⟩,⟨(R u1 Z1663 1),(R Z6916 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),Z7426,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3877,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z5618 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1808 103),(R Z6944 u52 52),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2808 53),(R Z7451 u52 52),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R Z6022 u52 52),Z1161,Z1161⟩,⟨Z2046,(R Z7080 u52 52),Z2046,Z2046⟩,⟨(R u121 Z3038 121),(R (R Z7629 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1339,(R Z6488 u52 52),Z1339,Z1339⟩,⟨(R u106 Z2270 106),(R Z7213 u52 52),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3378,(R Z7753 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z712 15),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1496,Z6823,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7330 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4201 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z6981 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z7477 u52 52),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z310,Z4486,Z310,Z310⟩,⟨Z1192,Z6126,Z1192,Z1192⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7122,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7650 u52 52),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5222 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1374,(R Z6646 u52 52),Z1374,Z1374⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7237 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3488,(R Z7786 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z797 78),Z5411,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1535,(R Z6862 u64 64),Z1535,Z1535⟩,⟨Z2665,(R Z7367 u111 111),Z2665,Z2665⟩,Z3743⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4310,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1101,Z1101⟩,⟨Z1937,(R Z7028 u111 111),Z1937,Z1937⟩,⟨(R u121 Z2937 121),(R Z7510 u52 52),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4636 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R Z6226 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z7165 u52 52),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3234 u64 64),(R Z7681 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1394,Z6725,Z1394,Z1394⟩,⟨(R u15 Z2411 15),(R Z7253 u110 110),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3566,(R (R Z7830 u52 52) u111 111),Z3566,Z3566⟩⟩,⟨⟨Z888,(R Z5485 u124 124),Z888,Z888⟩,⟨(R u15 Z1572 15),(R Z6900 u64 64),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u53 Z2735 53),Z7401,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4424 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1122,(R Z5834 u120 120),Z1122,Z1122⟩,⟨(R u103 Z2004 103),(R Z7052 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7576 u52 52),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5060 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R Z6338 u111 111),Z1302,Z1302⟩,⟨Z2225,(R Z7187 u64 64),Z2225,Z2225⟩,⟨(R (R Z3314 u96 96) u120 120),Z7713,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z686 78),Z5305,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6781,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2475 u64 64),(R (R Z7288 u52 52) u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3603,(R (R Z7846 u52 52) u111 111),Z3603,Z3603⟩⟩,⟨⟨Z950,Z5530,Z950,Z950⟩,⟨(R u65 Z1700 65),Z6920,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2752 117),(R Z7430 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z6957 u52 52),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),(R Z7458 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1166,Z6042,Z1166,Z1166⟩,⟨(R u103 Z2058 103),(R Z7093 u52 52),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z3050 u124 124),Z7637,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u15 Z512 15),Z5131,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1346,(R Z6521 u111 111),Z1346,Z1346⟩,⟨(R u106 Z2281 106),Z7221,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3412,(R Z7757 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z716 15),Z5356,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1500,(R Z6828 u64 64),Z1500,Z1500⟩,⟨Z2585,Z7335,Z2585,Z2585⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4261 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),(R Z6990 u52 52),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2922 57),(R Z7481 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4502 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R Z6154 u110 110),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),(R Z7135 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3180 u64 64),Z7661,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5229 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1378,(R Z6668 u52 52),Z1378,Z1378⟩,⟨Z2350,Z7241,Z2350,Z2350⟩,⟨Z3498,(R (R Z7794 u52 52) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z5424,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1545 78),(R (R Z6879 u52 52) u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7380 u111 111),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4322,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1107,Z5686,Z1107,Z1107⟩,⟨Z1951,(R (R Z7033 u64 64) u110 110),Z1951,Z1951⟩,⟨(R u121 Z2941 121),(R Z7520 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4648,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z6278 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z7171 u64 64) u111 111),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3244,(R (R Z7685 u52 52) u111 111),Z3244,Z3244⟩⟩,⟨⟨Z618,(R Z5281 u120 120),Z618,Z618⟩,⟨Z1404,Z6734,Z1404,Z1404⟩,⟨(R u15 Z2420 15),Z7259,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3577,(R Z7834 u111 111),Z3577,Z3577⟩⟩,⟨⟨Z901,Z5502,Z901,Z901⟩,⟨Z1594,Z6905,Z1594,Z1594⟩,⟨(R u117 Z2739 117),(R Z7409 u52 52),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4436 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,Z5852,Z1126,Z1126⟩,⟨(R u103 Z2013 103),(R Z7065 u111 111),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z3000 57),(R Z7586 u52 52),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),Z5072,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,Z6358,Z1313,Z1313⟩,⟨(R Z2238 u111 111),Z7191,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3331,(R Z7721 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z695 78),Z5312,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1471,(R Z6789 u110 110),Z1471,Z1471⟩,⟨Z2497,Z7295,Z2497,Z2497⟩,⟨Z3635,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3635,Z3635⟩⟩,⟨⟨Z961,Z5571,Z961,Z961⟩,⟨(R Z1734 u42 42),Z6926,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2756 53),Z7434,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,(R (R (R Z5592 u32 32) u96 96) u114 114),Z969,Z969⟩,⟨Z1765,Z6935,Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z7443 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4443 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,Z5970,Z1132,Z1132⟩,⟨(R u103 Z2026 103),Z7070,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z3011 57),(R Z7603 u52 52),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),Z5107,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1328,Z6426,Z1328,Z1328⟩,⟨Z2248,(R Z7198 u110 110),Z2248,Z2248⟩,⟨Z3353,(R (R Z7730 u52 52) u111 111),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5340 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1476,Z6800,Z1476,Z1476⟩,⟨(R (R Z2502 u110 110) u111 111),Z7301,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z6971,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),(R Z7466 u52 52),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z264,(R (R Z4465 u32 32) u96 96),Z264,Z264⟩,⟨Z1177,(R Z6086 u110 110),Z1177,Z1177⟩,⟨Z2071,Z7111,Z2071,Z2071⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7643,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z5202 u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,(R Z6568 u64 64),Z1358,Z1358⟩,⟨Z2313,Z7229,Z2313,Z2313⟩,⟨Z3420,(R Z7762 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z721 15),Z5390,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6837 u52 52),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2645,(R Z7342 u64 64),Z2645,Z2645⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4278,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1070,Z1070⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7008 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 Z2930 121),(R (R Z7486 u52 52) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4606 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1231 u120 120),Z6186,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2166 106),(R Z7149 u111 111),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3205 u110 110),(R Z7672 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5235 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1387,(R (R Z6702 u52 52) u111 111),Z1387,Z1387⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z7246 u52 52),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3534,(R Z7807 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5437 u32 32) u96 96) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1565 15),Z6884,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u53 Z2724 53),(R Z7390 u52 52),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4370 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z5792 u120 120),Z1115,Z1115⟩,⟨Z1966,Z7038,Z1966,Z1966⟩,⟨Z2946,(R Z7544 u52 52),Z2946,Z2946⟩⟩,⟨⟨Z387,(R (R Z4682 u114 114) u124 124),Z387,Z387⟩,⟨(R u121 Z1280 121),Z6302,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z7178,Z2207,Z2207⟩,⟨(R Z3260 u111 111),Z7699,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z635 78),Z5291,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1422,Z6749,Z1422,Z1422⟩,⟨Z2459,(R Z7276 u52 52),Z2459,Z2459⟩,⟨Z3589,(R (R Z7839 u64 64) u110 110),Z3589,Z3589⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z5514 u32 32) u96 96),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6913 u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u117 Z2744 117),Z7423,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5596 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z1796 103),Z6940,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2789 117),Z7448,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,Z6002,Z1157,Z1157⟩,⟨Z2030,Z7076,Z2030,Z2030⟩,⟨(R u57 Z3015 57),(R Z7621 u52 52),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5120 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,Z6470,Z1336,Z1336⟩,⟨Z2261,Z7204,Z2261,Z2261⟩,⟨Z3373,(R Z7745 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1485,(R Z6816 u52 52),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7306 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4140 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R Z5631 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R Z6978 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7474,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z277,Z4478,Z277,Z277⟩,⟨Z1181,Z6110,Z1181,Z1181⟩,⟨(R u57 Z2100 57),(R Z7115 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7647,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,Z5214,Z546,Z546⟩,⟨Z1370,(R Z6622 u52 52),Z1370,Z1370⟩,⟨Z2320,(R Z7234 u110 110),Z2320,Z2320⟩,⟨Z3470,(R (R Z7768 u52 52) u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z725 15),(R Z5399 u120 120),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1532 78),(R Z6854 u52 52),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2649,(R Z7351 u52 52),Z2649,Z2649⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1090,Z1090⟩,⟨(R u117 Z1917 117),(R Z7024 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2934 121),Z7502,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4624,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1235,Z6206,Z1235,Z1235⟩,⟨(R u106 Z2178 106),(R Z7161 u52 52),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3211,(R Z7677 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1391,(R (R Z6712 u52 52) u64 64),Z1391,Z1391⟩,⟨(R u15 Z2405 15),Z7250,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3548,(R Z7821 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z879,(R (R Z5441 u32 32) u96 96),Z879,Z879⟩,⟨(R u15 Z1569 15),Z6895,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u53 Z2729 53),(R (R Z7397 u52 52) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4386,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R Z5813 u120 120),Z1119,Z1119⟩,⟨(R Z1974 u110 110),Z7047,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2951 57),(R (R Z7565 u64 64) u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4722 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z6322,Z1296,Z1296⟩,⟨Z2219,(R Z7184 u110 110),Z2219,Z2219⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7708 u110 110),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5300 u114 114) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6762 u52 52),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2467,(R Z7284 u111 111),Z2467,Z2467⟩,⟨Z3595,(R (R Z7843 u110 110) u111 111),Z3595,Z3595⟩⟩,⟨⟨Z941,(R (R (R Z5518 u32 32) u96 96) u124 124),Z941,Z941⟩,⟨(R u1 Z1668 1),Z6917,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u117 Z2749 117),Z7427,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R Z6945 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2810 53),(R Z7452 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,Z6030,Z1163,Z1163⟩,⟨Z2047,(R Z7081 u64 64),Z2047,Z2047⟩,⟨(R u121 Z3039 121),(R (R Z7630 u52 52) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5125 u32 32) u96 96),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1340,(R Z6492 u64 64),Z1340,Z1340⟩,⟨(R u106 Z2272 106),Z7217,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3380,Z7754,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z5350 u32 32) u96 96),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1497,(R Z6825 u110 110),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7332,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4202 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),Z6986,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),(R Z7478 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u103 Z323 103),Z4488,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1195,Z6130,Z1195,Z1195⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7125 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3158,(R Z7651 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z5226,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,(R Z6658 u110 110),Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u111 111),Z7238,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3489,(R Z7788 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z799 78),(R Z5413 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u78 Z1536 78),(R Z6872 u52 52),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7368 u52 52),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3745⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4318 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z5652 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1939,(R Z7030 u64 64),Z1939,Z1939⟩,⟨(R u121 Z2938 121),(R Z7511 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4638 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1265 121),Z6246,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7166 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3235 u64 64),(R (R Z7682 u110 110) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5245 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1397,(R Z6729 u52 52),Z1397,Z1397⟩,⟨Z2413,(R Z7254 u111 111),Z2413,Z2413⟩,⟨Z3568,(R (R Z7831 u64 64) u111 111),Z3568,Z3568⟩⟩,⟨⟨Z891,Z5486,Z891,Z891⟩,⟨(R u15 Z1573 15),Z6901,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u53 Z2736 53),Z7403,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4433 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z5835 u124 124),Z1123,Z1123⟩,⟨(R u103 Z2007 103),Z7053,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u121 Z2979 121),(R Z7577 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5065,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R Z6342 u52 52),Z1305,Z1305⟩,⟨Z2235,Z7188,Z2235,Z2235⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7715 u111 111),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5308 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z6782,Z1447,Z1447⟩,⟨(R Z2477 u64 64),(R (R Z7290 u52 52) u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R (R Z7847 u64 64) u111 111),Z3613,Z3613⟩⟩,⟨⟨Z952,Z5559,Z952,Z952⟩,⟨Z1706,Z6921,Z1706,Z1706⟩,⟨Z2753,(R Z7431 u111 111),Z2753,Z2753⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z6958 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2843 117),(R Z7459 u52 52),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4461 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1167,Z6046,Z1167,Z1167⟩,⟨(R u103 Z2060 103),(R Z7105 u52 52),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3068,(R Z7639 u110 110),Z3068,Z3068⟩⟩,⟨⟨Z517,Z5136,Z517,Z517⟩,⟨Z1347,(R Z6526 u52 52),Z1347,Z1347⟩,⟨(R Z2293 u124 124),(R Z7224 u111 111),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3413,(R Z7758 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z717 15),Z5361,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1505,Z6831,Z1505,Z1505⟩,⟨Z2613,Z7337,Z2613,Z2613⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4262 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6991 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2926 57),(R Z7482 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4506,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1209,(R Z6162 u52 52),Z1209,Z1209⟩,⟨(R u121 Z2125 121),(R Z7136 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3181 u64 64),(R Z7663 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5231 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1379,(R Z6682 u52 52),Z1379,Z1379⟩,⟨Z2351,Z7242,Z2351,Z2351⟩,⟨Z3501,(R (R Z7795 u64 64) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5431 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1546 78),(R (R Z6880 u64 64) u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7385 u111 111),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4334,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z5692,Z1108,Z1108⟩,⟨Z1954,(R (R Z7034 u52 52) u111 111),Z1954,Z1954⟩,⟨(R u121 Z2942 121),Z7525,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4654,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1274 121),(R Z6282 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,(R (R Z7172 u52 52) u64 64),Z2189,Z2189⟩,⟨Z3246,(R (R Z7686 u64 64) u111 111),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z631 78),Z5283,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1409,Z6736,Z1409,Z1409⟩,⟨Z2454,(R Z7262 u111 111),Z2454,Z2454⟩,⟨Z3581,(R Z7835 u52 52),Z3581,Z3581⟩⟩,⟨⟨Z911,(R Z5506 u124 124),Z911,Z911⟩,⟨Z1597,Z6906,Z1597,Z1597⟩,⟨(R u117 Z2740 117),Z7415,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨Z175,(R (R Z4438 u32 32) u96 96),Z175,Z175⟩,⟨Z1127,(R Z5872 u124 124),Z1127,Z1127⟩,⟨(R u103 Z2016 103),(R Z7066 u52 52),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3001 57),(R Z7587 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5075 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,Z6362,Z1315,Z1315⟩,⟨Z2239,Z7192,Z2239,Z2239⟩,⟨Z3337,(R Z7724 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5314 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1472,(R Z6790 u111 111),Z1472,Z1472⟩,⟨Z2498,Z7296,Z2498,Z2498⟩,⟨Z3637,(R (R (R Z7851 u52 52) u64 64) u110 110),Z3637,Z3637⟩⟩,⟨⟨Z964,(R Z5583 u120 120),Z964,Z964⟩,⟨(R u106 Z1740 106),(R Z6929 u111 111),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2757 53),Z7436,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5593 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1787 u39 39),Z6936,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2762 53),Z7444,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4444 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,Z5974,Z1134,Z1134⟩,⟨(R (R u103 Z2027 103) u111 111),Z7071,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u57 Z3012 57),(R Z7609 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5115 u32 32) u96 96),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1329,(R Z6442 u52 52),Z1329,Z1329⟩,⟨Z2250,(R Z7199 u111 111),Z2250,Z2250⟩,⟨Z3355,(R (R Z7731 u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5343 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1479,(R Z6803 u111 111),Z1479,Z1479⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7303 u110 110),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4137 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z6972,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7467 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4466 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,(R Z6094 u52 52),Z1178,Z1178⟩,⟨(R Z2082 u120 120),Z7112,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7644,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z543,Z5206,Z543,Z543⟩,⟨Z1364,Z6578,Z1364,Z1364⟩,⟨Z2316,Z7230,Z2316,Z2316⟩,⟨Z3422,(R (R Z7763 u110 110) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z722 15),(R Z5393 u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1523 u14 14) u32 32),Z6842,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2646,Z7345,Z2646,Z2646⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4282,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R (R Z5645 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7014 u52 52),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u121 Z2931 121),(R (R Z7487 u64 64) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4610 u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6190,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 Z2171 106),(R Z7156 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3207 u110 110),(R Z7674 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5238 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1388,(R (R Z6705 u64 64) u111 111),Z1388,Z1388⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7247 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3536,(R (R Z7814 u64 64) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5438 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1566,Z6885,Z1566,Z1566⟩,⟨(R u53 Z2725 53),(R (R Z7392 u110 110) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4371 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1116,Z5795,Z1116,Z1116⟩,⟨Z1969,Z7041,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z7550 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4686 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1282,Z6306,Z1282,Z1282⟩,⟨Z2210,Z7179,Z2210,Z2210⟩,⟨(R Z3261 u111 111),(R Z7703 u52 52),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z651 u79 79),Z5297,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1423,Z6752,Z1423,Z1423⟩,⟨Z2461,(R Z7280 u111 111),Z2461,Z2461⟩,⟨Z3591,(R (R Z7840 u52 52) u111 111),Z3591,Z3591⟩⟩,⟨⟨Z935,(R (R (R Z5515 u32 32) u96 96) u114 114),Z935,Z935⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6914 u111 111),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u117 Z2745 117),Z7424,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5597 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1802 103),(R Z6942 u110 110),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z7449 u110 110),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4450 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨Z2042,Z7077,Z2042,Z2042⟩,⟨(R u121 Z3036 121),(R Z7625 u52 52),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1337,(R Z6482 u111 111),Z1337,Z1337⟩,⟨(R Z2264 u42 42),Z7205,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3375,(R Z7746 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5347 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1487,Z6819,Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7317 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4174 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R Z6979 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),(R Z7475 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z281,Z4482,Z281,Z281⟩,⟨Z1182,Z6114,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z7116 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7648 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z5215,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1372,Z6630,Z1372,Z1372⟩,⟨Z2321,(R Z7235 u111 111),Z2321,Z2321⟩,⟨Z3471,(R Z7775 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z758,(R (R Z5404 u114 114) u120 120),Z758,Z758⟩,⟨Z1533,(R Z6855 u64 64),Z1533,Z1533⟩,⟨Z2660,(R Z7352 u64 64),Z2660,Z2660⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4306,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1093,Z1093⟩,⟨Z1924,(R Z7025 u52 52),Z1924,Z1924⟩,⟨(R u121 Z2935 121),Z7506,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4626 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1239 57),Z6210,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2182 106),(R Z7162 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3232 u64 64),(R Z7678 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5242 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1392,Z6716,Z1392,Z1392⟩,⟨Z2407,Z7251,Z2407,Z2407⟩,⟨Z3550,(R Z7825 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z882,(R (R Z5442 u32 32) u96 96),Z882,Z882⟩,⟨(R u15 Z1570 15),(R Z6898 u111 111),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u53 Z2731 53),Z7399,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4410 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1120,Z5821,Z1120,Z1120⟩,⟨(R Z1975 u110 110),(R Z7050 u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2953 57),(R (R Z7566 u52 52) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4723 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z6326,Z1299,Z1299⟩,⟨Z2223,(R Z7185 u111 111),Z2223,Z2223⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7709 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5301 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1444 u124 124),Z6767,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2469,(R Z7285 u52 52),Z2469,Z2469⟩,⟨Z3596,(R (R Z7844 u52 52) u110 110),Z3596,Z3596⟩⟩,⟨⟨Z942,(R (R Z5519 u32 32) u96 96),Z942,Z942⟩,⟨(R u65 Z1689 65),Z6918,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2750 117),Z7428,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),(R (R Z5620 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6953,Z1818,Z1818⟩,⟨(R u53 Z2817 53),Z7453,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,(R (R (R Z4456 u32 32) u96 96) u120 120),Z225,Z225⟩,⟨Z1164,Z6034,Z1164,Z1164⟩,⟨(R Z2052 u39 39),Z7083,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z3040 121),(R (R Z7632 u52 52) u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5126 u32 32) u96 96),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1341,Z6494,Z1341,Z1341⟩,⟨Z2273,Z7218,Z2273,Z2273⟩,⟨Z3382,(R Z7755 u110 110),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5351 u32 32) u96 96),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1498,(R Z6826 u111 111),Z1498,Z1498⟩,⟨(R Z2581 u52 52),Z7333,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4203 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5636 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),(R Z6988 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2920 57),(R Z7479 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4490 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1198,Z6142,Z1198,Z1198⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7126 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3177,(R Z7657 u111 111),Z3177,Z3177⟩⟩,⟨⟨(R u4 Z557 4),Z5227,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1376,(R Z6662 u111 111),Z1376,Z1376⟩,⟨(R Z2346 u110 110),Z7239,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3493,(R (R Z7792 u52 52) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5418 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u78 Z1543 78),(R Z6873 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7369 u64 64),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3746⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4319 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R Z5684 u124 124),Z1104,Z1104⟩,⟨Z1942,(R (R Z7031 u110 110) u111 111),Z1942,Z1942⟩,⟨(R u121 Z2939 121),(R Z7518 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4640 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z6266,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2186 106),(R (R Z7168 u52 52) u110 110),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3237,(R (R Z7683 u52 52) u110 110),Z3237,Z3237⟩⟩,⟨⟨Z599,(R (R Z5246 u32 32) u96 96),Z599,Z599⟩,⟨Z1398,(R Z6730 u64 64),Z1398,Z1398⟩,⟨(R u15 Z2414 15),(R Z7255 u52 52),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3574,(R (R Z7832 u52 52) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z892,Z5492,Z892,Z892⟩,⟨Z1590,Z6902,Z1590,Z1590⟩,⟨(R u117 Z2737 117),Z7405,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4434 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,Z5837,Z1124,Z1124⟩,⟨(R u103 Z2009 103),Z7056,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7579,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5069 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z6344 u52 52),Z1310,Z1310⟩,⟨(R Z2236 u111 111),Z7189,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7719 u110 110),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5309 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1469,Z6785,Z1469,Z1469⟩,⟨(R Z2478 u64 64),(R (R Z7291 u64 64) u111 111),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,(R (R Z7848 u52 52) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z954,(R Z5560 u114 114),Z954,Z954⟩,⟨Z1712,Z6923,Z1712,Z1712⟩,⟨(R u53 Z2754 53),(R Z7432 u52 52),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z6965,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7460 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4462 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1169,Z6058,Z1169,Z1169⟩,⟨(R u103 Z2061 103),Z7107,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7640 u111 111),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨Z529,(R Z5161 u120 120),Z529,Z529⟩,⟨Z1349,(R Z6528 u52 52),Z1349,Z1349⟩,⟨Z2295,(R Z7225 u52 52),Z2295,Z2295⟩,⟨Z3415,(R Z7759 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z718 15),Z5382,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1507,Z6833,Z1507,Z1507⟩,⟨(R Z2634 u52 52),(R Z7339 u110 110),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4263 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R Z6998 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2927 57),(R (R Z7483 u110 110) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4508,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R Z6164 u52 52),Z1211,Z1211⟩,⟨(R u121 Z2126 121),(R Z7143 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3182 u64 64),(R Z7664 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5232 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1384,(R (R Z6690 u110 110) u111 111),Z1384,Z1384⟩,⟨Z2356,Z7243,Z2356,Z2356⟩,⟨Z3505,(R (R Z7796 u52 52) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5434 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1548 u96 96),(R (R Z6881 u52 52) u111 111),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7386 u52 52),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4336,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R Z5696 u114 114),Z1110,Z1110⟩,⟨Z1957,(R (R Z7035 u64 64) u111 111),Z1957,Z1957⟩,⟨(R u121 Z2943 121),(R Z7528 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4668,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1276 121),(R Z6286 u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z7173,Z2194,Z2194⟩,⟨Z3255,(R (R Z7687 u52 52) u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z632 78),(R Z5286 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1410,Z6742,Z1410,Z1410⟩,⟨Z2455,(R Z7263 u52 52),Z2455,Z2455⟩,⟨Z3582,(R Z7836 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z5509 u32 32) u96 96),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6907,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u117 Z2741 117),Z7417,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4439 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,Z5954,Z1128,Z1128⟩,⟨(R u103 Z2022 103),(R Z7067 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u57 Z3002 57),(R Z7595 u52 52),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z436,Z5080,Z436,Z436⟩,⟨Z1316,Z6378,Z1316,Z1316⟩,⟨(R Z2240 u111 111),Z7193,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,(R (R Z7727 u110 110) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5319,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1473,(R Z6791 u52 52),Z1473,Z1473⟩,⟨Z2499,Z7297,Z2499,Z2499⟩,⟨Z3641,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3641,Z3641⟩⟩,⟨⟨Z966,(R (R Z5589 u32 32) u96 96),Z966,Z966⟩,⟨(R u106 Z1743 106),(R Z6931 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2758 53),Z7438,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33441 ok33441)
