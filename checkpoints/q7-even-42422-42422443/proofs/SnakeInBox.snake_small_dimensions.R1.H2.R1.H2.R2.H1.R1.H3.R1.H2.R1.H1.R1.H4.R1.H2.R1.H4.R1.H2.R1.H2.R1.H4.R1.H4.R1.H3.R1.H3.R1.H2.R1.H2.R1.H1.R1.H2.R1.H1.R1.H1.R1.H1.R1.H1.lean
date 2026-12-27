import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 12482723884) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 103364428587034) (lf 14564335817) (lf 14564335817)) (node (lf 62129856913489) (lf 882802294725836832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1646745) (lf 8925855788) (lf 1646745) (lf 1646745)) (node (lf 1351139264859291684) (lf 9371765743541136310324) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 6107619411) (lf 140752723574840) (lf 6107619411) (lf 6107619411)) (node (lf 16577667257) (lf 882809992380973118) (lf 16577667257) (lf 16577667257))) (node (node (lf 12013756563) (lf 102263507779642) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 13690847308) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 891809492638416908) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 1153043564356943952) (lf 3416479) (lf 3416479))) (node (node (lf 120407194820755) (lf 1144040758250029158) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200551866527) (lf 1144052852273938544) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454227529) (lf 882802293920530452) (lf 62129454227529) (lf 62129454227529)) (lf 3522869))) (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 1144039658134208556) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 1022431475360464928) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 828759099465728036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7453250302387237781643) (lf 112159112134702) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 12080513076) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 17181409379) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153055660596461752) (lf 999907980739330118) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 100615985504407) (lf 5637783557) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 14362001486) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418639) (lf 5903633721598635327502) (lf 69825364418639) (lf 69825364418639)) (lf 3162383)) (node (node (lf 14832607387) (lf 1294382) (lf 14832607387) (lf 14832607387)) (node (lf 14161600707) (lf 1022435872064864268) (lf 14161600707) (lf 14161600707)) (node (lf 1007727) (lf 990906277163565076) (lf 1007727) (lf 1007727)) (lf 3473729))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1135007169977434158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960629901) (lf 1022418281623388198) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566549) (lf 103365905530918) (lf 8389566549) (lf 8389566549))) (node (node (lf 79174434898054) (lf 98965106835508) (lf 79174434898054) (lf 79174434898054)) (node (lf 64324987297813) (lf 1035927976699134006) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 7674701319752812838968) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797333) (lf 125351037140999) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 16912449620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 120958091378702) (lf 1892579) (lf 1892579)) (lf 3326231)) (node (node (lf 990895282853150860) (lf 918836589168787514) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1630279) (lf 1022435872199081998) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 999895884366594070) (lf 1859755) (lf 1859755)) (lf 3440973))) (node (node (node (lf 335897) (lf 98966650789940) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 14630469678) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 114361021259856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798647) (lf 891813893100847160) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 12214255621) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 112162668904506) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 6051198665889813790732) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953151) (lf 1153040264614051902) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1269787) (lf 1106032) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 139652607492186) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455)) (lf 3227943)) (node (node (lf 122608365592731) (lf 1294448) (lf 122608365592731) (lf 122608365592731)) (node (lf 5436416071) (lf 1022439171136667668) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 882802294323183642) (lf 15906676941) (lf 15906676941)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3539303) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 688172) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1022431474957811738) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171728) (lf 120958091526176) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1006739467) (lf 8926117932) (lf 1006739467) (lf 1006739467)) (node (lf 1351139264859242508) (lf 112162266251316) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14698569923) (lf 124807724630084) (lf 14698569923) (lf 14698569923)) (node (lf 16443580633) (lf 120959031181374) (lf 16443580633) (lf 16443580633))) (node (node (lf 46732801122323) (lf 112159112200268) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 119860458373196) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 999895883695505420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3383707)) (node (node (lf 120409073868947) (lf 1144052852743716988) (lf 120409073868947) (lf 120409073868947)) (node (lf 139650796044446) (lf 1022399588180606988) (lf 139650796044446) (lf 139650796044446)) (node (lf 128108608659625) (lf 120958091427860) (lf 128108608659625) (lf 128108608659625)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 819754091852234798) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531337228) (lf 140752723378208) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007251) (lf 936845490522816548) (lf 2007251) (lf 2007251))) (node (node (lf 9887652990688889487364) (lf 1089582) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282405043) (lf 9371981916323250487348) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1022439173955239998) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 999913478297469008) (lf 1007675) (lf 1007675))) (node (node (lf 118209782145171) (lf 638983) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 15435874382) (lf 12416639145) (lf 12416639145)) (node (lf 140202699612319) (lf 792721504877150222) (lf 140202699612319) (lf 140202699612319)) (lf 3293455)) (node (node (lf 12684894349) (lf 819754098831573044) (lf 12684894349) (lf 12684894349)) (node (lf 55531042021443) (lf 140752723214348) (lf 55531042021443) (lf 55531042021443)) (node (lf 811051) (lf 6789122477532624715798) (lf 811051) (lf 811051)) (lf 3195205))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 2751782949) (lf 1144016568389681198) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 1022425978204897318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 936845490657034278) (lf 7852433461) (lf 7852433461))) (node (node (lf 1140973581) (lf 981883683739484212) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 8486484158687564480566) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1022439175700070488) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104127525053) (lf 936853188714823742) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 5972959257) (lf 1026938371710943318) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 139646433362004) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 1153022669206519822) (lf 57731139018789) (lf 57731139018789)) (lf 3277083)) (node (node (lf 122606352326811) (lf 1026922980225876026) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217785703672605851654) (lf 140754333843470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 891816090379272214) (lf 1941613) (lf 1941613)) (lf 3408207))) (node (node (node (lf 1187975) (lf 10604306510) (lf 1187975) (lf 1187975)) (node (lf 8560118009301034123428) (lf 16912449582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434513) (lf 15235514544) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023639) (lf 999900284157935672) (lf 2023639) (lf 2023639))) (node (node (lf 7674638256168252850316) (lf 1035927978913873974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 12482887738) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 792716007184711692) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 8560226106682844512324) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1270064576834265106) (lf 16912539772) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228341807) (lf 15301738596) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563297027211302) (lf 792721505279803412) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391789)) (node (node (lf 122608365592719) (lf 125354929684580) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286981) (lf 1022408384944848918) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 120958091477018) (lf 7584211047) (lf 7584211047)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 14630469676) (lf 12013854883) (lf 12013854883)) (node (lf 6107521035) (lf 1022407286104293408) (lf 6107521035) (lf 6107521035)) (node (lf 958563) (lf 846777895753285664) (lf 958563) (lf 958563))) (node (node (lf 9597722763) (lf 1105964) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 1035926877187457076) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 124808529936464) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 891820490170613828) (lf 17248886969) (lf 17248886969))) (node (node (lf 12147925139) (lf 13691297868) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 138552156323916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 855787292689154060) (lf 14832853197) (lf 14832853197)) (lf 3260681)) (node (node (lf 10805797005) (lf 102265185058860) (lf 10805797005) (lf 10805797005)) (node (lf 21475344416) (lf 1022408384273760268) (lf 21475344416) (lf 21475344416)) (node (lf 15638241449) (lf 7969822183543728963604) (lf 15638241449) (lf 15638241449)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 1026919677798285358) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 103365099675684) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 990893084097576996) (lf 2023603) (lf 2023603))) (node (node (lf 13758505101) (lf 8926396462) (lf 13758505101) (lf 13758505101)) (node (lf 12550856883) (lf 102266795671606) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 1022431477910601798) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 1044953872617767000) (lf 2056379) (lf 2056379))) (node (node (lf 7896026202252887867526) (lf 9060614222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 833265998702641304) (lf 138546787516494) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1144036915530088606) (lf 1153011674090078222) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3227925)) (node (node (lf 14832279693) (lf 98966650617908) (lf 14832279693) (lf 14832279693)) (node (lf 97926681115941660810297348) (lf 1022407284896333838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 7305658333195195957270) (lf 1941731) (lf 1941731)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1144026463994478638) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139599) (lf 140752723427366) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980549861) (lf 140749300875302) (lf 16980549861) (lf 16980549861))) (node (node (lf 5435957261) (lf 1026919677798285319) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447589) (lf 12214730806) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 127558584336488) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9335178535360133824700) (lf 999907981544636486) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12416393367) (lf 117656804786262) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 14362214486) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132901) (lf 1153030365788028942) (lf 130307766132901) (lf 130307766132901)) (lf 3277089)) (node (node (lf 105014166282383) (lf 1294414) (lf 105014166282383) (lf 105014166282383)) (node (lf 127008023044291) (lf 124806382125076) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194605) (lf 7674701301061115166742) (lf 7584194605) (lf 7584194605)) (lf 3342673))) (node (node (node (lf 1187973) (lf 1294341) (lf 1187973) (lf 1187973)) (node (lf 3959791659) (lf 139646433361966) (lf 3959791659) (lf 3959791659)) (node (lf 114912656949392) (lf 17181311099) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114783927) (lf 107764757430340) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812127763) (lf 1144014369970962486) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 119859250413626) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 6789122472035066576908) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550660251) (lf 1035953267547095140) (lf 12550660251) (lf 12550660251)) (node (lf 8523341871) (lf 138553901154406) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 846766899831537684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359023)) (node (node (lf 8191210140627843104910) (lf 5234868268) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047159881) (lf 1022425977131155478) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 7231862355198526914592) (lf 8523735143) (lf 8523735143)) (lf 3244383)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 917548) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504387) (lf 103364831240224) (lf 14698504387) (lf 14698504387)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 139646903238700) (lf 10403045515) (lf 10403045515)) (node (lf 11879645328) (lf 117659824472116) (lf 11879645328) (lf 11879645328)) (node (lf 12544308436063486623812) (lf 15235514556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153056760913526968) (lf 1044942877501489220) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10256632912558071889926) (lf 1026932871938015239) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1515577) (lf 9371972922318135263308) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 140752253452300) (lf 1826911) (lf 1826911)) (lf 3195149)) (node (node (lf 12684845205) (lf 100066161770542) (lf 12684845205) (lf 12684845205)) (node (lf 13356277955) (lf 124807187365900) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 120958896734228) (lf 1007725) (lf 1007725)) (lf 3277119))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 88859811120685952419553286) (lf 918834384642424878) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301325) (lf 124809335046180) (lf 121510062301325) (lf 121510062301325)) (node (lf 1728691) (lf 990910676283883556) (lf 1728691) (lf 1728691))) (node (node (lf 9961448974183116652550) (lf 819754091852234757) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550824083) (lf 9298077847537477845046) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1044959921408114758) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915598884980) (lf 17181671600) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1677910037) (lf 688133) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 1135026961187029076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 843875) (lf 103365905334286) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 990879889287708812) (lf 1035927980457377846) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8412634141899923931268) (lf 103363623280654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958115) (lf 855780696290476054) (lf 1958115) (lf 1958115)) (lf 3260743))) (node (node (node (lf 204805) (lf 10603560965) (lf 204805) (lf 204805)) (node (lf 12416524455) (lf 7516831790) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 104465416609854) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523800679) (lf 8560289140584953397286) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 837769595174993974) (lf 11879456911) (lf 11879456911)) (node (lf 103915996881045) (lf 9371972910223507357750) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 140753059471464) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902398014) (lf 120960776110168) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877013) (lf 15301640199) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 125358956118106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 1153049057485979662) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173)) (node (node (lf 105014032031895) (lf 14631026778) (lf 105014032031895) (lf 105014032031895)) (node (lf 1035945575462789254) (lf 1022425976996937748) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389501005) (lf 990906277297782806) (lf 8389501005) (lf 8389501005)) (lf 3490133))) (node (node (node (lf 1253521) (lf 126454441484390) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 8043600170231632674868) (lf 12550758539) (lf 12550758539)) (node (lf 114912656949392) (lf 1022421581366280248) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001705) (lf 14765490352) (lf 17249001705) (lf 17249001705))) (node (node (lf 14161191059) (lf 102263507550266) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 12483166266) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350171) (lf 792724803277864972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162371) (lf 1153049061244076102) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 1144039658604183652) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 1153012774004375572) (lf 1908841) (lf 1908841)) (lf 3375413)) (node (node (lf 158331889188880) (lf 1144013269854748716) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638012103) (lf 1022439171270885398) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 8560036935707285307424) (lf 8523735087) (lf 8523735087)) (lf 3375461))))) (node (node (node (node (node (lf 90119) (lf 3539301) (lf 90119) (lf 90119)) (node (lf 2886000675) (lf 13690830892) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 124807187480602) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992464) (lf 891809493980594208) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1646761) (lf 98964972404780) (lf 1646761) (lf 1646761)) (node (lf 11068532857727317475340) (lf 837768491972378676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698602707) (lf 104466221916222) (lf 14698602707) (lf 14698602707)) (node (lf 17248985321) (lf 891817191635730494) (lf 17248985321) (lf 17248985321))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 13690896460) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 936845488912203788) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 1153049061915164752) (lf 3482023) (lf 3482023))) (node (node (lf 102815008776331) (lf 138547391594608) (lf 102815008776331) (lf 102815008776331)) (node (lf 140200551833759) (lf 16845865059) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129454227497) (lf 891809493175287828) (lf 62129454227497) (lf 62129454227497)) (lf 3359031))) (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 810740302977712260) (lf 1144040757645852716) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535388872717) (lf 1022435873407041568) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 103365905514532) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 8926117934) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1022431477373730878) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 1044943977013116998) (lf 1024123) (lf 1024123))) (node (node (lf 118209782161559) (lf 5637783559) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511025036863824265240) (lf 14630469710) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1576329145188270158) (lf 6124994650483552600078) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3211535)) (node (node (lf 10805747853) (lf 125354929586222) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 124809334849548) (lf 14161633475) (lf 14161633475)) (node (lf 909387) (lf 140752253517844) (lf 909387) (lf 909387)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 1035927981128999046) (lf 1144014369366392878) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8707854109071898132676) (lf 103365233893414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566517) (lf 855780697364217894) (lf 8389566517) (lf 8389566517))) (node (node (lf 86871083442310) (lf 98964972666932) (lf 86871083442310) (lf 86871083442310)) (node (lf 11363716797751741530148) (lf 117659958689846) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 135804653068487) (lf 1044959922079203408) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224653501) (lf 990896383974686776) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410069) (lf 8926396500) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 17046683732) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 999895883829723150) (lf 1859779) (lf 1859779)) (lf 3162395)) (node (node (lf 88521357615255) (lf 102265185271866) (lf 88521357615255) (lf 88521357615255)) (node (lf 47834058006599) (lf 124809334865934) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056395) (lf 140749300744214) (lf 2056395) (lf 2056395)) (lf 3457357))) (node (node (node (lf 598041) (lf 102265185673274) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 15301640238) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 124808529838160) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 936849889374634040) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 12214255623) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 9371864826031473524794) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 792714907673067532) (lf 14564384921) (lf 14564384921)) (node (lf 141304358887647) (lf 7674737355146901635140) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 50031738707979) (lf 16912449541) (lf 50031738707979) (lf 50031738707979)) (node (lf 138551150198964) (lf 9298185953719744233562) (lf 138551150198964) (lf 138551150198964)) (node (lf 65427989127207) (lf 1153003977911222292) (lf 65427989127207) (lf 65427989127207)) (lf 3309863)) (node (node (lf 105014031999119) (lf 16912728188) (lf 105014031999119) (lf 105014031999119)) (node (lf 5973286983) (lf 1044959918052671508) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 891809493577941018) (lf 16980484301) (lf 16980484301)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3178857) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 7516880940) (lf 11476967587) (lf 11476967587)) (node (lf 5302231115) (lf 1022435873004388378) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792662138960) (lf 999895885037682720) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812045835) (lf 5637505029) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 9371864822732938641460) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 108864268427334) (lf 14698569875) (lf 14698569875)) (node (lf 16443580601) (lf 999903582692819006) (lf 16443580601) (lf 16443580601))) (node (node (lf 10182836929063844724740) (lf 963882479369502796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 125358016593996) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1044931879969292300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178761)) (node (node (lf 120409073868939) (lf 10603577388) (lf 120409073868939) (lf 120409073868939)) (node (lf 139650796011678) (lf 1022401787203895308) (lf 139650796011678) (lf 139650796011678)) (node (lf 15638257865) (lf 999895884232376340) (lf 15638257865) (lf 15638257865)) (lf 3326265))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 1026919682362613892) (lf 98961281417262) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 121510062301387) (lf 1022408385884373028) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 120958091558948) (lf 2007219) (lf 2007219))) (node (node (lf 9887797105876965343236) (lf 1105966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 1144013269855240244) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 1044959920871243838) (lf 122610110882003) (lf 122610110882003)) (node (lf 2072827) (lf 1044949474571255888) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 1105998) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 917582) (lf 12416639129) (lf 12416639129)) (node (lf 140202699579551) (lf 6789122473134578204686) (lf 140202699579551) (lf 140202699579551)) (lf 3326223)) (node (node (lf 14832377997) (lf 963869286907691060) (lf 14832377997) (lf 14832377997)) (node (lf 55531042086981) (lf 1022398488803180558) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 7674566193072293806102) (lf 614443) (lf 614443)) (lf 3227973))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 3825541159) (lf 112155421147182) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1022431475763118118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2072821) (lf 972874287676063782) (lf 2072821) (lf 2072821))) (node (node (lf 2214731791) (lf 12080685108) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 9298140897932261146678) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 1044959922616074328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445872513900345131228) (lf 120959433932868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5973155865) (lf 1026938371845161046) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 119861129461846) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 936852086116188174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178785)) (node (node (lf 88521357582479) (lf 102265185501242) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217821732469624815622) (lf 1022401787740766228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 936852086653059094) (lf 7584194661) (lf 7584194661)) (lf 3457359))) (node (node (node (lf 1253511) (lf 10604290132) (lf 1253511) (lf 1253511)) (node (lf 1400875) (lf 17046683694) (lf 1400875) (lf 1400875)) (node (lf 62127843418129) (lf 127558583976040) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023607) (lf 1044936280431722552) (lf 2023607) (lf 2023607))) (node (node (lf 1204243) (lf 100064484524086) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 12482936890) (lf 34638441930775) (lf 34638441930775)) (node (lf 50033349713947) (lf 792718206208000012) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 8560262135479863541828) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1270064576834265098) (lf 17046741118) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8523341883) (lf 138553766936676) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863)) (lf 3440941)) (node (node (lf 7010483411371519295630) (lf 138549069316208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7047028805) (lf 124806382141462) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 140749300776986) (lf 8523751535) (lf 8523751535)) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 1135026961187029036) (lf 12013887651) (lf 12013887651)) (node (lf 13758980291) (lf 1022408385615937568) (lf 13758980291) (lf 13758980291)) (node (lf 958547) (lf 7969822190140798730272) (lf 958547) (lf 958547))) (node (node (lf 10403029131) (lf 125353251864620) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 12080283700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 118759873077336) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 936856486444400708) (lf 17248755897) (lf 17248755897))) (node (node (lf 12147957909) (lf 13690830855) (lf 12147957909) (lf 12147957909)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353243) (lf 936852085981970444) (lf 16980353243) (lf 16980353243)) (lf 3293449)) (node (node (lf 12684894363) (lf 1294380) (lf 12684894363) (lf 12684894363)) (node (lf 175926021652512) (lf 124806382059532) (lf 175926021652512) (lf 175926021652512)) (node (lf 1049465172316979368) (lf 1153022669609173012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473723))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 1135006070465789998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 124807187562532) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 882808892064038948) (lf 2056419) (lf 2056419))) (node (node (lf 918813498284261508) (lf 138547391594542) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388643) (lf 9371783759039157452854) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 1022435875957178438) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072701) (lf 140751985311832) (lf 2072701) (lf 2072701))) (node (node (lf 7896026205551489900678) (lf 138547525812302) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1531963) (lf 139646433361998) (lf 1531963) (lf 1531963)) (node (lf 139652943790238) (lf 846767998940528654) (lf 139652943790238) (lf 139652943790238)) (lf 3277077)) (node (node (lf 14832607381) (lf 837769596852715574) (lf 14832607381) (lf 14832607381)) (node (lf 125907840311491) (lf 1022408384407977998) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056429) (lf 7674593214670058078230) (lf 2056429) (lf 2056429)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 5637783598) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 124806919225400) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980549813) (lf 7674674288259443916838) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436088337) (lf 98964972896308) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 17181728988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 120960239239248) (lf 2089087) (lf 2089087))) (node (node (lf 14563877015) (lf 14630838362) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705812644005) (lf 1153035863346249742) (lf 134705812644005) (lf 134705812644005)) (lf 3326241)) (node (node (lf 122606352326799) (lf 1294420) (lf 122606352326799) (lf 122606352326799)) (node (lf 963880284776317062) (lf 103364025933844) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501029) (lf 990899680227917846) (lf 8389501029) (lf 8389501029)) (lf 3375445))) (node (node (node (lf 1253509) (lf 1294343) (lf 1253509) (lf 1253509)) (node (lf 3020251147) (lf 1144052852273938478) (lf 3020251147) (lf 3020251147)) (node (lf 114912656949392) (lf 17181925552) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781975) (lf 108864269058118) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 918836587491065914) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298140900131284402234) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 7674566187574735667212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9408965512754617893054) (lf 8560226107782356140102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698143899) (lf 1035953267681312868) (lf 14698143899) (lf 14698143899)) (node (lf 34638576148527) (lf 139653412798566) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394278) (lf 7231862348601457147924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408175)) (node (node (lf 8191210140627843072142) (lf 376876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13490512069) (lf 1022431474689376278) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 8560027928508030550048) (lf 7449927759) (lf 7449927759)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 16912449580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698504331) (lf 124807187529760) (lf 14698504331) (lf 14698504331)) (node (lf 974899) (lf 8560181050895361425440) (lf 974899) (lf 974899))) (node (node (lf 11476787339) (lf 98964972404782) (lf 11476787339) (lf 11476787339)) (node (lf 1450128) (lf 119858847760436) (lf 1450128) (lf 1450128)) (node (lf 12544308436063486623764) (lf 122058407960670) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153056760913395896) (lf 140750643134532) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10256777027746147745798) (lf 112159112429644) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655861) (lf 9371981929517390020684) (lf 3825655861) (lf 3825655861)) (node (lf 52232909938767) (lf 1153049057351761932) (lf 52232909938767) (lf 52232909938767)) (lf 3244301)) (node (node (lf 14832328853) (lf 102265185058862) (lf 14832328853) (lf 14832328853)) (node (lf 13624713411) (lf 1022421578413490188) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 990896381558767636) (lf 893003) (lf 893003)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952352403462) (lf 100060793061422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306960629957) (lf 1044959919126413348) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056518695862450) (lf 999920074561929252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593089371192508422) (lf 819754097153851444) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6863008549520194945170) (lf 12214452278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415255) (lf 1022435876628267088) (lf 135804250415255) (lf 135804250415255)) (node (lf 208915598884972) (lf 140752387965022) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2214797335) (lf 688135) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909018) (lf 15301640276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811075) (lf 882802293517877262) (lf 811075) (lf 811075)) (lf 3211543)) (node (node (lf 990895282853200020) (lf 100066162245686) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1026930679425286276) (lf 124807187382286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 882802294054748182) (lf 1958091) (lf 1958091)) (lf 3293511))) (node (node (node (lf 204817) (lf 10604290092) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 688174) (lf 15637749927) (lf 15637749927)) (node (lf 52232104534031) (lf 124807321878590) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523800663) (lf 103366442483768) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940559) (lf 918834388467810358) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 9371981917422762115126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691760790363645214744) (lf 792711609138135052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544365527102) (lf 999917877149286488) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416458905) (lf 15301927012) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 5903633724897170210836) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309861)) (node (node (lf 122606218076311) (lf 1144034162723766362) (lf 122606218076311) (lf 122606218076311)) (node (lf 1035945575395639430) (lf 1022431474555158548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 1044956069896192022) (lf 8389500973) (lf 8389500973)) (lf 3178841))) (node (node (node (lf 1384593) (lf 10604290160) (lf 1384593) (lf 1384593)) (node (lf 102266058326154) (lf 100067638165556) (lf 102266058326154) (lf 102266058326154)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 17249001689) (lf 122058408591454) (lf 17249001689) (lf 17249001689))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 138550948364346) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439179) (lf 828759097855115276) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 8560262142076933308496) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 126452763590758) (lf 14698111115) (lf 14698111115)) (node (lf 11732696719070832541742) (lf 9371981942711529554020) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 62129454243941) (lf 828759098391986196) (lf 62129454243941) (lf 62129454243941)) (lf 3391797)) (node (node (lf 10805829785) (lf 918834384642424876) (lf 10805829785) (lf 10805829785)) (node (lf 14027399365) (lf 1022405086678351898) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 828759099197292576) (lf 7449731119) (lf 7449731119)) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 639020) (lf 3422871587) (lf 3422871587)) (node (lf 15638143177) (lf 1022421579353014298) (lf 15638143177) (lf 15638143177)) (node (lf 1657386792662171752) (lf 936845490254381088) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7379454317793767374980) (lf 100064484048940) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1351139264859291660) (lf 102266661453876) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14430134467) (lf 124807321976894) (lf 14430134467) (lf 14430134467)) (node (lf 17248985305) (lf 936853187909517374) (lf 17248985305) (lf 17248985305))) (node (node (lf 7748434236364146507923) (lf 112155421147141) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1026932871938080844) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 972874285931233292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 1044957174105440350) (lf 3514795) (lf 3514795))) (node (node (lf 120407194820747) (lf 139646903238768) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015844192414) (lf 1022395190134030348) (lf 105015844192414) (lf 105015844192414)) (node (lf 13282128667113555558440) (lf 936845489449074708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473719))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 139646433361964) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12249124497688531386436) (lf 124809335013408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 855780697230000164) (lf 2056437) (lf 2056437))) (node (node (lf 42332338626571) (lf 9060335662) (lf 42332338626571) (lf 42332338626571)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254343) (lf 1022435875420307518) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040507) (lf 140750777352262) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 638981) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 1135026961187029070) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202699612375) (lf 7305586271203111387150) (lf 140202699612375) (lf 140202699612375)) (lf 3244303)) (node (node (lf 12684894357) (lf 10604118062) (lf 12684894357) (lf 12684894357)) (node (lf 8338874188302428700867) (lf 1022439170599796748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 792718206879088662) (lf 909355) (lf 909355)) (lf 3547567))) (node (node (node (lf 122887) (lf 3539325) (lf 122887) (lf 122887)) (node (lf 1035927981061849222) (lf 918836583665713198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 124807187578918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564565) (lf 882802295128490022) (lf 7852564565) (lf 7852564565))) (node (node (lf 86871016292486) (lf 98961684070407) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716796102272647188) (lf 8486466144289054965814) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122609976533143) (lf 140752723771472) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304224522429) (lf 1044956072177893432) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893717) (lf 981902375437156438) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559979) (lf 1144039658134208596) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859747) (lf 1044931880103510030) (lf 1859747) (lf 1859747)) (lf 3195163)) (node (node (lf 88521357615247) (lf 963872585442574394) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630687948871) (lf 1044959917650018318) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7674674279463350894614) (lf 1663147) (lf 1663147)) (lf 3490125))) (node (node (node (lf 598057) (lf 112160790323276) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 15435874350) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 114361021456464) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089207) (lf 972878686393663544) (lf 2089207) (lf 2089207))) (node (node (lf 14027071633) (lf 1026920779524898870) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 102260219166778) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 7231790286609372577804) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 8560181070686570725444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1270046982567772170) (lf 16912523388) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564735) (lf 1144034160576168026) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 792718206744870932) (lf 57731273252903) (lf 57731273252903)) (lf 3326247)) (node (node (lf 122606218043535) (lf 17046945918) (lf 122606218043535) (lf 122606218043535)) (node (lf 7047028807) (lf 140752723279892) (lf 7047028807) (lf 7047028807)) (node (lf 138554371768524) (lf 936845489851727898) (lf 138554371768524) (lf 138554371768524)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3211625) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 139646433132588) (lf 12013838499) (lf 12013838499)) (node (lf 6107537483) (lf 124809334964250) (lf 6107537483) (lf 6107537483)) (node (lf 1657386792527921232) (lf 1044931881311469600) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 5033271307) (lf 117656670355500) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 981883680853704756) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 124807858847814) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443449529) (lf 1044939578966605886) (lf 16443449529) (lf 16443449529))) (node (node (lf 10182981044251920580612) (lf 963882479503720524) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 126457528238156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 140749300662284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211529)) (node (node (lf 8043618172539877081226) (lf 98966650126380) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228325409) (lf 1022405085738827788) (lf 4228325409) (lf 4228325409)) (node (lf 15638257833) (lf 1044931880506163220) (lf 15638257833) (lf 15638257833)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 981883680853491758) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 124806382256164) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1044931881579905060) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270329483268) (lf 125353251864622) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12148170915) (lf 9372080995515052818484) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 124809335308356) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 140751448440912) (lf 2089211) (lf 2089211))) (node (node (lf 6715326495144419672198) (lf 126452897726542) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622761) (lf 16912449614) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 7010483402019495477262) (lf 139652943790294) (lf 139652943790294)) (lf 3178773)) (node (node (lf 14832607393) (lf 12080889908) (lf 14832607393) (lf 14832607393)) (node (lf 97926090784102505085681668) (lf 1022399588314824718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 7969714098252183502870) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260741))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 7046766631) (lf 13690830894) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898083468) (lf 1022439172344627238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007269) (lf 120958091575334) (lf 2007269) (lf 2007269))) (node (node (lf 5435957263) (lf 12080701492) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995733) (lf 125356540198966) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 140752723837016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345131196) (lf 936857586761334854) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893333) (lf 1035945570965700694) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 9298140915524447191126) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 140750105985038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211553)) (node (node (lf 105014166282391) (lf 13691502668) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821735768226848774) (lf 1022405086275698708) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389533805) (lf 972880883672088598) (lf 8389533805) (lf 8389533805)) (lf 3178833))) (node (node (node (lf 1384583) (lf 117658348462166) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 1035953265466703918) (lf 3154485291) (lf 3154485291)) (node (lf 12396576851988690042896) (lf 17181311075) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783975) (lf 140749837828152) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1135007170581987382) (lf 1543675923) (lf 1543675923)) (node (lf 65425170178103) (lf 1144016568389894202) (lf 65425170178103) (lf 65425170178103)) (node (lf 12765696389844703002698) (lf 6125039685380314759180) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099734106334) (lf 999920076709412932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579283) (lf 17046683655) (lf 10671579283) (lf 10671579283)) (node (lf 4228309039) (lf 139653278580836) (lf 4228309039) (lf 4228309039)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191)) (lf 3457325)) (node (node (lf 8191075032088930599054) (lf 139648580960368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973352521) (lf 103364160151574) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 6125057710773940551712) (lf 7584211023) (lf 7584211023)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 15301640236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698520779) (lf 124806382223392) (lf 14698520779) (lf 14698520779)) (node (lf 958515) (lf 936852087324147744) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 8926396460) (lf 11476770955) (lf 11476770955)) (node (lf 11879645328) (lf 1026919677798547508) (lf 11879645328) (lf 11879645328)) (node (lf 64327403610133) (lf 124809066807384) (lf 64327403610133) (lf 64327403610133)) (node (lf 15638143161) (lf 972885283463430212) (lf 15638143161) (lf 15638143161))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651826838) (lf 1026932872743518284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 140750105968652) (lf 16980353229) (lf 16980353229)) (lf 3326217)) (node (node (lf 14832378011) (lf 10604118060) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 1022418279878557708) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 936852086518841364) (lf 909421) (lf 909421)) (lf 3506491))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 1144013269854748718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1022425978070679588) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 140750106165284) (lf 1859795) (lf 1859795))) (node (node (lf 1171471) (lf 139646903238702) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 124809335324742) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 122060556075102) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7896026205551422750854) (lf 117656670355540) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576115739) (lf 14362001492) (lf 34638576115739) (lf 34638576115739)) (node (lf 139652943757470) (lf 7305658328797149446158) (lf 139652943757470) (lf 139652943757470)) (lf 3293461)) (node (node (lf 14832607373) (lf 12215107638) (lf 14832607373) (lf 14832607373)) (node (lf 125907840344261) (lf 124806382075918) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941707) (lf 828759098526203926) (lf 1941707) (lf 1941707)) (lf 3211591))) (node (node (node (lf 204807) (lf 8925855751) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 639022) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 12617908323) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443547829) (lf 1044938478783889446) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956877) (lf 1135006071070359604) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1044959923018727518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529118) (lf 999913479102775376) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780629) (lf 1026940570734198874) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 1153040261392826382) (lf 128108474179749) (lf 128108474179749)) (lf 3424547)) (node (node (lf 122608365609119) (lf 10604118100) (lf 122608365609119) (lf 122608365609119)) (node (lf 1035937878814244998) (lf 124807187431444) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 1153029266813255702) (lf 7315693645) (lf 7315693645)) (lf 3424597))) (node (node (node (lf 1384581) (lf 1294471) (lf 1384581) (lf 1384581)) (node (lf 3959808043) (lf 6863008549512073887796) (lf 3959808043) (lf 3959808043)) (node (lf 14027423888) (lf 103366441852984) (lf 14027423888) (lf 14027423888)) (node (lf 16577781943) (lf 114361827197008) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 102263507501114) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 125356808634426) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350227) (lf 792723703766220812) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249067261) (lf 1153035867104346182) (lf 17249067261) (lf 17249067261))) (node (node (lf 12550627475) (lf 125353251962980) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 16912449648) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 990882087907393556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457327)) (node (node (lf 8191210140077751713934) (lf 139646432821292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14027399367) (lf 1022435872735952918) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 792724804620042272) (lf 7449927727) (lf 7449927727)) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 17046683692) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 1022421579755667488) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 8560226086891635212320) (lf 811091) (lf 811091))) (node (node (lf 11476885643) (lf 100064484048942) (lf 11476885643) (lf 11476885643)) (node (lf 11879645328) (lf 125356405981236) (lf 11879645328) (lf 11879645328)) (node (lf 12544308434414017740820) (lf 127555966140515) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1108019664322756792) (lf 936857585956028486) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 84023517546404981246148614) (lf 1135019264605519877) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 1144026463994773580) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 792714907807285262) (lf 69825364451415) (lf 69825364451415)) (lf 3260685)) (node (node (lf 12684845197) (lf 112160789856302) (lf 12684845197) (lf 12684845197)) (node (lf 14161584323) (lf 1022425976460066828) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 990899680093700116) (lf 892971) (lf 892971)) (lf 3375425))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 819747502366670982) (lf 100061195714606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 121509793800333) (lf 140752723410980) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 1044956070835716132) (lf 2007157) (lf 2007157))) (node (node (lf 9961593105863934074886) (lf 837768495663366196) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1482805) (lf 1135007169977630774) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 120960238510160) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 140753059053672) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 1106004) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957843482) (lf 15435874388) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811043) (lf 891809492772634638) (lf 811043) (lf 811043)) (lf 3227927)) (node (node (lf 990895282853200012) (lf 1135007172259708982) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026932878448541828) (lf 1022425976594284558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 936845489583292438) (lf 1958059) (lf 1958059)) (lf 3342663))) (node (node (node (lf 335889) (lf 10603560967) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 139646433132590) (lf 11879653541) (lf 11879653541)) (node (lf 52232104501263) (lf 124807724531780) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800631) (lf 855785096081817656) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 100064484245558) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1144014369366868022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854838808) (lf 7969633027961332547596) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 115457101795695841518534718) (lf 140753059151976) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 14630649946) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003056068993060733092) (lf 6789077440436839301140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162407)) (node (node (lf 105014032031887) (lf 15302115428) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 1022435872601735188) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 792721505682456602) (lf 7315497005) (lf 7315497005)) (lf 3211609))) (node (node (node (lf 1646737) (lf 10604306544) (lf 1646737) (lf 1646737)) (node (lf 24741897609229) (lf 8486322028001467220020) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1022435875017654328) (lf 5839167571) (lf 5839167571)) (node (lf 17249001657) (lf 127555966730344) (lf 17249001657) (lf 17249001657))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 139650460008506) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733439131) (lf 103365905317900) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 999920077514719312) (lf 3195139) (lf 3195139))) (node (node (lf 14698373275) (lf 1135033558861054054) (lf 14698373275) (lf 14698373275)) (node (lf 105015911309471) (lf 1144039658134306916) (lf 105015911309471) (lf 105015911309471)) (node (lf 62129454243913) (lf 103365905383444) (lf 62129454243913) (lf 62129454243913)) (lf 3424565)) (node (node (lf 10805829777) (lf 12214255660) (lf 10805829777) (lf 10805829777)) (node (lf 14564270277) (lf 1022407285701640218) (lf 14564270277) (lf 14564270277)) (node (lf 17114718439) (lf 103365905481760) (lf 17114718439) (lf 17114718439)) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 117653516222508) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8560262142083443769540) (lf 1022425977399590938) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577312605488510992464) (lf 972874287273410592) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1138699) (lf 102263507337260) (lf 1138699) (lf 1138699)) (node (lf 11068532857727317475340) (lf 9371783757939645825076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 107764756799556) (lf 14430134419) (lf 14430134419)) (node (lf 17248985273) (lf 972881984928546878) (lf 17248985273) (lf 17248985273))) (node (node (lf 1220629) (lf 112155421147143) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 117661435084876) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 120958091362316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3547567)) (node (node (lf 120409073901723) (lf 139647037456496) (lf 120409073901723) (lf 120409073901723)) (node (lf 139650796044470) (lf 1022398488668962828) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257893) (lf 972874286468104212) (lf 15638257893) (lf 15638257893)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 1144052852273938476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 1044959918857977888) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 882802294994272292) (lf 2007267) (lf 2007267))) (node (node (lf 42334217707533) (lf 8926167086) (lf 42334217707533) (lf 42334217707533)) (node (lf 3959873587) (lf 9371972909123995729972) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 124809335259198) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 120960239140944) (lf 1007707) (lf 1007707))) (node (node (lf 118208171532435) (lf 1089614) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 15301640270) (lf 12416639157) (lf 12416639157)) (node (lf 122610245099679) (lf 1153003977508569102) (lf 122610245099679) (lf 122610245099679)) (lf 3260687)) (node (node (lf 14832378005) (lf 139648580960302) (lf 14832378005) (lf 14832378005)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 792721505414021142) (lf 811083) (lf 811083)) (lf 3178821))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 12482723886) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 1022421580158320678) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 891809494383247398) (lf 7852564533) (lf 7852564533))) (node (node (lf 1187857) (lf 963869285229969460) (lf 1187857) (lf 1187857)) (node (lf 103916265447603) (lf 119858981978166) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 124809335472216) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664395965) (lf 140752253812792) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3825475609) (lf 14362402902) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559963) (lf 1144040757645852756) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 140749300678670) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 105014166282395) (lf 12483543098) (lf 105014166282395) (lf 105014166282395)) (node (lf 98530627489893313900199942) (lf 140752723230734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 990893083158052886) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359055))) (node (node (node (lf 79791760605869320014184452) (lf 10604290126) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 917550) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434569) (lf 124809066709080) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023655) (lf 120958628528184) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 1035927978779656246) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 963872580610670650) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 5903633720499123699724) (lf 1794139) (lf 1794139)) (node (lf 141304358756543) (lf 7969930296323065118788) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1270064574753816586) (lf 16912449543) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228341815) (lf 126459138850916) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563847118798886) (lf 1153006176934510612) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405)) (node (node (lf 122608365592727) (lf 1035953269224816740) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416069) (lf 1022405086409916438) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 972874286870757402) (lf 1957999) (lf 1957999)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 14362001452) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 140752723329050) (lf 6107553867) (lf 6107553867)) (node (lf 974965) (lf 140749300826144) (lf 974965) (lf 974965))) (node (node (lf 1812062219) (lf 1089580) (lf 1812062219) (lf 1812062219)) (node (lf 11142328850567594852366) (lf 12080234548) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369429) (lf 114361826566224) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248887001) (lf 140750240481342) (lf 17248887001) (lf 17248887001))) (node (node (lf 83418980840614172431630340) (lf 981896874993221637) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 13691125836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766861) (lf 846777894411108364) (lf 139103053766861) (lf 139103053766861)) (lf 3227913)) (node (node (lf 10805797013) (lf 100066161770540) (lf 10805797013) (lf 10805797013)) (node (lf 21475344440) (lf 1022407284762116108) (lf 21475344440) (lf 21475344440)) (node (lf 15638241481) (lf 140749300727828) (lf 15638241481) (lf 15638241481)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 12080021550) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713566560397) (lf 1022418281489170468) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 140749300858916) (lf 2023635) (lf 2023635))) (node (node (lf 13758472331) (lf 126452763508782) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 140752723673156) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 120960776011864) (lf 2056411) (lf 2056411))) (node (node (lf 7895918115861830975622) (lf 8926396494) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 17046683726) (lf 12416622745) (lf 12416622745)) (node (lf 122610177982622) (lf 7305631307199385174030) (lf 122610177982622) (lf 122610177982622)) (lf 3195157)) (node (node (lf 12684796045) (lf 1026919681690992692) (lf 12684796045) (lf 12684796045)) (node (lf 97926681079912863791333380) (lf 1022405085873045518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 990882088041611286) (lf 1958125) (lf 1958125)) (lf 3293509))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 112157702848558) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784587) (lf 1044959919260631078) (lf 52232238784587) (lf 52232238784587)) (node (lf 2007221) (lf 1044931881714122790) (lf 2007221) (lf 2007221))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 99517816152213) (lf 126456051843126) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 124809469722718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345000124) (lf 972886383780364358) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805780631) (lf 117656670568534) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 1153029266276384782) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244321)) (node (node (lf 122606352326807) (lf 112160790151244) (lf 122606352326807) (lf 122606352326807)) (node (lf 98531217821735768159698950) (lf 1022407285298987028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584194637) (lf 999902481436360726) (lf 7584194637) (lf 7584194637)) (lf 3244369))) (node (node (node (lf 1646727) (lf 119857371717722) (lf 1646727) (lf 1646727)) (node (lf 3020251171) (lf 1144039658134208558) (lf 3020251171) (lf 3020251171)) (node (lf 14027423944) (lf 17181728944) (lf 14027423944) (lf 14027423944)) (node (lf 17114783959) (lf 104466222547006) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 1144014369836744758) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 117660227125306) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 792721504742932492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099734106302) (lf 140752253911108) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10671579275) (lf 17046757502) (lf 10671579275) (lf 10671579275)) (node (lf 8523341879) (lf 15435956326) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 792723704303091732) (lf 135805189808295) (lf 135805189808295)) (lf 3522861)) (node (node (lf 8191210140627843104918) (lf 98959536537644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047094345) (lf 124807187447830) (lf 7047094345) (lf 7047094345)) (node (lf 7584210991) (lf 792723705108398112) (lf 7584210991) (lf 7584210991)) (lf 3539291)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15435874348) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 1022418281220735008) (lf 13758980235) (lf 13758980235)) (node (lf 974947) (lf 7674728328156437577760) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 138547391594540) (lf 13624254603) (lf 13624254603)) (node (lf 1450152) (lf 1144013269855010868) (lf 1450152) (lf 1450152)) (node (lf 64327135043605) (lf 14765490275) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913527000) (lf 120959433834564) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1237015) (lf 1026932874152804428) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298185946023162839116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944780) (lf 990899679556829196) (lf 138553297944780) (lf 138553297944780)) (lf 3178765)) (node (node (lf 10403094669) (lf 98966650126382) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 103363489062924) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 972880883537870868) (lf 893027) (lf 893027)) (lf 3522875))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 88859811120682653817520134) (lf 837769590141796398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960662733) (lf 1022431475628900388) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859763) (lf 990896382632509476) (lf 1859763) (lf 1859763))) (node (node (lf 43433863553039) (lf 139647037456430) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824099) (lf 8486421108292781178934) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022439174492110918) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436586065756268) (lf 127558114213992) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 117656804573268) (lf 1253401) (lf 1253401)) (node (lf 34638576050203) (lf 14630469716) (lf 34638576050203) (lf 34638576050203)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (lf 3326229)) (node (node (lf 846764701211852940) (lf 1026920781202620470) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 918844288368394372) (lf 1022418280012775438) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 103365905399830) (lf 1941675) (lf 1941675)) (lf 3227975))) (node (node (node (lf 598023) (lf 9060335621) (lf 598023) (lf 598023)) (node (lf 11879653543) (lf 126450682937390) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 15235252400) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023543) (lf 7674701309857208188966) (lf 2023543) (lf 2023543))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 8486529194683838267446) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 140754334498910) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 1044949475376562256) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 15301910628) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 1135024762163953750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 1153043559927758862) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789)) (node (node (lf 87421577519247) (lf 14362591318) (lf 87421577519247) (lf 87421577519247)) (node (lf 8486466154191170060422) (lf 1022421578950361108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 990900779739562006) (lf 7315693613) (lf 7315693613)) (lf 3473749))) (node (node (node (lf 1646725) (lf 125354929856612) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 819754093865517108) (lf 12550758563) (lf 12550758563)) (node (lf 14027391120) (lf 124807187726392) (lf 14027391120) (lf 14027391120)) (node (lf 16577650871) (lf 118759873708120) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 102263641718842) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 126456320278586) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610379350219) (lf 846766899294666764) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249059068) (lf 1153043563685855302) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698111123) (lf 1135032459349426276) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 17046683760) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 792724803814735892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863)) (node (node (lf 1318945) (lf 12080021548) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 124809334931478) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 7305658338692754096160) (lf 8523735119) (lf 8523735119)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 125351842578476) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921869) (lf 1022425977802244128) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 792724804888477732) (lf 811059) (lf 811059))) (node (node (lf 13624369291) (lf 102263507337262) (lf 13624369291) (lf 13624369291)) (node (lf 11879645328) (lf 126455917625396) (lf 11879645328) (lf 11879645328)) (node (lf 1761367) (lf 127558584074344) (lf 1761367) (lf 1761367)) (node (lf 1153056760108089528) (lf 120959568052294) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10256777044238889312262) (lf 1135019265209892940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655849) (lf 688206) (lf 3825655849) (lf 3825655849)) (node (lf 69825364451407) (lf 1153002877996924942) (lf 69825364451407) (lf 69825364451407)) (lf 3326221)) (node (node (lf 14832328845) (lf 117658348077102) (lf 14832328845) (lf 14832328845)) (node (lf 13624729795) (lf 1022431474018287628) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 1153030366190682132) (lf 909411) (lf 909411)) (lf 3408193))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 12214255662) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 124806382272550) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566565) (lf 828759099599945766) (lf 8389566565) (lf 8389566565))) (node (node (lf 711647915559436422) (lf 918833288956182580) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 12214501430) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631447) (lf 124809335406672) (lf 122609976631447) (lf 122609976631447)) (node (lf 208915598835820) (lf 936852088934760504) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893719) (lf 125353251864660) (lf 5972893719) (lf 5972893719)) (node (lf 11585104749883086422042) (lf 917588) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876195) (lf 936845489046421518) (lf 1876195) (lf 1876195)) (lf 3277079)) (node (node (lf 990895282450497676) (lf 1144014371514466358) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1026932878649892996) (lf 1022431474152505358) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 120958091444246) (lf 1859787) (lf 1859787)) (lf 3375437))) (node (node (node (lf 598033) (lf 10604290094) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 14362001454) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 124807858749510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986798679) (lf 882806693846089784) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 100064484294710) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9372080996614564446262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549287205720621080) (lf 5903624713299868942348) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 141304358953183) (lf 990906279982137406) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14564139161) (lf 1089648) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 138553095848026) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 846759203250028564) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211559)) (node (node (lf 122606218076303) (lf 15436333158) (lf 122606218076303) (lf 122606218076303)) (node (lf 4899528773) (lf 124809334915092) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 103365905432602) (lf 16980484325) (lf 16980484325)) (lf 3227993))) (node (node (node (lf 1384601) (lf 138549069389948) (lf 1384601) (lf 1384601)) (node (lf 1351104630041640972) (lf 9297978767246163886132) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 1044959920468590648) (lf 6107603027) (lf 6107603027)) (node (lf 16577798361) (lf 17181409456) (lf 16577798361) (lf 16577798361))) (node (node (lf 14161207443) (lf 1035930177802911802) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1144016568390123578) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 882802293383659532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 140752254009424) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776339) (lf 1144040758115811430) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866551) (lf 9372081023002843512934) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243881) (lf 855780696156258324) (lf 62129454243881) (lf 62129454243881)) (lf 3473717)) (node (node (lf 88521290481808) (lf 1144014369366392876) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012101) (lf 124806382174234) (lf 15638012101) (lf 15638012101)) (node (lf 17047609574) (lf 855780696961564704) (lf 17047609574) (lf 17047609574)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p29601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a056c067205602b281dcf490f3940e6158830ea06f0dac7e55035904a1ffa37dc0450df51c3e418870f00cd1d4e3e881f90f361d4a819c63f0ba614dc17082170a9a1adc818c7fd106620fa817c151010940b625884b903e5407e80f84dca03b1f6c39cc8350e71404e0ad9012905320f441486208e231c4403347dd83f2407439e44df89be04343ee872f906e1cba26fc3e909bd40ae80c870ca05303b408d5027a04e2cbc28d8b54a04f147428f8b20a04b2c8c2908b4a9eef054c09647199eee1c62811c647105720cc41586208ef720f43bd47df90621f7a810c74b0e4320d4390501f8fbe4076418874ea037201c3c95019906e1c6280bc12b062540560ae901381c60212808c4010d2d403e0728084a01b057c34c500b8e3220dc39d47118e22043440d8732a013039c803c2630529401606d8084a0073c541c7500182be02127ffc27106791ad678d86410b361ad27fec48307420f4a7f7c6af0a12141c2dd8fee9ff70ae415b8fb69ff31ab433685fd0ddd3fde07181fe9fc73f8c37747c98bda11942d687c908bd3fd607380849fe71e943cb4807904a201a7cac5ad1f2a1e4a7c8c6a906ea3e42423c8470f1a1b5e35286d70c360ce27f8cf4910713fbe31786f29fdb16cc2d783831e113fae35483671f211f1e42487c69f3714e47cd4fe98b7e18d42854fe78af618127f2c3ff01093e0e358881506ae3c3c15b82b91f751d0e41a87429e1b3e0c03348158d62171413b82791e191f2640a883d0f911c2638487669fc718c41a84819903216b27f0c66f0dd93f7e351865b0db13ee63588639056e0ae47dc850c90771ac4283863906b11c06380883a9fbb11943044fdb856215a27eccfb70b8d3f5e0b88fce8fcb21243f24f478d62062c20d8f471fa91b6e35286da9fab1ac413c818b06ad3f4e2fb86da9e7f1ac479f4fd1907620f43cf413581f604d27c9c6b105623e4a7e7c6b105620df41a9429b8d620e043794297853601ec14b44d38cee04ac18b44cd89a618bc2664fcd8bf21a9432e83790dad3f2e35286b508b23f2635286590be21b5a7e3c5d90d7f190435f4fc584b609542ac48138e12204c2d64fc38b5a0a3440a883d0ee53f062d688391092204a3f6c5410a8a08fa382c7050fd93e7e3588f9e9f7f176430cc51f0d4a3ef435a88390e121f9442386189f7b147c20785f70d4a183c30986d508ea13b23f3c83d0fcd3eee20d8fb9883200ba7dbc417082600ba7dac6d508eb11d43f343a3813e0e8c081802e9f6717444238709103a18127d8c5430a8a00ba7d7c4830a4e14327d6c65b0a421b527d5c8410f8720943e14fa982fe060c0174fa78c0a3e9641d883d103d1bee37d872101753e8e789881c9f4317447ce86050ee2212440e4f9f86be1b423c7c5eb0eef1a9436b47038a7e19442ef85588ad319dc095831088b33e2c42342938a721e3c3c987010e061dcc4028819052615a422c85ac8e0f1c1c3bb47758d4a1dd27cec26d05193c7e78f85ac9f370f142b44f9988c618227cbc0df05391dd613683710ee93e5641288188eeb1b7442787030eea0a327c9c37d06a13e461538338868309d415383408dab1a9436a4f8f84ea0a327c6c7e51f17212441c4f89904a1dd27c3c775104a213a7c2c0f3022908f6028823c9f07206c3884f81856a18ec07f83109eff0e641ea4f7d807e0954104822685cb0bec19842db85b618ac1724f7b80a2095c11e4f798e5e3dde41b874c82d7120c283416982d600240b44f7581f203dc31d4f7385560d427b8c12d0cee04ba7b7c2a906213db63188639099512ce25584b30c753dae6fd82531c193da608184ff0919130e2b583f909853d9e10482250446195416f4e1d8412089270cc64f05bd385e70b8e1907ce387270bc3ef07d6385a6fcc3f307ea110a6f9c15f080a3d8a6f6cded1bf209246f94ded849a09446f644c380a2130a7b2c2511bdd3d8e02882590109130e120802d07ad12f626184bd0c753d861fa84769ebf014c1fc80849ebb1504356866d0c753d6e1988f598c9e0b8a7abc2d106611d6641b87589ea709547a94f5582b607fa7a9c05104120902000c00b0006000403383c70e161ece41a87b28d7b20e435e4f518d56177c32886cc9e9f100c04248279e9a1af441c87090f1a209c19c85a90c413d362cb859d0c420ce47a5c82b10661e420c2c07909c906060c08185005d3d26424878c88eb1c04425446f88de01f423a4f478c721432785cf0b0a193d1635283770bf209d436d8f3106793ca629b86470bae3ca27a1c2ab05c53d0629f85569e7f0d4c1aa862b0b6e1b4279ec73d10621c9279dc6770c75186635285f7081e1b5430c84ec8f471c1c3d14f3987fa1a5a79bc6bb0b3a0ce279ac3b3005d3cce32185db0d6d3cb63528f329e4f1a94796870910723c9c3c7870110963cce36c86db0c1e165435b4f27867618547934f3190963cbe41e878e9e5b1a943c688470676186c36c4f2b854a0ce2794c2190a9d3c9e19e859d0d6d3c9635287e50fce1c24380883910961ad42ca86d49e471c8441a87cc9e431a942fc826d0dae16b44258f1f907a205278ec2b1056e090278dc6a708fe13b278cc39907e619341dd4f178bf20dc41c786d71e2b1e74789c849108d3c462ed86ba9e1f142c31c83569e1b142c785c489091600ba784c6710de53c1e03c807f053d) (ReplayFast.packedGroup 6 0x193c19850b1875a1ec403350af8bbe194436545578b1e155a1dac5e1076a3d02849c5df21253c5e1d58f169e9b192c7a684050d353da63258f68a15b099c2c950ab86b60d5a854c5bd06a9429e1318330a14b093438750a38b261a5a850c2191079427e04c80c48a9717542a54f179e2e212284ec84b0fce212284dc5db0d6d1ad63f387010d69426637e8722a12f03b484ac11d0e721bfa849c6511e8142462f186caa0cf026405f50338cca1bb2814c4d70d3d404e2ec86b69fff178c28786ca9fc7036c0614f698bc614543654f67881a13b27abc25d04553d3632586989e6f09942c94f2b881e13b278bc4990faa1fa2788c0fb0259152e1d5854a9e1f09b43fe4f0b9e3e2012424c40d1e3520f63239066852717ec14940ad806602b241bc6a320651f2620587c8904f1a8c41348358d463cda35ac6a30d6920ce3578f0a906300fc7b345998b323d32417c6a51e2d155e29f8556905b1ab47f147758bf21dd2412c6b11e1d208e3548f2a9037011c814481984c6404a40bc6a91ffd20463518f1085cb0544172480f8bde3e721a0c37306811fee2558f688fef097c7ab433d8d520cf22a5c5370a95042e01a810a843b00dc10e421b806e086a1d7c039075d0eb601c83ac876300e41d840a9806602a2055c03301550476023811c8237011c08d411f808e047a08cc0470231043e01a810e8173011405c40bb808a02ea05ec045017908d60248234846f012411b4233809208ca11dc049047508e60248238821b00d408643c980960f221e5c04b07950f1e02583c6879f012c1e743cd80960f3236cc6a50db11da641e87688f7320f43fd478390921e0a3d6c81b0f591c7640d871c8e4f206c39347b790361ee23d5c8310f551d8641887608e7b20c439e473190621cc23d2c8310f6d1e063d287808edf1e943b747d98fee1f623e2c7f70f891ff641288188feb209441142079066081a3bec8330ef91f5641987d48fe720cc3fe479b8f361fd23d8c79b0f611f8e3cd88108fa31e6c3f147bd8f361f423d4c79b0f791d8e3f9880e8ebb1fcc3b1475b8fe61d6a37ec8370df91d5641b87a88e8b20dc3a246f9906a1be238ac8350eb9188641786208e2720b431045ad902e16b2103c755040d019e38a80668e1b1c4c033470b8e1a019a37fc70b00cd004637f80108dfb1bf4008508f90a61b727e9c6a51fa50ce6354833886771aa419d433f8d520cfa35dc6a30d751b7635286dc89e31a9c27844ed8d4e13b2277c6a709dd13ce35384f28a9b14dc2a6454f8a6e153a1cfc053073d3dde0278f769ffb014c7fe4fe18d5a3f827b8c04f1ee1423612a823c9f8b14fc7e24f85807a3e127bfc0531efd04d602781349f5b17dc7d64faf8d5e3eba0b5c6af02d53dce3588f729c3b095470e44c384b6130a11fc051047d09060288240848b014412243d780a60f5a1edc05307b50f5602983d487a7014c1e943d980a60f62378c6ad0de11bbe35686ee8ddb1ab437646f38d5a1bca784c6ad1e11090e0288242844b00fc1124f1d80a23c72284c6af0a11141e357850686b31ac41ac450d8d5e1432282c6af0a09142e357850a8d9f1aac36742158a8a08521d2c5430749030602680c0818b013406245778a8215da097c04f025d04c602781308267013c09940c3809a030a05fc04d017d02ce01d80b2822b00f408a412d809e04b22acc53f0ab1157629f855c8aeb15042ba45738a8215ca2b8c5410ae1088e01f8222845700fc1154227807e089a114c03f04510ee602083b8876f01041db43bd80820ef21ddc04107750efe02083be86a31ac41a843538d620d4a1aac6b106a90d5e35883569e671a8c799455b8a7e156a2afc53f0abd1b4635586d08d9b1aac36646cb8d561b2a83bc6a320ed3fa63578fe88fdb01443f64f1980823c6237cc6f90021422e033810b0e5e1c32844ce511cda0bbc6e1508787ae150c1d0863aa10b18ec082907ea107170413c82770c7642062428487005d41fe2e0907e89bf051401c84dea0ff16fc0508fb0a0fb0c3c0f38312a0f7390472d82ef1b6d0e7e1cf83d4a0f3189c3168696a0ef1a9c3548af2a0eb193429f85590d32097c837506d8bae086414044d385620df426946a18d423c1602984cc9ddb0cac8364e3b9e0a38ec2a48eec8aaf193479c85568d4319a426684cf07420f5234fc69f0c461a82839c15302a21a6a838c6310c5641be34b869902be0cc2836c329010941ae0278051062d4126335832b02420c423cbc7970f4a41222b3c5390bea19842b3506984ea211e1bb88468acf08c42b348478bf21e3635188468e131c243c650678a6e1fe43bc854d058615e418c86988d7b1a8c35e50658c7e174c35bc6a30d6d418e16182810eff1dfc3b6c8250ed941862078f1aa0bf2f5461982bf18ed41761e28cb6a0b70d6c82cc03d007e193c7a150558c7e415282bc663104d41562e98fca9f1709d47f546b98d461ae2795c2751e55211e35b8f8b108d1f2e41287caa0a70dc41b5889ea0a3147436a504f908a1e8c1c744df8926137a826c4ad0c75411610c9044a0970aec31d503d8c9e40f2824c8531f911ffe3ff88250efd411e1388feaa08b191c29b85d704da153414090438ffa20cc3b5504185460c6c179503f9f121e4a7a5cf4b0c4140f601e803f055240f23b8c8490ee140f619382e0989f0924627502ba056)) (q (ReplayFast.packedGroup 6 0x15ac2b78696a33f3dc48cf812c9f0b05347c252698412088a720c28b1c81499e1138f7d04c215ca932c2b704ee0d4285cc577217215c287bc55f04c23d020c5c18b21ed498e33e86870c753e0e0be85111f05498606b9066a4bf013c02681f4a4bb061c7dc9258a4b7495c1ab5259830e495c1ac4fb98c723ee292bc5c504ee09e4419525586fe3c22929c65d0eed494620a8504a49f097c115524d8902491a925c14f025d492631c84f509fe20541ac52478d6e49167c68f2aa487426c7d29230a48314943794fff8c961bd47ff4fb98a1a106c7dc44cb8906132a828c65b20a148fe27f8f82a47b19ac896c6b1225948ee7f988530eed48e61b78776a46f15ec2f49230852b097414a52358eee169419c523385620d42918c5d10c0948be3fe8712a1d345d415190e8a19f19a434b85870b1e1a6c133853f0de21a8483982fb05ca1fdc16390cf0abd48b681a87eaa4571f144004f39877e0ffc79c522984c208aa913c3ff077d48962f5836b22fd488e1e28fad0a42213c3e5845ea44340ec1c7521f8d5a19c490ec2a90c75486e1388338a43319d431d5217841208f23dcc7b9103d485607281fea4270abc08882dea4231784221844b1e8203842c8858f0109483e317869ca41b19ac1938f6ea4173e8c36a520982b21392889c17d21ab120c86a50b78d62444a2c6c58d216e15da903d20302a604bc7bb84af060a19fa902c12f070604c2901c0fd01fe19fe344867f0c754806145823284370afc10d51ff826247f607f80fd0c7547ee1e3872b8f521caa8fcc02523ef035c8fac1cb017d478e8f186fea3e7054c25c812ea3e3124c076810ea3df16bc2dd8446a207440c2c9444d889a16d422251ed888210c42e3475381a61d4c23651eb855a0acc19851e9856e09dc1ab51e787be0e5c08691c3075947963a781f8a3c71ce408c51e18066034437f51df85aa04526e0c49f094e04c46e051dd8caa157a8edc7a90e8147662fe86f295670dc41b4836d1565475e0419150a35b46b43ab471f875a1ec438f51d59d4a11746a351d39e0e13928e8c0e708f1473e21c8478a39b038423b51cb810601fc27251c9a38604328e3c2971d7147162d785bb0891470e3d88736a383020c8dfc07b08ed1bee04786faa37b383c8ddceb9237306b473f4fa78b9a3e9a8dbc3e50e1d46d62e691b38c861ada8b9c2a922e546c632986d0862b093c01b8047027a3c32186c3150c620c3208ec14501da129c08e51af84ca0a628d6c715046945c606a91708203040431d51ab81da04328d4c20d044d469e0858009015146962f091a38c9a15628d0c30105ee18ea8cfc3070c7546762aa83baa33710cc1db519981de04328cbc73b0e5e04328cac0090155464e10e9191846e1c543ab47358eb61cd28c7c2ef040208da8c5c0892315463680c8722a293042c8a4811aa31702ec8c587228e8f03c40b3811b0e7a1d1a8c5d0190155462604580a902ce461e3a18716a30b024406a80be8daf3c4c7a486d6a3071e7c3ce8f2f1e261b5a8c0c6370c5a0c4a8bfc6a922fa1ff43c9884f0dad45f630b861f22f71ddc8bccf3106713e9e7d386b6a2ef097c112517585460c6c16151738cd60c3a7f2c0411fc945c604880b2a2df123431d4b39890211f459c516d8b2a1dda8b5cf4b104545a630d8338a2cf03c408c5165819638128b1c08f0175458606980cd1a513a561f683e71d29457e01a8039006e35ca8aec3ed1985456e1319152a2b3037c80351578eb61c328aac275051d454e06c8294a2a301f414a514f8d620ac479d514d829e04ca8a5c10b22931cbc39d51478ca60d7415586cd0b6e0d5a8a2c2a321f5450e1588310a2830944786513f8c82426a898c2b106fe44bc898513d86a60d5431885bd0ddd44ee158837f06a5445e2ea9116a2730e842465137881a109a89ad08306a14476335911ca26703ec0974f2d864e4492421c85110863cb2898c67106fe1bba897c5bd06b144b6158863aa18f135c863511d8c9e4472895c3a70abd44a610c86470a99449e30d86dca24b0aa470c51238e0a210c871c6410d7120b6871882d0d994486325869aa23f0acc11f511d864e1a6a88dc2a9064e0b7250fc5d30bb6287a88cc47f09dd445e1d5854ea22b0d6c87c51138556420c7b95111869218ea887d08306ad4436339863aa2171784884c6551e8142fe32690bea20f0d640d08350a20b199437851038cce15da880c2a30c8643ea87fc14d025943f6118828c9417176c50550fb8a72198441550f985560d4a787c5fb1e1d43de13c8354a1eb15e42b950f38876171a878c6430d7143be3878724a1db0a9c19d50eb82a604ca874c7810c41439e12c8242a1cb15e42ac482d8b5e16dc41650e38c4618ac37785bd06a1438603c8478a1bf0aac16f50dd829e04b286dc5e10775436632090131f1a212286bc17d1f05435620a85110a15434e155863aa1a3145436840c581360312864c47f219142fe33390bea19f18ec866c39d076d3c9633685fd0dd9116679284ed0b36168c35b84590da9432e324882aa193190435a8f2509da212c2d186d4a18f15e434b50c58af20f042b850bf8b0e15c42ba85af1f8a42fc11e50c388b21ada860c20d04451f663ec8842a17f08242ac50bd87320f4a3ebc7c30fad42ee2fe866d07ee10142b850b984b608f285bc211047942d63f384eca167) (ReplayFast.packedGroup 6 0x4d5e129814b0e1d4d5670e92c10caa0ed29a9c0390f561c3c00383ac9e4703240448457258a3c8c23653518cd21352937c0e124dd3d3e1328f4ea69f107497a4fc59f8a08fa9a6c2ad005d4d2e0168224a6930e648cd534781b611c2807c14f201d434e35890d2a68b14548d8417582f205d47d85343881610929a0d09b1f4b3e94304533f87ea0f5205ec0cb0e4a0dc405e52fda2c603c497e533d8bde0a3a99dc37d22294ce629c85e910251a7e2ef869ea66f214c36d45358a12142c2418534a1b7436c2244445888a11242f089409e333ec478c83990c760adc01753358906149428252598c72492492c53338432388a998c5290de1313e0768c4ea65f0f9c1cb845325b146ae09c91aaa65b054417d812ca6574064977526f886a02ca081d26f0b0904060818100a64f02249935329819233f2993c0c901554c962f08558a5db114c976532387de422a990c20104654c7e01c83e71e194c761fb8084a637023c95f530d806604ec98653198d021a347ba47198e3202aa98bcf0d0fc2137298ac7a900cd4c4e1fd8435076d0f363d983cca62339bc1758e5aa61f1074055530d81a6011c985cf0d0ea207e2984c41d08dd4c060159300a60f036c05f53058d0a19ec8fe53038116034481592f0a60312e41e952ffa3b60f2a97ecf3d02314866014823d047e0ad490c5271a4e207e297dc3f507a54be61ff83baa5ef0fe41eb52f587320fcc1db52f387fa1392978c0d1084602aa977c08b01554bb61f083c6a5d704ec3ee811aa5d3099c042519782ba035c0ff4c4f8272465c62752e785fe4b9612c8330a5c703242118457231544ce0e19132a5c307240ff52df8112032405d52dda3fa04ba96dc3f707a54b6625483c685fb0bf417a863aa5af09847af52d58ce21bc28dbc04b236d4b4e10682baa593076c96452d180f201ec17a82c706612f262008bc8a59f10f41db52cd80960e5c85842d7822a0b2416b863aa59705048cc4097812a025c2e352c9896a4ada963c40102a612d427252c588ae02ea8cec3ff23394b0e14580b8a583095493452bf88aa02ea95ec07b010602cc01383b68e2300d438852bb872e15941e452b983ba419a95bc15322654ad61b48822a5670e0c11e52b186d609c436b52af8cba0dbc18d90030eed4ab61ce83bca557129c08d428981de0afc085427f84fe167414445538aa63df2954c153096a04ba953c04907ca1594386875d046d4a9601b813f008e0fc48a052a3827603c43ee811889b3136408644bf897e03fc09752a187b20f6c03e929f804e03020c2c07d03093de60fc8f79021942f61f990bc9e9f039c7a7529d80720fa4786519b87f6466a688c08f0171343e687838d1a214a6e04c8fb091a3013c316863500a6134429688d0a533013c07d8fb102de04b294bc0cb177d4a565e6814518454a4e3d983c8a52304e4627c0ed023130ae6158c4f18752f760a4814117b92346468896e8153033c04580a8a51f0eac6444c2b84a20934615528d819e034c5cf51a78e1e1c2c38d872f234d4a2e21e83bca5130b546a7528781220302942c73f02354a0e07784dea503033c04580a90e331c640fc4d4f8a7e15146a7527f9e921de293ec13b023549ee025804717e149e631686350a82150c1ea84d0844f14fc2a28261044d49de29f8543077549ce29f85411e6e31ba937c7630e1949ae18c838ea4cf10cc1fd83b897c730ec5f182bf18fd473e1fd80e1086a11e282ec53f0a822d145a4857b168d409607091cea02308fc1894d598c5a189c20190109aab14844e848d18c5a18d42a0804f00a6257426a894711a224aa6a7c25f044d35263699027204934de65b8cc9094e2fe2698c257047d349e1338330978f14fc2a0808100fe164a468c52120b9231620180e708ed1a7e32886d08d1705ec0bb802e8adf0d9c823856da0760e4202bc04700ae349a26dc3e3072e124c1e584db0f6e1f82087c153097204c202bc56f0c9e012469b805705fe35242b7804b1aa23e1468f810f1aaa3c6432686891a9e3df44688d58821f3e1468f80491a6e015c17f8d490ade15b4249810f1a9d15b60248d37118a0afc698864d1ef9043e2b7804b1e32354202bc56f0096354402b8f191a9d015e5e38d1f009635442b684b91aaa127c2b780491a6e124c02b88c50d3e151c7be8d310a920afc6ac868b1a91015e249849f000a015402b82bd021e136639b87d109b12f260728470978f15bc3278f8492830e641dd469f800e015402b84d907621eb43f0456d8ade012469b804b1aa2130c6ac8bc71aaa1a7c0408083026200a4079856d04811a7e5e38d55009635440248d37098635644a0869f026125062b7804b1aa200ac01480f307ae15b668f804b1aa2012469b856d0c46193c78c864d24ce353c69884930a9225025e3c04b1aa2012469b84c31ab215bc0a9813101e6193c78c868d0c9a347c6a78d491efa234669882bf0a9223422b7c0491a6e012c6a88bc9178e49ac0a984b907ee49bc098802b23fa15bc1eb526f809e0c2c18382ff0d3215ac843526b809635445e48bc724e649d4937804b1aa201249358d36a4eb1304264863aa4e7012469b927300963544183821124d60902939c2571a8d49c63a6872f021549be0248d370096354493884c324de1a7e0a8869ea4e30c2c17f869aa4df04c426180290d3e49b612c8240a4d7))) (q (q (ReplayFast.packedGroup 6 0x1e72a38c3830ad151be0ae81fe864b0aa4089832505bd51b62fe8570a8d70ff41df54698ca2177c2af54678a561bcaa32c5ef0c114f0e020803f0abd05e629f8178a3bb4f0c8ee5463870251420bcd0d30556121488791dd02f208848404f1788fe3c5aa30c383025614ac0f9545f80d200baa2ec4150891516e0ab8114825304a42438104a02f19dc80b545986da0e3aa2bc62d05620df49d4818320d605fc7d854558cee420aa29c171071551460b89114a0af1a8c1b382a720ad513e7a49440a89b3eeca25c5bf0c7550a615386412851512695a8a70a88f19a432782ab210642aa7ddc2ad1f75511614b9404a8874d3431d53f58c821a8c23e93f4a88316a430f8338a87f15e4a1d542988fa50a2a1ec6f90e2d50ee335864f064e1a72a02d4051ccd50e62a483aea86f193487b520f8c52483a855c2ab215550d61f7870ea25b062427f8fb122594d0e1d59342a86709b41405317830e4ea2510c3e9262d1f36510857b14451bee066846d0df61f32148c049008a0a4289bc3ab226d50c61c7839107de094c0698147261550be7f8909aa85b17ec3fe542b82e63fba99cc7e50b9a1a8c9f4840f066e4ce2877d163028e43baa14c663104d509e02880530aed4fa623f93e8a84b19548695405a80a3a22a11c231101d5086104823e899719bc265541fa09e426a214c039006610a2a0ec0bb204340840fc541b8e9607e238cc08b019e1c62a0cc5e11e81452e8a58118a82f03bc085527181de0504938449d806a00e424e47cf8f9e1eac1d754158bc2156aa09c2971cf144be158837f225e4952a08c655221d503e1bf9232a81b15e434e50ef87de43baa05c5ed0c094fd629c93f4a09700ac016904aa81311949a15137893a44dc08380a3036d3d2e35482a7208e198c7a546018756191429b840d0b9e40d43e187fd0a961804212511b8c9e446aa03c67d05ad50161c68e08867b0da413a833ca807462c142522ba45644daa00c5390be61ff29ffc4830c754ff62f98812a7f700b41d990f6a7f30ad401753458bc64d12910d22124353e667cc8448a7ef17bc7c487f5101e43d491853f58cbe20aa9f9c79327e33e243fa828d0c0a43d611690f4a7df09d49108338a7db17f43368572a7d70ff41db53e9881e13ca9f3c79f071d4f8e20f8608a3bb47749f18558a7cb0e749f1c3ff076d2c5e2e785cb162d4f86015818ca7bf037c05953dd8bba1ff2996c0fb26594f6e2498e009fbb17b47ee53d9a4ae3ee41ab53d78a0e142431c85c506ad3cd632a8f34887f0d642de85c50de618bc286442f885e10fc2e353d38c8a0eac9e993d588fe103427953d3a45a153a9e8c3a107a54f3e2d785bb08854f361cd83bca7970ff41dd53c98bde18129e3c587278b199c2b94f358bc23d0479a8558a787088401753b7a1ee4edc1db53c180ce1ef423650bf8c9a161c85f93bf8ab215741f983990bc20eda3bdc77b0f3d040e1f78102a77b056408a53bb80a60f4401753b984b208fa732c5bb0a191ee62e5857b246e1ee48944e079cca0e34703483b9076171428453b7a1ee020c1ff82230ab148ce91985bd1e114ed62e88284a7670e346b453b1a4aa16f49d7c17127514eb692b8fb906b13cd61108f34a1ef157c87b8222a7573abc6c484931d2d4ea6158837d06b14e9e1b79252a16b4144240851d216a212a9d2d2310f0b204c40e42f385e60a347c48784a74715e4302525b830e496a9d0c0f3025d15362e9863f0a994e7e20a85089f7718e41578fbb0a194e0e2f79382a73b4e64345939b8a0e1424245841b005d4e6624484190a094e5e01683a126f94e562e5938d0e12486a9c9c5eb255d4e46136906ca71f09d48328ff11fd54e3610c827105014e2e0b9850ca71309b4799906d270f1dbc42250c3a1861dda9c2d1b31fe2208a90dc2a5243537062508dc0a4231934908510f8d62443a89ac6b12269027e2e1809ea6f317349bc52cd87be4b32953c24d254d0b5e0ab82d69ef305047bc458d8c621632841c6b12105421e02990868f93173c3e44f918cba3e429abc3f126ad4d062e69340a707173430252eb81e24baa90cc7ed24314e0609d81f889b7051426d52238bee488a91fc4f5247d45f62cf917c9e2f191478b4fa18bde3e82418c25510614df62fe937ca4a717ac929536387c64d8a9aac03f26a9403e027900e8513050c144531b819a4c6a95fc0cd257d4b1606692c4a5770fac95d52ab827e4aaa086c1410219462e064918aa3e304fc8f8421b849e086a103c53d040d4db6336936c852b037c14a536782a64d9a9a2c36126894b3e1fe92cea3bf055c8ef5173864e45ca9bfc25d044945960669164943f173450f481b8272206a1a0c6a906811fee1ce87fa80af011402b494187e62502943c0d5250d48ee1fe9276a3b319b48ec508d841242327bfc3f31efd387601f8e1c9f230dd491d8f90a6fb19b485c409f8202027c0c6537ba09e46d29a6c2af26994de68619252a6ef2cfc2e88a0889b3051426c537586d2488495a53739fe6211435c537183fa07ec042536f882a144428444f18a3e13c233ac6750aed4db629591d8a003098c800536b8772009c059536984ba088a9b3c4bb02614c961db932507754d960eb9066a6c7128422983c6a6c319cc2ba535f8106020411e802902614426111910904494d763338570a6b7036c9acc1df20cd) (ReplayFast.packedGroup 6 0x557c30a9178aabf1ddc307878ca4a70dd492945a58e0a21443f78ff30b4955761b98f8b046240fc146555b8c9e423411e825905b955661308224aaaf47a41a983550c5618c415c85b70b7a09e487b90b9073200ba15bc2b704ee0d627e1c31b1fa13e6e1368fc28be717cc7cd50e58d86439430244f1881e13c2aaac25b06194dee1b6937aaaa7024c01753ff8d5e4ffaaa8c64f007e00f4170554f82e242aaaa6c64f242604448bb8f42aa97495c85555498836105432a45738cda17f42b9946caa1b17741404573aa1a15ca87ac5ef0b9a1adc4208f89101e43d47d355479cca1bca1a7c34f24ad3c3e29b8f0ea9bb1aa4a6e5545888606d422355438b8a110a9d4c26b2751498674d85491c5d45a60e292609e370de4a764f0f8bae3c3a2d2c36b0b49210e2fc83710db509f62d5827c8db33c6c38288428b4b1b6c36c85a522d1550613a942caa7f3fcc4298fd2a24f1a942fb840b0ffa1e4c4279127067148ae1d5922b222d3eae2e583ab1f563f1a864c65b219154f62f586daaa7711fc9234fab9f565022a9cc2971cfd44de23f91369fa33f4484d55378b9a1afa7c6d3d51f1a3f1aa97c40f2a5d109e42087f5270509f613e8426aa6b0fdc1eb55338cd21a72a98c0e3053d4ba620192e8aa5f17dc85a552d87064b52a6cc4830a4e5362414c2a30c9220a284ed09d0db51ad636d86b51095083e1078312aa57085c38152398cba48e2a94c7010d75549e18d937aaa4b083c11e55238cca1bca05cc08901715486099812d0cd247f2a8fc64b0d9554761fe8041009a036480052a784024a9aa8dceb31b1e124c74d4f0b9e16159aa41c8250a26520aa79cf33043253cc41f55198902146c79555178fea1e4aa8ac0ed0e2150bea179046aa1710343fe54f98e064b042b951ad849246b2a57c6ab295d50e61f59438a7f717849fd54898cb653e2a12c53f2849445e3229116a8af19bca4451e38b82515a2a5c6450a952c5e2e68b16a253175c89448258a260d7c0be83570c56542c41250fb8092478a867c64d219d3c660298f1883e7527406c81f28b5b43ec2d65513818207c2a88c5af0d9951b6336946caa1f118c224550da11a4efa3ebc7d7084d52062ef93c2a66b52042dd85132669542e2da86d09fe33fc47c55509874e15e48495149827203b48a455079e5e541613a83389fbb173c7ee54c18a2653021dcc3990771540e2dd844a8ca7194c36744eb8c3a13aca80c6a904e217443fe54fba13a1b72310d4fb0a3e1882a7fc3f10e1d46b610091ad043953f62118718a9f717dc28f86dca9f317dc29086dca9ef16d428454f5815e105c22451dd829a04c232ac65523b9504623f8596850709b414150c58a8243128b6c2ab2821165e8b685970b3e430aa79c77d058553c61aa85bd28f553be2e686b6a1a3178c868510d8b9e4f8c1414189857206241a950c5890644327c8c2711f21406e23f847d1695117e2058603218a117a1a0c3412036159aa76c5eb26f1537613a94dc899714942654f3f86be3cfa416c35f105953ae354827127bb102c9ee516d8d4620a4415884b107e45b2a74c65306ba42da828c5eb20a1539e70e8312a9cb410c83647ff843244a43ff82c4a4ff0a941388219067e49fc16254e3805600a49db517b86ee17e413a917aa29f120c8a751b186c246c2a70c5d10b9e280a3f4c82b0fd213b2a15c5292855537e32983610d9953762fd840b102550b6207942ca9b714bc37854d98a224942a6bc63927f21064286449b907e1f5424d516da2da1adaa6ad28703e1534e1d983a4a9a305ec20d850ca7fb14e49fe484784e2176c42354cf8a3a275aa66d265047d532e2248b00a993105499a54c78b961ff2203c3bd080d53165888b2d08ca2dd2a5fd4bf15114fe615993f8a98305cc0b553cda79a4ab4286548ba91652040b994c0a987032c0fc4f2786d63c9aa60c5bb246552fe5508465151d52f60c3816aa97719bc31d548b870a522aa5cd2b10ecd05ae293816aa9631774a5851dda7864772a5bc2cb0c7552d61c1942aa7af3cbca208f1e8a0b14140d0850ca1fb09b487e4f3f82fa144c79f93d70dce1b3c314862b296948ce24185250a1944b61588fd522760dfc338912d246552d60be851306ae171428554b38e364bc2171c03f007a0b8aa58c5f7081645faa57c653243952b6558836d148d3f467e89458a48319bc92053a1829a4e82a55c371293552a684e86d8a94f52844e646738ce6443a7e1c5390bea08c47e14fb59f6a2122a51c7950e0a212223ac475294552961b78371147d528e28f90608b531a942d454a186be3f5aa4fc5d10c1151f63548f2f28f9432628e90c8a93717e43bb523582fa4dba6aacd5513ad45f62fc949a8c4311d479545a98b5218844158ff3109a48d22d4c5a922f9523ea478afd06e2291aa4ec1f303de0264060549b8bee29529b9d373104552664f289d90a3e2742a4bc5db21854cee0b8933aa92b0ffc93b54938886067c2235491a50e07b2a47c36b06d229aaa46c5291e11522e33785250de14cc633883832661522629586f0a90f05c4297548586b63e0aa41c17d102952062928fe0a8ff0e0c33886ee887f14a41c08187087d51f6a208828a8f719bc295829aa8f30da44d054778a5251d60b9936e9e130e0c7845473870614ac784514b83d61b9c0f6479d81da04e48a547838f06)) (q (ReplayFast.packedGroup 6 0xcc20c1d07903061ffc8ac808101060cc429f8543268a0ef28aeccd91961456693b8182a0f3060c91d95790dee41e282ed05d07e20fbc65d505da2ba332a6a7c53f0a86499a66cccc30aca312a657c53f0a8614441de4cad883a0ef2644c5450a7e08925a3c2d11a9d2c762a0854524d9260629f854522ed22de0d98cd08f7323c44c08231116d060e2a2853f22ee060c3dc8c890a7e30cc2a48b6c8f73060cabc8c9e8307060c3dc87cd8d8a1bda3dcc1830dee55e4668818306c21a4c29f8541168e2c742df85b10f9a32bc22587b9195a40246344cafa2b206bc5a44b1d830655e429f86f7163a30ecab99546963b14fc5be93bb03061bdc82e853f16fa189c36290d11639060e63785410ffe151413182412af214fc66c8caf187a31442a48b7b15b208c4537417f82fe060c7d8557984ce1a44a66829f18dd2d265a48c66aaef4a0c5ff554796fa551c55554278b8218dca13557583a23d527d4c7ff0b8218dc2a28543116a290c45b836714923ea41ac557386c2327a656cba3197e108c65655718a2a112aab7cb991912108c648545f8a8a150c038945eaadb30b42a48c5caad715042a28d30aa9705d41ac551787f649da827d04f20c9509e0ba8356a6a306cc63451818a8215146989180a51f16fc2d89516963710148814a8b8a8a150c9a847b98a7e150458d8b190f722a2a5a4cbd1092631723ffcb490a8214fc19387ff16da2dcc55287b914392d263168627251e2d2437b954b0d8a509aab4c62d0c6a18dc3198627039a071c8425427a84e315aaa5d42718d1533629f854100fa01ec2c954278a8214fc947826522a23cda947c62d0c4e1a64947829718ae1b1463453518d163fa23e6c53f0a821f32947c62d0c4e1bdc34c52738a7e15149bf47ff8ffe2bfc9398aab26a2509c94785c10c6e16c431386f706ba0d5c86f819b0da14a3e316853f0a82189c94782612639509e9a8927315561ffc57f86370c4e0d6c16e5351a84e49ce15e92731a9e4d44a66554784322892a66c53f16fa289410c8c3ca6a30af49398d4f0a7e2df43ff8aff144a0864619835f0ded49ce3ff8aff24e61bdc15e853f16fa1514512822904320d7c61952738a7e2df4947857914e2411451247ff8c5a189c9a887ff251e2d2634d840524e51ffe3ff86f7057a14fc5be8545144a08a410c8c330d8a30e23ffd35115561ffc5a4928f297b0d8437b528f8c5a189c34c4b4996921014347927296932aac3ff83610c5a4d4431386f70d351ffe9a887ff0a7e2df431393510c5a1a6434e8b490dee434491d8b1da51e2c72a13c32715555076152864704e20864836877f05854eee61c854919594ec62df853f0b62150c1fd939b88920ef29a8c53f16fa0c9c5558a252aca29c294dc0fb25354c7634d9301880a164a3ffc5790a7e2df42a28a252ab2175c88d8aab0c8e417c15281070ffd42de2008476a00b193c17190b69fb7038c8034fcf8802401230cc5cd0c31134e1b88e8e86970d2c26d837d1fb604ac15884d304b219dc8358171056e0d64980945504f218a4343868d09a24eec14b81291f2706cc75c434b89b619dc158837d20d63f6c0958fcf1f2644d41a586290d1a13425a3ca97168e28345a487b916894c0615b823e869705fc0c184db09a60df47ed8259069609dc9dd94cc9e771a342594f018a564ec226dc17100e2004c00b84d306fa3f6c12c82b1025619dc24f86b106a60d643f6823f1e0216f480381ad018207d426d84bd0d0e3ae226dc071200e15842b88695007a01047578e9f1b12136c74b4f0180e2004c06081ea9def4fe479d4d539aa6117477a4d579e023bdc22a8d56a4a3120c92852d780a6013c2419350a4bf19bc2418fc2a4bb01bc03584e4a447102c91152418e02419284cc5fd0cda509a848c64b212106069cc818127352e0601f92d696af0fdc980810e9663096411e49b196a214745ae498784da176c1b885f90d4a1034408884110721ff4789861729351b1e136828e869f0d3c57c89b10d8e261c5c08b570a422cc25c0c35f02fa14644af896127b1261e5c08987130a520a363c4830a3227840c394bd12be25845ba86690d8d26c64d889e09f87013c02984d4925f24c4497802e8b2f0a8c2cb49b195f20d3c28c89b124820df456e851914e23f0c555864306363f445124fc3930e061c4c2954a93632be40c385191362497c4af925c93632be41be8fc310961c044d84fc394ce3f345684a0ba13202ea4d8c6b90d76190450549a58cee0acc31d434fa63a0d3c1c08af890fb19342c38572869f272c98e8519134a0dfc79f89d510fa21ec1a789bb13d619040be90ab13623f0c4ca46c7a7b23ee4363944aa63b278428c8af9087f061c21f86310c72551a920caff13da261c4c2925ca4670224a0e50ff81e643fa402c053263917ce11885f3100a3cbc7c54ed9a46616ec9204d999d9636642498ed8aacf0dac90d5565a56a1c249c8555d8bea5572ab1c5f90f1955861fa83d68be7197c2f954438c9e1abc2df841b2885512e357944b0a19513632786af09061494337944d246516a623e865b0b51557e32c86dcaa93122424585b52a91194e1b086529e63486c7989488a19711fc86554c78a6e531aa8bc0af0895513e35486b7108220e4a2795409f8314dc2e98fc120c9209e30e86110c2e187c4135179a56a545c9e4478d8f1a) (ReplayFast.packedGroup 6 0x7e43a587510e423dfc5d78f0d006e30dc98d8c34975f091c3f68c2a9183408468843c181a64a5a08ec035006e2f3a04cc8b7013204741e088c09523545c63f48c1a4ee23040d193b09183010493b93b1118246121e0c099116e353c91d811d152206540d581a7078249dc040808307e6417406b862d0b7218d40ff81d10396074c93d84d10de62fc43f68183188a313462e8cc119922fe466a8ca917c20934178803301a2051484b411d813204745e181ad17752a46a4a88b68133047445b853f0a862ebc97c9517013230524c0c2bd1f0902662a18c21013203445c6853f2516309204cc981182255ac60980d9013248ec61180f5184e30841f78251006e013402085450a862a445c68091005e03ac0798be7027e43ec1779007182d2a46609804917f6309c61083ef1822094401b853f0a86022c548870b20324c3c1de4a91a476308c0a5813f182e2f9c7c282d3183502666138c2107de2f349438b8d01a2305404c8143028a305ca8e8c2281332604608956b182601246138251006e010429f85430e16406404c8bfb195a4bba04cd56b1826036402685450a86026494d802f17ce03ac87d82f1257230724c0c98122b123062a28543009a024401786350c6e072c0e28104878332bc7f4411d916e047446088b724ee0fec2a08f7f17c631042a1853f25f2020403e806f24760ef405a88b70782010431686270d3a18b431a86370c66189c7aa892d039e421408280af1f6124b63ff81fe918315047bf8c1f08aa3ea208ec8b70a7e04744608941183d230645b951711811ffe0b687fe918322dc29f854325f2316c46081a91919230662d8cb918f223041f780cd1955230629f89411961047645b8cb71f52545c08e83c18346069c63f411da92a545c1e0854117b624b465188c102b6318c071811d22ba312c1458a56823b01047b188d707fa0b9c17f8cbb17e6047439d901922ed23066318c7b17b6010431686370a82189c9398c3705c20afc54888c119b2095c34e83fd202924b65ed80b50c6e15042a2862718c634c48ae892d18f649cc61b82e1057e2a42496c541125a038c0208c852ad23d528bbc53f0a860ef465f841d087a4c9c5cf5159a47644ce31686270d39422e09c95148e531d74394502b89521d1a79bc53f0a823cda7d4d51718412c7617f8b1c996f22dc65b927723ae305265bccb7116d34de66384a717ed32de23183e1019a14fc2a18c85077a32ae63f8195035a069c91d853f0a86107493b92f9010632ac8c58b86995700d4022853f0a8a08946018b99192a327c619808f01560514128902a990b06ac0d48c9898ff16fc29f85b10a864e6a63cc53f0a860ef263bc6e70a6531766a48ba498b714fc4a04c4786ee060a622c1830c5a18d42a08f7f09aa3522620ccc108aa32da5f8cd37188212842518bf0988332cc2548bf4987f053c8994c2f809e03ec56c4be388ae117465847d182361d043e884dc96ff033c9754b7b8c5a18d4027805309a12b7e078811a81eb013407a4adb8a82150cab04ad98a8a150c01d9552955b02448fa4aa9836a315a41bc0ef106d2a1e2df85b1036a110c8b84a81893e206a05cc0c9017129be0e581fe946f0124126870a946b073c0994a238d9626fe0d686cc91e3024406380be91df03b484548b7852e317241bc14102151ffe0b78fb08a9b0dbc51b42df81962ed20c1c2df03060db40c183651f52269a16fc7ff14861ffc47788f103060d942e0863715660d640bf89be83071ffc29f82df15b2288c56f88370af222dc8328841206a153410b81830c6e189c4ff89f922522a049a882e0944722dc3ff883705be14fc56c854513fe55644fc8a23185922de3ff82df11de23c4a1387ff070e321241bc7ff05be150456d853f15b220dc2bd8adc906f1ffc16f853f15b232ac41b8adf13fe327c45b8c3b144708641b08a80916f14fc2a2822906ba0e1a41bc7ff05be14fc56c8c9f20ca210481a854d042e22dc3ff853f15b2060c31b862717c620dc54048d78a82151412b82408f7318fca1740f5807a15142a1809901ea00ba16fc7b905be235c1ad89f50a7e29bc0c1854504522ab451a48d78f72235c539853f14de18fc524942f13e9235e16f83610f72060c29f85450452235c6178a2314de08644fa4a2391ae14fc0c18aa70a822aa4555857b18fe314c4fcd4cd235d235e16f854111ae0c6c55448d78a7e0c6c1af88d692ff096c12042df990a0b7c3ff838691af2a1c4fc8aa7208e1e4c55587f5246d0b7e0c18c7714461ffc16f831b11ae509a16fc6370b820d5c63b8a230a82189caa882dd05be05fc7a9897e9447013c028917692ff43fc8bb47b98ffe1ee41c38c850a8215143ff82450f720e1c6238231030631e418d8aa912fe0d845bf497f8a821ffc2a282450f720e1c623853f04622dec9c791588f7330fc3dc927312fe08c42a0853f16f618dc2e0835703060d6c5548a23155b0c6c10c8c2e92ff18dc2e087b906ae15042a287ff048a060c29f8c4106360d7c1ad89f915522a9c556826d0bea0a3492087728f7315042a287ff048a1ee4623834718891ee63ff85410f7208c44bf8174987f1ffc2a08c3f0f7208c44bf926702fe0e2c62d52678a8208c43ff81830b8218dc1ac838b18a60c6caa78aa8987f15042a287ff048a30fa8bbcbef05de31128accaf70462292283cc0810106)))) (q (q (q (ReplayFast.packedGroup 6 0x21ec2e68bad11e52ece43d889f24a62ec681e889c975b0ddc5d64bafa07a23625d6c2752ac521ee43d894291cb23944428b891175253e90d888090f72eb445888eb175e20e47898f492956196c4a7903d11a62ec448084db10f52ec61bb8822975f2eb4475903d11a63ccc44a4bad916217e41bc865d0c82525c44a4ba78b6e111a5d2c45d23152e261d58b88973b19342ae4b9b92ea25c448d4b9582560c325c8c36f20064e9a5c7c03f008217842af4b8d8bd618125c5c5eb24612e2679990311e512e1e023908a970b0d7c45e494989b625225a4c0472129237643384db11b92b5e29b9022959317242e985cd278625d2560c5cd0d752ade2119326955f19042e6953a950f0d7482c4a7d828e364253bc363036d29b647e8797120523b6472879711d9204e29b88130ece41b24b8c5e112e1281ea72912892e319349e1492d87563ca23cbc65129011cd63cb921a85c7193c15482e2899f014402786390c5e0c5a1dcc86f0a3a21b216fc3f30771086e06d83f5253e0f520aac21b014f1cd41444013802603d40538155036a306a0aac0f51849029e642801381ea016c00083a705be004c0aa83c115b6133c62f8c1517d6319c2538c69034e2f445a480ed23ce029c50348d78926313a267c4cf018e401a267c155173e004c89943c18c5a18d41e084d082ab004c16f80c901a203d406380010c6e189c6108bf3177e318c65d956b189624b463d918105de133c0aa8bdb24e60b842498c37057e29da267ccbb17e618b42dc86350b8218dc0ff81d303a2071466084cf0de6235c651492daad6312c65d8bf30c5a16e431a85c10c6e056caba81ff19460c5c0e981c505e2330426786f311af0d642518aaf06d6060a009c8d705be034463180c9177e55ac625804d01ea30840ae8bf3018e18b42dc86350c6e1504313801300ee10141fb915d12e255d40ff892d19460c5c0e9944b05e21a4c66084d50dda409c564497185be0344631956b18962fcc00083a70b7e16c4223853f0a8231ec8c082ef15ae2adc1d58ac0802755ac625804d02ba2fcc000853f0a82150c1ea80132002021463d918104ba09941778c37198645742a48ad68027004c06048d78802031c23b43c187ea49e216fcba301ea2e340d68b9881eb017c00080cf01960b7c1e0928d170a2e7cab58ba717222ebc5ce83970aca235c5c480f5171603c44b88a6d0796476c93e4a6d975e2e7424f84a71742100490449718782033c46b8b8900be4a340658b8505be55ac5c88b9f174e2ebc5ce856512e200041cb804d018e18dc2a08627170e25cc2538ba1080240049398b9505c246045c782bf05de29f207ac001175e2e741cb80f526b62e1c5d284a912e74bfc40d48d7819e0f0416f928d173e2e9c0658b852ad62e445d78b9d0aca25c4026929b11ad25c6000853f0a8200fc4b88549171d235e1e080cf05be032c5c2956b17224a345cf8ba7175e2e742b280010a7e15049398b8f0a92235c0f189e691af18b42dc85c10c6e14fc2a08b9b06b22bdc4f381e50de6311c53643c191ae034c1e08001074e2a1c64848d791ae0b7c5cf80c7200e44ca46bc0cb176a2ebc5de800105be2e7c5e285450a7e4dfc5d885490076031c2a0840117962eb446b8bb30aca25cc8009181176e0bbc56b4bcb880200040658bb5175e2ef41cb82df173e2f142a2853f26fe2ec42a4803b018e013c0a9808504ae2ecc2b28bc30f5e50e420e84729787017c02e87630b09235e02888d7200246025dac091018e03025d7c5410a864cfa5d5c1e3017d2e7e2018f3685bf034c16f8baf18c631a421c9170916f03bc7bc47bd87c23c32000c8b7247622dca4a80010f7a000412387ec97273cf494847bd848e14fc2a282251855047606c92b8800322dc000927700fa020c14f8c6681334cac3854001916e14fc2a18cad116e04746a780990a7e150c5fa811d116e353c82e9133179e000458e809902920c645c98b9f176a1ef4385901925de2eac5ec819b180d2eae6a78bab24ee066c03e8083053a2ffa5d5cbdb179611542298bab17c22f4406c9358973f2f8c45b4b93823a22dc6a7905d22662f3c58e8099029200d45e147bd916e353c5cf8b9d08aa2e148ad8b9280032c7404c8149063222dc6a780410a7e150c93b83bd00de10f49468bb50e16019c80c87bd08da32c45cf92ef181202ac9938001177e129c94d8bf2976b00d401b8033176a2e1a58ecc11163a49ea5fad28b25192f8e29f854325151c460778710979f316c45b4bc18a7e15042c94bbb84ce3f925dacb8f25122e5208ec8b70a7e150c97c88b72a2e04725d7c0cf17252a460a4813b17e9047604c88b720ba2f8c6448a9107822ebc08e8bc117622f3c0a4803704a2019c3de8bbf17c614fc2a1927700fa0fcc1de841d08da0a7c5da411d813222dc020853f0b6215142a1811d02922f7409d8bf501e6013c01794f5077904765d78099116e2f8c6448a91078241745dd811d04a230b48a89276823b22dc5f18c89023a01145e1d30b0131047601b811d1786065c5fe4baf81322a441e088b717c6322482e8bc5199630ec0228149006e07e43a78baf0e1d2ed65da845518bd3046025804918912fee0118125017d2a469438a9097f334dc65a4a91952222da5f1c08324ed2f3e0258c5b17792f360a38c7c978700dc0198b8e9777011404c88b70a82) (ReplayFast.packedGroup 6 0x260c48f886f12ee225c2bd956512fa240ca3693ed07a608f4780887e907b00f4488888f1152204c2bc886f11964e244ab4813807a232c409883d112a41145cd483d902600f44658015084e247c44b904512e225da213c4272369204e4658015116622c445186430bda490c44047979a8a3a341458e4e8caf16bc377447391fe15ec47e403d807a249a160c41d053311cc756403d807a22c42f688cb002a22cc32184652682220201ec03d0cad01c622e8e9c807b1e5c2ee826d00e201d414c85fb081601dc20e84731196005401e803f18ca36147148c6105823c7c9ee881f1082182435b89828caf005444a8657112d1e5e232895e8caf173c46586430d6e11942e785fb1f49134e2e28446806300c44c28015131222d446591b510821fd49c18579007e01042698b9d12f118f60d08eb889a700c445a8015131246d4420876d27222262210c2bf1bdd107e1b4938485fb19c41bf903884e7486c10c8f49107900560388075053a005473f86f504dd00561b0801480e709d4aae401586be09bc33286f50c961e5c039807500ee005417e83831ff2515c13943b98bde4fca17ec8610f2e218c42f885b2aca21da139c4e52145005613786f50cca192c03a807306621a6c8378017002a0aec3cb80770b2609bc33286f50c961aac00b801900ee15042fe8f25217212cc1e9426f806225aa01dc2fd0c760b1c8384031806240f4447827304de09d4199863d09a61e5c2fc85d1256248943b3881d08124ed4a32841f08c600ec1dc8916807700ec02085e3088d00c6137833304e618f41b8807100ea0a7426987970bf200c4369803f00820e1c7128e810842207432b88931f2223b232bc5cb0a924f22210c26f04e617e478992b110c909be139863d06e201c403a829d09a617e401886d3007e01041378a87207a29b4443838711b238947408fcd0a923eca137c26f04e60dc40388075053a134c2fc8883110e4abc442835f1cde0df442d426f8c7a1744139826d00e201d414e84d30bf21a9401d803f008209bc7118cfd1ce2315432b82190a924e942048421117e178cab8465789a601c403a829d04e618f413783711cde1e5c0188a6d119e4e4c476837d10ed09be26980310cae09bc1af8a6c8caf2e14269426f84e601c403a829d09a600fc0209045043209bc930463d80e201d414e84d30f2e09cc2fc86a5007600fc02089750c7a240454388d3112a09b42eb90450432498467a8e271c46204c36286c308421024225891a8c7b134c3cb897504e618f44699565112918f613985f9207a22547c888ea89b7172c1b885f91fce3e8c7e444d389a601c401f8075053a136c71744d389b600c426988d50c7a225a269c07100ea0a7413984d30da640f482d83868c7b136c018898304e617e435280710076010403a826d0ba2086414c89771d363434636864d0b922e3c40f891f08423c7a2e4c03f00824f0c2ae85c92745156e80f81f889b71b4c37b43b984e609b42fc88bf11e641b41bb86d70ecd0b8e15f8d8e84e709cc01888b3116217ac44082e306ba227c7c88bb085c709cc44088b10bd6193c01e803f05c63d0c44e8f91113d09ce44d803111661e5c4568071007e01d414e8881043238bc711826f8d8a38aa018c87b0bd60ee431e865709b6229c81e889b11023ccc42087f50eda40d442a807100ea0a642e6803d007600c401f92432682211c2bc827304de21bc45682191e5233d46b783a925e20424a1e44db8cae156c26d835b05c5136e2ad8657077218f443d85eb10ce3e9c2bc84db271221b4437886b12aa21dc864894890df00fc020941490db219c43d84db271217342f583b90c7a195c2ad94ef10821fd430484630076010420a84470b6e178498b887689b721ec2e685eb077218f432b855b29de21043fa860908c600ec02084db1192105422385b7262e218226dc8c30ab6195c86488c709b62182433c87b110621b4433884a90db21b44468fad111121b62ad865709b6216a2adc3b90c7a21ec2e6855b10da41a4443486d9102156e43d85cd0bd6156c44f827120a61e32423c03f008218148368579282a22b22adc657077218f443d85cd0bd600fc0208847207a22f435b9389108223f43fa85e12746156a32bc3b90c7a21b432b886f110918f631e86410c7e2e3c49f465790f621b413683b90b9a17ac01d804110de0dc484d9341292e3f2c42084630cae239c8f793f090df3c6c43d486d90f617ac453889d1102190432e836f292d21ae4619389127d21964408fcd11090ee64548371114221ec1dc88650556554418c886b0c822e4446f486b90f617ac9bc941f110921961dc88651176190c43d85cd007e3f2ca7688e711be42fc4724865877221ec2f5890911b619049bc43b9914221ec81e83b9117e21ac425878f0cb6242c26d886490d721ec433c70123690ee681e887b0772212c3808fc7236a230a1dcc66b1152228443d85cd0bd61a94a9e878f1f92183c30b865b10ce24d44a6886d128a21ac1dc486d90de4c5c436486f8b7a43d4446486b9f8e21042068f8d0ffa05849d4486791420ac4173887b09b621ac43c886710de3efc46e48678d624314433864d1f5621da450c8f51142229c44f8fc710723c4c5d9889b20a6229c7e388391e92253a45dc87b1176230c32094ec91eb21ec2e68bad176a21ec47c8fc710821fd47ee88f4976b)) (q (ReplayFast.packedGroup 6 0x1c7e97884230e3d2e460be8b90988f0144104897a988b14fc326863a898f131c8638f1698830aa416e4c3b82b24bca61bc4b5039e4e8261ac1d51fed30b606490210171309e33385871843193434c4c1d87ea4d1a60ac35f0a2d304e2f8955e981309c42f594b92769301e1b4944e97ff09d42f785cd27e21e4c420950517fb1854a774bf586d20a325f9c2a9064e0d8418982dd17d70954a104be39e7a4b7a04bc0970165209e1c8903b10450cf621f872904650a3641382750d4617342f786bb108220e44228f890fea1ff47a487a3267a0a34a3293c9067a0e441c780cd08a209348774be18d4e542a5edc67b17892f662f086b10b8e09e49fd802e911700cc01b8039006a35d4670843d1ae50a0e2e8828284ff00cc01b827e8fb3222c24ec641093a1f64a774bcf84be0cc241ac36b0eee212c79787010d72185441a4bcb86d24fba5e0c03917823b2a3ebc033007210342e787d7093918861b78620978b3dd49de4bc1806600e401a8d17035e36725dfc0370072191c2a7449d88fe12723bfc2c50efe0a1a141c033006e0a0a5dec2ef0f391ffe1218245010600b41ea4015802a1ffa5dbc0151f9d05fe00a817e82eb00540ba4bb5802a55a25d9c015284d2a2e00a8a8a97630054aab4baf802a51325d5c01528852e7600a9370900b00544024b9b802a3bda5c8c0152759060600a8180971f005486b4b85802a520a5a2c01522d92b2600a93d8950f00549fc4673802a19ca536c01529ad297600a94e8940f0054a2a49a5802a44b20bcc01502f1262600a9446930b0054a424983802a478a4bec0151e6925ee00a939c92f300547dd4977802a496a4bac015201d25c600a934c92d700548004965802a3c624afc01524b1255e00a8f8292ab005492b468b802a1a2a4a7c0151e9d253600a9298929300549244945802a48424a1c0151f7124fe00a923e926b00548874927802a44d248fc0152101246e00a9082922f00548424911802a41fa1d1c0150745242e00a8eec9213005480a4819802a2062481c0151ff5205600a8814920300547db48ff802a3ec2419c015106523f600a8f6291f300546f948f5802a3d7a017c015005d021600a808491e7341c75384231d2d23b673a8e7308aa34e2475c6ad2975239e0b8838129e12396244848307b5237e2fe823e91bb00542008ff491b704f408c47bd80961ef2020c3ed0081236635390ca91ab0aac80248d38d463f02467c5d5268509f62ce827c919700a4aa648c98d4e5502463c64329e5230e320953a9183175c9c64865a476219245fc403178122f606b9574917715144d248b78baa48aa45ac5d527a5005e09c801684df193c137403187ee00c2459c0d9175522c61249320887f032c68842b5870210fa094c2b502510c963278324915f193c86f48ad8c9e434a454c64f2425229e327921e85bb193c16e46258a4a497a311c6250c4e18a431182d691471ab486748a18b56443244fc64128212276323927e9137190c9b948998d4e50b244bc5d1050118063538600813f16fc04f489580724b32449c5cf2811223e00a840504ca4052085d0212589005e076810a8017108c9a9871b0156000c0058016911b0e7497c48898ad6421a2a9c64f0aa51ef606987bc910f108c42d40bb827203b425480bb2509221600a85c12a95220e3258f9e8da3192c368488186be1a7a43fc5df236121ee857868f2125152e035806903fd131e424922d0a950c16182863a82ab08040aa42e18c9e0b8225fc0cb0e5e1d340fc413382a212fc8d0812d0266131c8fe4879802a3e047ec4877802a4ba2437c4a925d5026601980988f6f032c45b43c78196230205dc7270f6e02ec00583c690db00cc068870c90d70f9c01c80d3028e1c2a433c03301921bfa432c15907fa139434686810d2a4c6416b91df090a4c92431c30d223e0c42430c38d1d05217e20091d090b7033c977485587ce0fbc77247cb806a00cc66f445f8bda1fd43e5846508bd211e2e89432907b2d14ab28a5c902709c4503480782a242cca9045c983b24cb2239c03722810f5e09f811a86bb1194574426f86ba3d0a03bc015010a4004132869880eb06940cc81ea8083051425184dd203a206a01fc015009e40ba018c4b9021e00ac1eb401985d64a4200bc03908460f9c858401580ee0064327803f0082005c44f8031113a0054456855d110222c482385870f2622bc3fa85e90b91005603b8017113e00c444e80150c7e50bc4404017802e0da400a82750032193c564883d20ca1adc30a86412a0a1e4c3fa8943127e17bc2e44017802e01dc443401780ee006400b836906da2eba00bc807002a09bc03b8019002e01d440988fd0c7e413c18c9551055208f448085ef248615e49f68472907b006441c88451e921e8c19c838f05420c64aa8481384da00542ed80191026507c35b8319107255447a482a10671204e40380150c8218fc49f480790260da440348138032193c00a85db00ee24042f785c92a52207a403c019002a176c4098807285e1adc475884505521e8c9359550900f00fc02080190c9e15742bc86152a0a1e4c81e8587100e23ac2b3897a902700fc02080190c9e15742bc80150bde1724921881f0c2a541a03bd05b003100f668e8d77051635fa018d03d0031005600a89648033005400b801900ea01dc4658031007a204c2bc883d1166) (ReplayFast.packedGroup 6 0x2adc6944fb78aca3b0a6d4c089258934b60a18141027236a2695cd2d1a4200646954fb1897e20da7d4cfa91b0935ce0268d729b1b37ac68688871d3536066c28d8d19c635ec7d88d809f673aac1f58e929f63051c12983eb00151ee64c989e3138e27743dc89b49f570bbc1914fa99cc636f45de8e489deb3ea478183e51de93ea61f783e11df133e66718d0d19d233e43498bbd19f53e7e75582531cc53e466a3918b1a191cb639687330e421c7496f8465264d11ae235846916013e367c680cf01a6340a7c6ccef01a238127c1cd29231633ba6c5cd8b1a5203246774f659eca35ea730ce63071a3a126b1ce6305d63a122b6c56d1ac521864308e60991319ac6444f818dda1c92746ce6b071a3a327bdcdb5071a36e27b2c38d1afd35760a3813b1ab93d8e02680d501093d7e8b291611a7d3d3e7b28e0c9b17033c0658cda9a3b362c6718d1d174a360a7a1cd7b276635fa79ec27107891836175879c8c1739b46c78e51177a370a2cac60d0b2a182a780ce6d1c1e0e3474745b38b66170c2244eef99aa280a6cfc1411b3d336666c8a4c9d8f179404b4e3f80a60fcc0424df79b223d4c7ac4dd58d5a481437091fc9b5b05446d64da380a2368a6d6c2ff026134960228d249b4725c401782091eb1367e0a281391b59358609d81491ac135e62a285b10c6e4424170486ba60a04c23d6c0fb02611c46397886a875b19347a0400782824b2c3888733000e1eb41d64d6f8dda1c6a6b3c047006a1bfc540c739150213926a8c15d25e5349e35686ab0ded347e1f39302990b16c42df84469447193c167863a940f012c0248df6937f26fc71f824d1cd526fe12582531c9d22f61048f7a8e3f054c40246ed84a650d233ac2b1140d0c1601690f6817712bc182400f88ba02ea004c4df09260024007871e8ca74f9431d42f588ba3c02056c6f50cca192c3558a23015a056c17a86cb215e1b3c2d785b10b6a16dc0d486ef097a22f40ff80a10ca601f403d806925a208ac198863b05f2085448f8e250d2e4f4488142f58dea199432582f5137e12f637681d50ddd0bd664280ad02b6288c37a86650c961aac0ff81ab0a2606b403e80d70d9a3d442d785b10b6a16dc37686ef0142347c34b90ad1a4e0bd417c8675097a14ba693cd27228e0e1268fc06900f6061425984ab09620bd41d289710661321637a8665190934666a384551d4930d66ab845708a63542056ca230dea19940568c35190b192c28a81ad1ea23ce261ac6f50c96199434d86cb215e178ca354a238dea192c0ca8c84815b1bd43258665015a1bbc2d78a228adb347c22a8d9e815b1bd432586650d3605746b386cb0b5e1bb40ea81ff01ca3bfc37a8d67215e192c36586650d3605742d786ed03aa07fc03d86cf06c208ac06b80c706be069435586990b62481c0d48c3506ca346405686f50cca192c36585af0dda178c2d88f4d0d3607dc3558e2509662a5c15082710ada0ce2056ca151b463b1c056824f1c5d02b602b81431ade3bbc1f383ab015935be6b78dd507ce002a6b7cb8707ce3bba6b3c6f50c96199434d815d0d323d343558d6703fe06b40d5807b00d2035c3668f511c4a16bc2d885b50b6e164c7f080a1096612ac25883a522062a1c10890b89acf1bd432581d5206626fe2d789be9ac7364c68f8d671ac635e409e8d6e9dc33a3c8e98ee08f0b1aa413a85ef0f0a5192384c271208e1c2444b46138bb609b4351840f0bf63cf43fe87eb10823cac309909a9e7b187430892469e6b54443774f3387f611e278dc901074a00ba301c5cf0fea1f0c21295090c0521de0ad80e510ed1e36138878c9e33103c2f688d29e2f193ca5b4bb7809a2eda780c0c901753bde1f092d89ddb082c11147c981e20fb43e44ee584a600d40a191b69d9705140a4814b1ad53b0e22a931b0e560f223e7c035234d11b61f387cf08d93a0e2aa8e1c9ce703b493e4e37a3fa492a713c4a701da1362712c15d09c9209e1b488269be714fc2af9437005208348b74def843241b482191169b3738dc76182bf1b35367628e88489a9300946a44d91842209026bbc5b10d9535d66ba8a00958b197432c865b158935d64fe837313e535ce06c80849adf0bbc97e4cdf99be27926a7c55524510c3602780510619352601182ba9a8b15ec5864d3780a2096c0424ccb99824edc1db8cca9a6340cc28c84c69a2f08341144273854a09ca52bc5ef0bda17a452b4aa78c8a19245534cdfa99e276266cca6708ca295266ac46514092bb625187c8952f2be4506c35d15c120f654b8a0d107a2bb24d3c1d7036d0dd61ba89a6999708342af4cc98bae4282661c6670b0e53e2658d02719613306015802d057532e628f8a04996f123433f4cb19a922d82657c5e30a2a220a656d173195738746324ca98c964342651c2ad0449323624188ea9913193c1938698990b064c3674c7f86be47a263ec2a506712eae20c8baa98f700b463cc029091901e603c833098cb0aa419382e098c7066c4574c61842e0c6416e4c5f847a096412d869898bb17ac138836b256230248bf881d27c516a632482a50b51316e3328ff9263a1a62626c08121c107ee0f881f503f604c22cbc65d06de165a56bc2a515ad312e5af8f671621312606b93588fd304fc1f184a709b91f462e787f527c61ff23e4c13f0fa10f1629c83c50f91167e2d1859f0fd1))) (q (q (ReplayFast.packedGroup 6 0x1a3c34986850dea08f40c291cb053e42dc8a58885131e15bc72b498f887a06d488582da8adf483415e8d2d0a2206148e5829f216e3e340db898f19c215bc7b28e8d07de3dec023879d002e1ccc7868473063e38824c7c6ad131e442c642822518f638c24c7cf8d057a34b4356923b217a3c5ca36839d194612344df8db101d623bc7b28e8d006a4c8a477cf8d0f9623ba442c23d030a472c85b8885131d26a60da89b8931f0a7c72b4885910a240e94381b6910b0a7c0da83631a260adc1118ce1216e3e34696841d0d5a03047dc8243010e105c04d8ecd06b218dc2e3843b10aa3fdc38d80ab19c5183637386df0d1e1a4c34286f5025e08f46d0456f9ad2369c6fd84210c1a37fa11ec18523960a7c85b925d03ee3544712946f039e074c1fb90bb076a08f40d581ad12060b6c1158863048634d46a58a85117215bc4fb40a1882e028211ec44d1fce06a41aa82db10c6090c1158d351a962a1445c83671cba36e41778e42825f06148e5829f0dea42dc097823d0366145c2949006847b06148e5925d025e056427290bb0d0a1a4c85b86e70d5a08f42948a8b27422f6c9068e1b136a090c174423d830a472c92e812f047a0a7c37a86930dce3c6211ec29f216e1b9c35681a7034a366c342911517662f6a097c6e70d1e1a4c34286f514fe49748e581851bb2145c294823d02a64aa4097802301fa48ec6bc80b3110a29da11ecdd90dea145c29486e70dbe1a3c3498a7f030a472c14f90b71c363b0411e8363241a28a44da423da22a344c15b823d1f720ba452b89a9137a263c32193409bb31b9c34986f514fe36860c291cb053e501253fc18523960a7c85b8e2528de073c0e990bb0a52145c53f80b3035202541aa8d9ba01e3b4a53fc1bf14fe0d8c15e920d1946403c6ec8da105d21e7253fd11514fe0adc11182411d4e40bc6cd94be9c4707b480e81f09baf0adc1224ca39ea636441704ba7808e375a038c0711a7d28ce8a587b8946316c42df8442945b16c42df844a85b70b6c70c4a2ba152548a481c90306a527be4f78a2b145a28c47118a329207240c5d3835485b7328c16d502f852e33646a08e4d85163932813c46f2047358c73a48ff8c6e18d447f501f81e6477280ec153240940566df8d891cce2ef4726430fa396548c69592870b720614356815d28de06440fa91fd02620c3c7968222a01f336454b83691d11401e73a8e1b939a11944e848ef9c3623ba70bce1711df35a46d3804711dd401680284f90a5251bc0db5005838206fc801c15d25c1400696d946c9a4b011c6924e638f7a398c9854ffb8dca52727fbc9bf1b621c3a67fc039006633fa7fac3fd073a4c92751c3e107de3a8a7f4d3991ba13f060a987ac9f7342eca3693ed07a600b411e41559b1238ac6f48e6702aa393278cc5172809398676b8e609a57082446f4cf59b6226fc7c687cb1ad238146fd8e1b1d161c3c37f87250e7234ac22b8fb899c733e46718cf5057e33ea002ce992616011c0028ce923123692771d0b7088d36ee6dd8e2104a239aa76bc8730f7938c678b8e3093cf119c4e8457d8afa16044f34e6582a604ba70ace150c6e16e4a2583472a453856356863b0dc20d2473295229ad709946b949b99ad6385217ace991d52361469f8d031d3a0bd46de49b7937215ec4db4ed5964e1194585412f8d5a04bc875867123f935760978f09026134b66ae8d2c9d9b0fdc1ec4dd582a63752745ce8b071a382a711c2711e312af655e946c9b9744ec11e4d959a260c4c0c68025047d358ea5f8d4b9c46396c15f8d7c9a270dfc8a14abd8962476253fc37f1fb128a66b18dbc917322e45148a7e94eb4c446db4a2994ea2fd45144ab99b2a3b3476b8dcb1daa352c68983e505e927eea5f8cd913f60c6c1b68e5c93f727ec13688970eda21048da8abd08ca2ae2764c3831fb1209ea5f8a97104e3362760cd6b1c09398e1f583e51dc535ee0a08d7a9ad735ac75f4d7b828e35ea187c029041a04c4338830e9caf39847024e53860e084412244219ad210846fd4e3d9b0a398c15f8e289a6b012c02480451a69339601a803900663392718c22323523f026edcef307be3ba26b5c38d1d9134960258d249a5b34b46ad813d1ad527ee66a89fa9ba7091c12189be9b6b04ec0a38db499c300d401b803319c1374601393e09b8b084418182ba90ab0f8442a4db39c62093c1298e3c85d30ba47608dd105de395a174cdd31b8a0ba46d94dd385d60bc47294daf9ba6376c2a48dae9fcf16dcaa14fd98ce2218a47fc10511fd37c62a1904a862b04f498f83151be13f3e01a87bc9a47011c6914a87950e0c4a3dec0d303f21d3c3a8870f0f7a21526d8c0471b613eee33791d91f7535760a08d5c9f773dfc26a46e18d5a1b841a1863a9f67461c0b24003808e000c0558ce89d333eec7d94e9199fe02646f04d819b023a641ef8ea29b030fac1f28e908017118c7dd8d81170e002c6744dbb9f7e3eaa005cb87001636ea7e5cd1704523f062a2863a9f7f091c93489be9f770f9c1f78e989f57093c1298e2c9d8b0f946b34db1809601246d84d23809201146914d459a8a2c2a718ce3104a23b12690c759043933c60238d2099db014412b808499cf339c6788fab19d9386e2318e1707de0f8485e8e1a94df035c0a78a6e9f734b7c8b18cea9a4301146904a7d9d9629f2700ccef1c02) (ReplayFast.packedGroup 6 0x2560c291cb053e1a1485b812f05d202541078dd524762aa4642420f812a002c34786930cf61a1437a812f05d21b9416d818523960a7c85b925d0d5a0bd4943843d086211048a59419015e06d44c788ff0456171c6dd915f1a5a083c6fe8f5f085a39d2107c38504f60acc107442d93ce47a46e58d2326150bd6349800b0d1e19ec34286f5025e0ba437282db012a061444280c300161a3c349867b0d0a1bd409782e90dca0b6c04a8885030a472c14f90b7085a506417a479d9bca36147d88d3e89a716dc26942f5836e22a41b1912f1f723b3417a8ce51a5a279c3e7879c91530d6c1c28c650552539a3e7c363045644bc6dd8fb904863b3469187bc8f3b33947c68d2d19e23dac387871b1c0110b60db91cb0d5a10b485e87cf28da0d141b183850f3a0aa40129010910b061485b91cb053e107435681ed1e120a6c2488fb9010e105c04d8ecd048606dc1b182bd0f9e3ea46728db1137e3e3469688551fee3a44a598cf88f9f48ec879409585d204bc3428185216e02546ea871fa47628c204ac00b0d1e1a4c33d86850dea04bc17486e505b6061485b871f250e452c04a94191fce06ec0c291cb053e1f3c15e90ab202a32ac1c247cf830a472c14f8363225e26d47dc8243202a0c6c73340958d5a48ec217809503760d141b1879d84f60e141058c648e3f002c34786930cf61a1437a812f05d21b9416d81b8892303040f6443b889a009c20b90da85b706148e5829f1aa23894a3781d1039a506485d8f090536090c691843b035a0b6c115888520f622e221dc29f216e11340d48e7885d304bc0c291cb053e1a1433d8693216e002ca9191d90b7210ec24882e9250e07c47328863136a06d453a42e9830a42dc097800b2a461a3c349867b23960a7c21d849123b23b348f78f8d07fa139409b815310c607bc12180c3137e33d469189b505d2279c7b28497806a4c2a248cd51035647ba21dd5230b7616bc0c290b708863544a02412f830a472c14f86f50d0a19ec349868f216e002c097843b0dca124424b81b722e202cc0118e23200d125e005868f0d2619ec34286f5025e10ec3728517030a472c14f90b724ba06d424b8363057a25e4170944b0c6a12246ea93eb25b61c7c17a80c328da3c247a98fa88e3f1a4c005868f0cf61a1437a812f08761b94248851724ba125c1b18979289618d46ea848925b64fac17082bd030a06d48e58e1b10aa51b46728d2d216e0a7c7c68f091ea626fc6d8930b1c2d1b7e8a58e1a892f061409781b500161a3c33d86850dea10ec28b91cb053e42dc89783811c2a43ac7dc80c309123b349f58e1b05e9124628b818523960a7c85b81f71aa23894a3781d1039a06ac0d683f705360c3c7a085b50a1a18e470c8827157110ee097818523960a7c85b800b087645c40d581b503e2401a21dc6850d1e002ca9185af0dea04bc28b85bb0a1a12249f58f4123b23b3492e8b91030a472c14f8693216e1ab4672830f035a0d8c435920d03de34b412180c3137e33d476b8e56861f0b6c1159022825f06148e5829f0dea1a1433d86930d1e497400586ad025e1b9418780b3004e009401193eb25b625eca36848d18d23b1c6ea855d04463c5c15e88a71bee4052187c18523960a7c0dc81bf1c4a51bc0e690bb1e120a6c121836302ab0af480a412f830a472c14f86f50d26002c7f78f190d261bd400595230d1e19ec342812f057a476476685af030a472c14f90b70d5a3544a378f4110d607d40608ea7004a3b548848e3b1b5e362474f84a9229104bea9185af030a472c14f90b7025e06ec0df830f1ac63b4a097d1d906c644bc6eb82b71d4e088ca5f89fb0ab23b5410c81548017061485b812f0e3e002c61d819b032e1132005c71f025e1a4c347925d2396002c4de81a10a220b6c454852f02de25f2005c12f0dce1b7c371868f0d261a1437a871f047a061480191cb053e42dc92e86ad137a067c288852f002a05b472b8f8d06c64b24696843b19ca506411588851b762a1470b89ef1afa3dec74c800b1ce2343c1b480470f3a452424884970f9e31647a5443b86c64b2421687fb087618ec4d485c6937b04bc34981852006472c14f89b98dce50124d4ceed04260aec17388851bfa35f43ce8f7a910b0d8c6a5471f825e061480191cb053e1a4c85b86e71cae0614097900323960a7c37386930dea386c0b98f18847b05f4a43412f8d0a1a4c3478185216e1b7c37386ad025e08f40ac8c3b09ca42ec2b78bdb1eea1c7c098917326aa446c0d781b30899218617489b48e3f48340c290b7187615bc0ac84e5076a0f748e58805083a0a7c38f81b1034e06cc2888f8d059e0b746c889bf1b6237f46da8d0f0132377a167cf75059e089431d802d09191c7e9068c3b030a472c14f90b7089a02bc0d181af0182090c0f5860da0f626d22b7ca310362321211ec12f030a472c37a86850d261a3c85b86df0dce1ab411e860d0ade054c38f84e528da0ff41da886b110a21844d4486b82a61a4c3478cad1af221aa430c18523960a7c37386df0d1e1a4c34286f5025e08f430685110a5e15bc0f2916102a613941da83fd0e3e51b485b86ad045636ec44281b518ae4c140988dfd1ce2352c1738d7b1372012c43049b9a63e1e241918e5a910b054c37a86930d5a06dc6428363260a0adc098823f05f915be097860d0a2214bc37386df0dc6)) (q (ReplayFast.packedGroup 6 0x61414e879709ae1bbc8f783fd09ca057c435cee11c1e218e1c68e6c904734b43f6cead0883110472847cf800a1e5c2268c3b03711e5e3328d5123de12f23b4c6270c6e18d448b46ed86c606ea2b2ce510aca3a9236fc5af2a051b3e1258e508d93092c72a466d87fa0efc272864d20190b6e16d860d800a472c0c2829d1cfd0c3e002830e8ae3192c367456f8d5a3fe43368f5d0aee0d0c90c8dc485b70b6c0d982970859125e0ac93eb077e43340158c45059a0452221c64b08630d845e243bba4c23af216dc18523960a7423782db000a3ab216dc2db1c350c5670d8eac85b7472c0c2829d062a06148e5800508de14a433282db250e07a406086ef004e00942d781b90a2e30541b0864b276e316c18c8ead141a52fc76a941d1ddd0b6e18a91cb000a14a433286ad0776079c1c18381085a145c0da83610c961b2483784050d2a13945e3843108de3ab4696836505b611060248ce51a1a3a6c7368deb0496347a218cf391996194a216c0051d710eee8e5800508de19943778ff903d616bc766815309ca10141fe85571c1e3d7c1dd8517036a0d843258f4d19ca08ac83782e705fe11bc6c78141085a3a747148e49254e3aaa216ccd91daa49843cb43bb83d611bc77f8cd9059e4d7c17f9404862b38948eb80050a520c3e05682f58a2e3ae2174cd071a8223cc8c542db99b22834a5f85ef104640fc7c742cf9a823934744400b8b1a002a159c63906250a3e02380350e161bfc3978739002e4a4418d930d19f505567068ddd19de1bb438d92ee825f3a041c68e5e812b14442464093859a18ea005d08d05c1001600591cb030a024c0ac80051f0a03cc9d091dd1aba48148b98d2b11be446c01281a50332544a002d1cb24ba06140498159010a42ec1ee880518761a4c34790b7053e002c002818f033606640cb8f8d089a33fc8038ffb1e12090c4df8db11c1236d49854005a39606140498c3b0d0a1bd433d868f216e0a7c00586ad000a4a1c0d181ed035e06c48038a311fce50649b78bc521560b3c88d8a32800b02548e5925d030a024c0ac80852176201461d86850dea1a4c33d868f216e002c09780c3016a0a7c1b2808507ba1ab41c1838103a203041218027004a008c04389bf022a0af4002841d0ade50649b7844d059e06cc73a8db1137e3e3467f81551b6a3a447fb94b319f905566d889bf1c22369c09e83151fee1e2438d80ab19cd00160aa81b30a2e139c4bc82dd042e39d47c68a5719fe33645068275051e1dcc3b482b31b6a225c00242b39b4e37ec6ee8e031c1604f48154155837a25ec166848d18d218ea097c09523960614049815918761a1433d868f216e0a7c00586ad025e07fc0aa856f28324dbc269844d178a0b3c85581b322360e120aac6df200e06cc753412f825e07b204ad1cb030a024c0ac8c3b0d2619ec85b829f00161bcc2d785bb012a47bc0d88442812b0254061949d025f069c0d28e78812b07d40ff86df1cad024e34286930cf61a3c0c290b723960a7c92e800b0d5a02540aa82db056604bc943819f033a024c1878e0905ea3fa496d83bb0fda04040c68da3188e36ec73a8d2505d10eee7f48a8707090bd60c291cb053e42dc347867b0d2602540aa82db056604bc943819f033a38246898fb904863b344df8db105e90c3e04a818502aa0acc097819d033e4a1c34982db0d1e42dc8e5829f07063ee41218ecd137e36c470482f59cea0ba67af82f4825f061404a815505b604bc34286f50d2619ec34790b723960a7c92e800b0d5a0ba41dd81c10a2237f42168dd120024b6c1c28f8d061e1ab43f6830302023652216c00b2396061414f90b70d1e19ec34986f50d0a0254097815505b60ba4356925d077637f47c68d131f72090c766830f937e36c418743bb83420d1c1b1844d1fd248ec1fe83bb020210ec4be42e98d26061404a815505b642dc8e5829f1f1a04bc37a868f07060e040b6816f1f72090c76689bf1b620ba46fe830f9cea0bd66968e7d1afa0fbc24b42e99d9a36c40c291cb053e26fc69690b71f1a49740d08363089a0af44be83fd05d20eec016822519c23ea4751930a82ab04bc04a867b030a42dc8e5925d00161bcc2d785bb02aa054c04283fd292505560c290b7012a04bc33d800b0de6055434991cb053e0bd40cf940485eb061404a800b0cf61bcc85b812f02aa527434991d92396218c12185bb0b5e0a7c22481a10c190ba669689bf11de38120aac5bb0b5e06446a88446825f025409781550567076495b4155830a472c14f90b70d261bd404a812f041e0b6c372867b0d1e002c0aa82b303820d1c7f4836325b615c4110c385115231941548221202105563498185012a04bc16d91cb053e42dc37a820f0d0a19ec347800b0d5a0e0c0ee838102e63ee428b824302aa07041b182bd19f2350474b8eb525c63a9a0aad3eb073a05546f842db838e51ba097c185012a083c8e5829f0dea1a14349868f00161ab4a9185af025e054c95b84e507fa3d04435822b02e20d8c813420f812602ca097c00b2a46472c349868f030a0a7c2d780950d0a42dc0978ffb041e0ace0d09006841f061404a800b2a461a3c34986850b5e04bc7fd90b723960a7c69691d90cf6218c12189bf1d9a1ab41078ce51cc23822107c3fd28d64fac86691a3188a3fa4a1290c0825f06148e5829f216e35440c98f41061d) (ReplayFast.packedGroup 6 0x3adc0229163006a3e02216cead08a63a92174c2e91d3e350422a8ea6861f0dc41b58a4485b73a2c73442458f1e3e8c5c641c7828e04ec6e340ffa11a091415682dc81fb482c304400b81b6419a002c297001610b400284c280ef066473f402b880a1392005c0fd00ee00140059287097a3c94766830f052e001400581c700ee4a1c7928ecd02a60b6c07f9205005254b41228d350cca40cc2dc85010d1a1ab490180fd00564b3c25e8d8f1ebe383c4df803502821ef216dc077035603f207fd2d521d63f04a6a40fd81fa01dc21681c702a600140059105240a008c9ef40fd838e054c002800b0d5a19948829033240a00ac07f80fd188a4f2c16d93ce838f0a5c0e3800500ee12f475c41c7800a002c03b92871e4a3b340e3830e8cff06d473f460b8c961b32187c30f13a112f621c846e861f30d46a98d56838f0a5c0058005038e01dc94381ed041f067473f41c7800a01dc0e3834d0979071e03b9287001601dc0e38185041e07b20e3c0770356002c03b800501ba441481981c70b7614248e5829d061d13fe77884231a3501de00280772a71030e78b839d018501de002800b00ee0d6c3329105206616e432785010cfe13fc1fe82bd1e4a472c272815f044254b412182970c151bae4fe89f300e6285a280c6ad02a6140233fc0770cfe001414b82bd0dd6068421646eb88de3e347078deb24e2363a33fc00500160a5c81985bb032606b4284830e8c1b114c77b4501a3fa481203bc29700ed0a362e68fa529dd030e9e5919d1841025621981c080ef001473f8005001640cc03b84ff0a0216bc882828d012a547c8e28fe3070207743764095830a441430686650d5a030c060952d004e008c6a493cb012a3112306c381030a030a27fc5bb0b5e0b6c223428d8016001481985af00ee0a34219951f220a140430681b8851b002c002910509fe01dc81991c503420a3227fc6650d5a054c902802b01fe03f427f428d800a002c7928ecd1a4a01dc81983fd0a0244141b281ed1ed2472c272815f0cfe21c44e389a1051a278a33fd131136a090c84445018b7616bc0c28d511dc501de14b8501000a01dc336c1a11cfd140628081c10016001481985af2a3e441403b860d868e0d8a280c00500ee065475c4077852e01da18ac141028e364a03bc005001601dc32590330b7618a428682f480ef0014332925d030a0c548eb8f0700ed0c56002800b08de472c882850102be0cc41c183148a031404002800b08de06148e58f250cca1a64202859309ca054c18a90330b5e12440138025276d14060058005220a057433291cb030a3894202869906620e0ca37403ba07e4552005c03b0016066430644ff988a4f2a222c15f09c90d3620091cc807700ec16dc185216d00ee00282db0016067401d840509ca3c1c73f42db8076002c356840509ca2f1c34a92c923960b6c00287fb09fe13e4280867f0cda1bac1a687cf1ffe517422285e116360c0c3dc47cf80761014272800505b63c1c18a466d8cca3fe4430866d1b221f3a3fdc2db0a5d1a2e9cb848c8cdb3fe4aaa8fd885b700ec005800503c2072434a840509ae472c0c2829d10d500ee005803b033e472c01d80051f2e3ae201dc8851046199400580050d5a19b416d8861239600ec0e084f90a5d00ee0d083470892113438f85e30ff60d8c327803a8cdb061433690050d1519b6336800b068e1a2c27f84f911be193c325836291bf472c92e8665000a1ab4545803b80761a62345c8850a5d19b644288230cca002c00286ad1ff2536c37784ff0a0216e4766925d23960614336829d074a1a2c46f868d1c36395a46fc6990c76057c8f54885800a002c442819f238d22e603d8330910b2214005800503c21994377882309ae47bc1fe84e502be3c1c43548858cca001400581e10dde16bc29491cb030a0a7417a864b0d9a06843654861a9b61bbc27c91c49047002c0c290028f9f386c43047bd8f7a4c2c7318dda8f2f0e74246442fa47610ba005c185216e002a2c6c85b19b515b6210872c85b71054297400b830a472c14e800b05b6001429785111d71082e18d8731106d002e002800b250e14a40c291cb05b61ab414e8c6f097a163434a815f0d1a139440283dd0ada1bac1c18381041615960d88eb884f7159475e420b9d7202bc0da91ed04f6084c1058f5a8adb199435681eb23fe47f417f91a1091a0e542b68dea8b1b001416d8f6900164a1c25e85290b1a1bac1c080af030a472c14e800518de1ab43cb87cf23da3ae23e7c27b005a00a41098cb68f2f06148e5829d0cca001434c864f06c639fa2c6c665000a06148e5829d0dde07ac2d785bb02a613941fe95451cfd15b67528ebd1ca2351c7db8eac897b19946a884bd03564f3a005c00505b61e5c33281852396107414e87cf110a0e0c00586950d1a41bc6f58d0d1c1e0af442d871b0e6220dc6c784c3836639fa005c2db110a0e0c0f481e7000a06148e5829d0f2e3e3420e800b02b2139440283dd2176101469282431bd626fc6868e0f1b6a0262005c2db0f9e14544428381070607a40f386eb0cca00140c291cb053a1e5c92e86ad036e0d8c32786990ada163400584c310451cb66d38dfb1bea2ef46b4400b801615da2c6c587217a22342c689168adb00140c291cb053a3b3412182bd1f1a3ab4707856d1bd634346a3872d106d221600291cb0cca))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad210fc30d10f1071e2ea913682f317bc9f8416b86b605e2061c65121c902c62d188a08133033c04c40af819e48ca04fc36d1f35024e59784651625003e0498eb9001e027c0d280b10dee02bc69386850d1e06bc33d8f8d19fe31a47048bdb05b20b341348db3038e23aa058c09f1a4e19a46348442815f11bc04f81af083a027c342866908d60f5437b86ad17b60b3431d84b3095a05b4411409f9d72027c0ce8497001e030c1c486f709c61a3c007809f0352125c69386850cd213848c28f5f02d618e425784ad1a5a349405780b110ea0214123821f0dda246c1ac86e505ea14046c4842f1f9d087e31c82e1123e087c042416b892e1c7c1c486f71a4e1a14271868f0876003c04f81a911d60abc134816b0dd90abe3348fc30dee135405782af06860ae44b293cf2a450abe37688a7055e25f43dc443b9d72027c0d4838913721bda1c4c09f001e1bd40d4835f0711063613082e2813f125c04f800f0187386c753409f892e19a424f871f0b66113404f945d24a253242f184b50dee444c1b180c305c505ae91e9520813f3ae40c684970b66471438f84e3001e1a1437b843b013e12d492a9520813f003c04f843b031a1bdc34284e30d1e07fc0639197092e471438f841d0cd205ac37986e1095a1f3a0b5c18d0dee10ec007809f06b61a14271868f03fe01ec24b85b30e3e12c4259946d21823c740b5443b831a1bdc34284e30d1e003c04f81ff00d2125c22685b309c210ec38f866906c609a422482e90bc225f48d184871e2d11260078685031a1bdc24b871f06c609a4271868f013e07fc03d85b30cd212ac25884b31e2e229ca368d9102d50d261b6836913650636271800f013e07fc0639197092e11342d984e10876471438f841d0cd202b4848864b0bc60d84299868f0892104c9e5843129f23dfc3e7409f892e16cc270843b238a1c7c007809f03723ae433486850dee04040c68347069212cca91409f892e19a4007864b0bc611241af809f03710b8e717886305c639b224bceb909c2473424b443189c610c224bcc6908de003c271921503721a14334849f083a125c46f84af02da221224bc41d092e1bdc0078685093e05b41b182691109125e271800f242a0d7c37a838987125012218c04f2a4212bc5cd42698d5a138ca9084af114d003e00780938d263ae2007ceb9012606bc049928704d210c404981a9001e07b47af84b90d1e38246f48d7b097910c604981af012606a4134800f0d1e10c46f484b51a5a12c47af84bc886307a4a02434d9ad2359c6d342f59b7a361474e8ec51d5509a61a6809282d7399c6c48e2b057e4052049c827001e05ac21882f504d20694134868f104e10c40498e091f1a31a469386f70d0a13843348bdb092e0b641668bc11b6623ac25781c7895a071c0258ba6838f071c3de44318cd210c4134891710a910c636082690cd231a43558430922f189c6bb48558d56110a413c09304d211342d98eb90cf70ff493b868f0d0a2f6c16c82cd297a3fd4475409388de3ae4134800f08d619a434281a502da024a24dc6bb0c82126a049c6f70d5a452c02780f31f0a12bc488809288d71aac334844307ab48ec51642b38cde519a134ceb9131e057434789a904d201340e981d10396035c159866f23b21bcc06091c5004e4fac2708b9d07aa3a9c12388551b1211ac33d42b3931e09a406b89a903ee1bdca5e86c31106138415988271d4d19ee6df82cf8272359a159c43b018109a64c789a91a4e1a3c342800f056619ec02781cf025612ec2578127122218ec13491d90de6394c8e282cf19b23a9a134c6f7297a1b0c44184e125a60aec5ce821104d119ee4c789a9093e3a9c4428465122d0ace4c7849f03aa073415986f70cde1b9414d8363057a36248a48dbe85d34f2c4a0848509a90ace4c780ad0d86003c4c7815d0d1e26a40ea81cd1a4e1a14270867b110652f40fe82b3073621ec1748053095a20143b4863b1f9609a418183868737433497a84d48567138422691c508920e6c9e5932519864b041ea82b309a926a620080e508ed263e00781b892f707ac25a81f0922f341c6df8d89122e3502007c00f1d71245e5f1881a90d73aec8ea8f9090c7370c8a48d8e8fff45247bd41c590c63a3a007c00f038a0774a02416d81b642da007c193033219a4342819d10d61a3c074897b09c61384a028d2703b207847af816d095a433400743d19f7e36ea0b6c1d9068e07847e184d5122e0054042863b02da0f443ff838306060aa437b82692126345a3ffccc11e2e1ffc134497b833a138c34784e110d6501469381d903c203a42268917095a10740f08822922f3f0c26a8085073205b246fc6b1222105b6036816d02de0054017863b0422083413442b385660e1a165c26905964b4a435c49f10d64b1c46f48ef9a5a3dac7068da71ad23b1470148df88de10048e6841d110921ae237841d0802473424f886b03b222166838dbf1a823624993900b103521ae20e902d104521866948e0b1c0611747c148239a0e3ad46a08ba51d3d1f3e3e78eb51a82117474f400f9a8236246df8eb51d3e360400744bd9a823a9c74f845509791fee233930a8a0337746948d691bf638147018045006a050c22a85008f9f35046c4918b1a1233a46858d0107ca003a3a9cea30ea514067af8d291c0a38347c09162897b399c6a08d891d4e) (ReplayFast.packedGroup 6 0xa5c00780030b6218d42df923b038a1b1437b80a10442149428240a1801e068400780030c6a18dc0d98129020a0282094c16d0006003c0e284e1204a16e436286f70c5a12d437982cd009e06cc349923b0d1e2444094838506b631ac31a86330c4e14fc3168fcb0a8226dcab68c53063626ba166c04f024e078c4884221aa8a145a10fc37506f2266a050c4010b8211dc050945e838b31bc001c00f035a000a0c6c3e112e505561f08ec2817714ac7924003801e06d4001409b811e042a001c00f0342000c3478e0f02aa000c34a868f013602ec0f181c482ab055405d800f0366013c00186950d1e138c202846f01d234dc042859104c2489c6bd84411af60632109c39707be0f2a0c6ce3d0f390556001868f1c1e000c00781b30d1e1a5418a841d1bd604b638c8d0c8177003c0d0812c8137003c0d0866900061a3c344812d001e12d4257809b0d2a138c0aa85170d5602ec7804155809e19a435793ff047e5482096c00f00061a3c0aa409b825a026c001800f0a221a3c63984050b261a240c684b1096614cc7fc85fd16360844181937c831b3c9416d412da382000c344868f0cd2003c2888213000604b404d84050b26003c28881b503661a2434a868f0cd2063425584b10a663fe42fe88a90add063617491ef05c504b6001800f031a12d4334868f0d1204b428882da831b000c347800f093e06cc34a818c8137000c344868f0cd2003c288809b042712d409682da8137000c3478e0f00061a3c04d800f036a0684109409b801e14440d081b50366178400185870b221a2434a868f09c619a42028221009e12bc25a84b9010a0b34074812d0136526466b409b895e138c33480bb2a4210c445d809b0bfe087a096c4b5025908862c884e3080a088407488750109088602685e10b0e1a24110855f23de111c2e18413082e1a5469686890d1e0b8c25584b3173608344bf87ec85c73f8416dd4991d75088634a868f0aaa127c171412d825a1bc2001c00f035a000c1108e0e8597094412989bf1efa3882110c2cb08de138400782cb204a000c20e8221097212d40b6886a8597000c11084b51d7612e400781b309c2127c16d81b51dea363c0a080351f1a0b2c17a842d1d4a012c0fc930b0e9615fc1e642f59e063be427f83b703f20e543a587b325d90b6e75d841d0597363c0a08ead085a1d4a110c00f0342088215dc43d25e9088600182208427127c68682131b8509a63a5874d0e7240648ca811a8443003c0aac155036a3432109cdeb01e249f439d90192612216a0aace0f093e37ac5bf8dc28007003c0d682130d0a1a4c00786c509c613840d981b503423e3424b82210a56000c09384af025612e4475946d1ca6374c15d8ed90a2e107472b81551f1a35ec16d8e8d1eca0fbc01a87532616114c13442bb809e0e040f180e905960212001c497044214ac3698213001e06d47c681a103661a4c36284e309c2127c69681ef05fa145c20e82bb00063dac6b48e0b1b4e206c6b3874108ce1e6c2914003893e1a4c00781b3036a068411084970a561b140f782fd0a2e10741c183811a5a19a4001946d09aa18e41b182bd05c23d4c67c82f522921c646b242f58e323692001c00f0d8a084c0d981b503423e3424b82210d2634b429581ef05fa145c20e8685095a23ac1c086ad0cd20d8c78b82ad19c24efc17481f91d321d343a8901900063c3412392b3137d0aee7c682f51ad237746d58cf30576206a17ec381056a0d8a17acf8d1b7a37946818d8501da49f415dd00b25dd0a3e078927c8443125c3568213001e06d47c681a103661a1434986c509c619a411084af097202ec982919f1db226fc28b841d1cae279c14781558f9637ec6b48a0702860552147cd7b05f9088624b8213001e06d47c681b30d26138c270849f044212c43738e5713ce23bc7b2828f1ef60af48a4428f9a5a3d947bd83d11acd088624b8213001e06d47c681a103661a1434986c509c619a4270828f057651b417a89e7068a091c1e8835b04410d16696834d05fb21c423542f59a5a3e347cf82f48577125c00786c50d261a1410981b3036a068414786ad0cd212b437083631e2e229c9df87b8851f34b47c684e30cd2138476c8abd0de6145c8f78e571f763fd47bf88ef13ce09547bd8f65137e0a3a134c0491c8d08fea688a6c8427003c0d684970426003c0d984e10d0a1a4c334849f08de11dc8e084370866031c15d8abd047e0af41348f6f19463d0c3ff872c847f2af43428f41001e1ab40d081b30d261b1427184e107a20d8c11582b7047e0bf4a908d2d1e8615b47468f7b0afa359a15dc00f036611bc2198685086e3d0421584970d5a084c3498669025a1b942e388a9068a003c36283628427003c0d081b30d0a1a4c27084970a561ab4812846f08ee05b420e8437085610cc03480c703da25eca308127095e12e41c086e5074a23aca3685c71ca6374c1098d35005e0aec04382bd19ca218468e8d8102821c3c786871b0e6602ac41b8cea892f1f34007446b90e64c2a226c08b0e8d02860b691cd014211ba096c66f0d5a054c05dd1fd017604b2085c0d3021507460e88bb4815f050405740ffa1ce03fa224c14114f90dd61b983748877173c62e442f808a219a1eac249231d0e261ad88ca868719c4689430d82823582166c41329a50ad63128bae84ab095469542af8a52)) (q (ReplayFast.packedGroup 6 0x32ec6058887174123be0008cc7197e2f7c0048ba291b706d40008ccd07d200046668cc517ca00245d448cb800232945eb9283180922ee362822084c3098498048b9917e44ca454c14b0292305a453cc23027e2f9a450c049008e2fa223cc06f00d211e2187c30f14a20da457146cf8d9e39b22fbc9b506da2682188c5f70621227e1fa9024910b0f7c1f48cb290f7000c002487983ce3c02364c2530d91166652a8a610a3e29aa186c30d0b3121860008bdf181a4a0c66344b7896e413206dc0db1ec116666cf8599027e356a413c861104e3bec1f58ee690c703b45a4486187da2182224c4491d96218a094cf7f0252111c03e839e90d700d401b8d70825304a4223486390c6384a433c45708a634f2431c143028e35b2430c3e707de3baa42aceb1049a392a413c3e907e23ba2411c58707591ffe02480451a6515361b5854c8fdb3b6c2538dce8f9f390469c407980f601e22fac1451abd061e0c3931685e719842fa82f28f230dc43c88f1529350c0e1bb83032a091f2e2a48584830f061c4aa43b58c9a163c1da47b9894212a46e6479d99d637842118de48f370dc4a4d8f871f391e0e18d836d04620e3c3c1904085e708c41b682a306360bca182c64d06091e461b883908ea7061c4a189768e8f03449e044318cb6147421842858ba209b414244138cb60daca448413109516a61b585a88e5b489430480a30812543a38fc4650c051bee32d851d29f51bc613a836926791bb60a891fe8a9b0dc42a646e188fa1aa4152864922d51b063c981768d133b4476784a31b911a167a4836928825372228c451267919ee1b48bfe8c0f1144303465195362b1c312c31b26f518860398b3c8c2f0fbc37d45ff96e6085c85f8b6c8bef4ee418b44cfa7262b1a1bec37d1306105c267895e88bf173c22f441388fa104a2f0ce81092635fa16dc64105b5104e32484128ba7198c153882a8b87146c59545b383e20b940f645a58cb62b0a2d1ccf7084638ca165cfab059639aa2ccc30d1b3e35b22cbc001074e32121a4c34913360d9c4cc450b9292142a2c9d079189a22e423c457f84be088a182c3051be515f6335846a8aef381c743456fa60e009c97d456da7be00949b4455f8096011469745338cfa1a1c0a892dc81ef501c07b926285d70bac46d4501811e022c66e44ff89420f8c26e44e3a2fa1b5226aca0319aa286225ec5e328b912b620a846e892f1a0c33c863a88d7193c90e44418926389a21bc6410c7e190c54a425984b25492218c5eb1f6910b6193911b1c3a41f2215c5370c8a3d2a20bc64b2479104e152947c87a31aa456b43cdaace28521cac1730a150e161548327223619aca734379938627241d589c086eb19aca57409381262dda1a6cf8529210d160b98508852751cc09585fd1d9105fe57c836b16ed049e2009346814319a4050863502fe049c7e182930a4e144c1a6429382fe02841af83610526245c37a8344867724f44ad83ab12290a6e2898a8a824f000c4f0800301420a4c59f84e124ee000429f812705350a4e0bf86c505250a6e5b483ab161d0a4e050829718dd049e00a8545251e049c19d417f8142170431b853f0a82000c149896116ea2dbc5b4829b030641544f0836502fe0d621a6c87515150a4e050853f0a82000c59f8b7516de2da457c86410ba60a4c81b8182867728b494781af11fd0c5632e836f0546227a181cff3266d0bf60778fb2824f013c25784b9024e3c6a05dd53f2acd028614b80bb01420d7c14dc003167e19a45ba89e10c8214ac1c0829b0696299c8ec85e715a22dbc1b686b910823e2487e8a18817702840018af9167e0bf437a80bb266a2d7205dc9e108fe02ec324836115410bf60018b3f15f202845ba82938c821ae441c8f4913c2299c7c592b515a2041455040bb96561aa4295952d28ae02ec5338ad106ca2dbc13a8f8b04620a9c330859905250bd68919060856b05cc15a41058706041216dc6431525087e32e8620842309c4504417b975a296a0bbc3692a090416095920c8143000c050833306be0d6c37b8315069e27842938eba8143000c05086f7297a1b141a294c113c10286050866900060bf4355864b05b6120ca60851327fe1b2c857846f0b5e16d4a358875020a142c28c84b102c205dc0bd83a5005e2e6c10889bb0aee2dbc4f6821f1826212c79790ed152e3ab216dc00306c22ddc0018b5d00060bd457c8b0f16562a8450c836b05b50bf64f082fd090619a40b985271f5e4b5c5d58362814319a400183030d0a1bdca5e86c506be0d14a6080a121aa4ffc28c8161054227b44e5836b1e8a0cec7f988531fa629621a2c003167e000c1a28af916ba2864550836b2ace3fcc4298b2b05ea3f4a1a2caff16ca2894555847f068a1e44a2443458c92135c3ea849914e20e9cab2887b16f90c0e0018f6906060d6c889831593c22dd459f834b0c820c545ae8aa115a211fc2cb43158c8228945558add06363f4453843039ed2000c18194d90142435428c816113d627b479389ca86073da400182fd96ea2cfc5ae8af908fe0bd417e8b2b0b4a3caa17ec2f508fe2ccc92290e285eb2ddc28f8b2a85d30a9c1528a7884e7175c13942e3842e468a16dc5f70bba09c490d91271fe6185c84742cd8bb6230a0e2d327231a02e2094c4170181041624185048143120c20a8504801f17347d28ac08007) (ReplayFast.packedGroup 6 0x25a2a2c00117b1150e00088068267000409945418002468229fc00111d514c60008f3a8a1f00049ff450b80025482282c001229d137e00088ac8203000408042d780020b5a25ec00124e912ce000923c88f30004901446180023dd2223c0010965110600085c68783000431d43798bf211fc36d884f10963e243fa87e7267a4464276859b2792185ca324349872e0f2a1a3c40b112611943df87c708c10cee013802d083220ca11fc23f28950cde5628776860709443e5429b8bf20c0a130c5f90f35089e285883a83a3039c79940f58bde03d20e3c50f0979070632281c6835f18ac665416b8c9e05aa0d4c0a1114506960a4855a830700d468f41758b42167a0b6c66b17e504462ed878c81eb0da47c7406b866e37ba009c0e7080225aa004c4930f6d000607a80010142004c0378e25001100060098053009e0024000888500d604440d18cc7196a2fdc2208bde822301ac00083a7002616fc2d8844b030501ae009806d00d605b445c406b801206b4009806f00d644cc79b8c5680d7004c029804f00122dec0d58597121a2fc40d68637034e0444035806d0c5a1a442a581d520d614147ad41118026002400083a70c5a189c34d8175030628b40d481a30221060e027805316f60d1a0bac62d0c4e1a6c0b6c009035a069c088c637002601b42a2853f044a01ac02780011eb60b9c64a8bd511ae2fba009c01301eb0a5c62b401380260284004815d0c5a16e40d481ad03260694545818503fe074407a86f31962333a07ac62d0c6603d2009c00900020e9c2df85b1002606a40d6844b08dd004e00481a50026044400481ad00020e9c51892730a7e06a46638cd1197e2e8c5ef93bb0846124c582411193f2004a07ac1d3039e1da2009c009035a31a2004c29718ae0a5c63481b3036a06840048013014210040b681828027004c00083a70c5a16fc31a85b10c4e03d434c86c5034205d400083a70b7e16c407a80090c5a189c0098699022202840029545000214fc1a4852913aa273c1d589e882eb1434110411181ea18b431380130f9a1a6207ac0090222068407a41118a7e150413040f58026002434781110a82150c050953501ea05d20c1c62d0c66139492e81530ed105d60008c29198a30f45f28c0f1902093c3888288822300243478c6e8027068400480130802005605084448027002434a8b470d2615042a180a12a6a2c740da80132ad630ac0008039185233145f28c0f1752050468f401380121a4c6374009822200240cc80128013004c00491330c6e05d470c822720be233400a89ac82eb004c00481a1226605d445f8403237d05d600083a711fe28c426f4013801244cc0ba8b9f002631a20bac009226627e462b81830026002445481748307004c0d7886081eb55ac608401381ea315c0d980128223315c07ac00913f244ca009c009226627e42e040098012004c0cc81111931004e08881c1037a044407a80092512055c1698f85022a0f040758adb163a060c3488885114e004c6638c3919a22fdc65a84730e7e4aaa0e0c11112aa00220c1ccd30223002407a81b311b503d600480f503323264004819b01eb002407a8111037a0b4c7c288a702eb00046128cbf181a53f45d1411182ea03d400481b303061bd428988d112be0cb408887e8830703d400481b30c6e00041d385bf0b62111c31686350a7e189c4af83270222145c19d944b1222060c4ad417581ea05d431b85b10c4e1b3400492890c5a00041d385bf088e18d429f85410a8a145c19d895f28960c9c088926d12221f840c1c1e521fd05d60d9800881eb03d40c18c2481eb23fc0049289000200e429f80f502ea1a440c18cc7187233440a482510a9225649854183836200220bac0090362334a004c8cb184a221c46588bb00120de40ba81c1110e1a4428280091176232c443837902ea30bc1e08adb110a1a444a1417580020e9c2df85b1033a112c0ba86f508f2220c14d80150a620f042e48183194d14c666f8531199d05d65a380f502ea1a441b18001007215042a282bd065e0c9c936894d18560f044508adb110a1c2c3978001198e2f7c8f88bf691b7402462b48cb8012402445d81a118ad221e29f862d0c4e1a5c2a08887001122ee00490090b83245c000400980020e9c47f80091462170426fc8ef000214fc19d8ad901d6137c66345c1801221821a4c001074e16fc2d888ba80130d242e0819f001117060d083498692247a282c001074e16c42a2825f22110d2646d8001074e16fc31a85c10c6e16c4aa286c50a2e1bdc28285290dce0d644658363064e0d2246dc8db123d0d1e5fc890c82eb0d1c0ba490d800214fc48689370756252a4aac1af1931221e6ac90ac910b221400047e99222454c62b47e1914e22844aa80130c5a189c34b88ff000200e42a085431e1a221c3f0849f25ee4c2c6118be70fd2307a4afcf8512b7229c00083a7183655bc5cc87191805255661e824918a1002647f8001192a32445cc800917a9137e26f8bde9287004c00083a7193e2f546198bef1b3209445c3491f800232545ea92831805245e633957717a1221e47f80010072221a453ca91114d22a64548bcd1845221e5108887184523fe00083e707d232ea0bac35b02ea01b40358330868f18b431b8175068e41aa1bccbdd2529060e0c180010a7e0dac1bc4887800200e43858a212032))) (q (q (ReplayFast.packedGroup 6 0x2cd40bd8b37090204440c38b41268a00aa0c3c987280505ee07f89d300022bac99d863514b617e455f865d0dba212c3808a09127a2e144088b408223000457582ab0c9e274c0b8893d06b6296c99d8abf0cba03fc504877504622cf43398b350c6a17e436e884b0fce546207fc51901fe2cdc28f8b1e8177296c4e9800115d60d2c55f8fcd10961c040b8893d13124ddc05d40ff93a6296c2fc800115d64ddc49e8b85030e1d4c5a08abf0c6a0d6c32e82db218502ee16d86b680573d9c581400180562afc0008b430cba0a9c8bd8a5a8003274c0158abf167e1aa49bb80010af2282413890470f263e243fa8a5b02222c7c2f786f11676181ca634001941202ec59d817b15260004156863100562afc59f864f208e3fcc422837916821bd462f8a5b27da188205dc02b022100060158abf054e05ec549864f000202ec332869d06322f2c52d40bb82f62a4c3278579017603fc7ae847b166a00ac2c3858b16760d047928529272e1a2c1e9802926f90d060158abf0dea2d0431f905681ff15e459e8a5b167e00ac07f8abe817700ac55f8b3f14b602ec59e80ff8462159c404870701e902ee52d852b0cde2cfc2fe8f250cf61bd45a040018d5a2cfc0bd8a930c9e001443d854b0a7e12ac0008b3714b602ec07f868f1e4903fe2bc8b3f0bde05ec549864f000a152c59b802b157e1aa49bb8b3d088e12da05dcb3f14b617bc0158abf02f62a4c354937728da2cf407f823101760d0425b84e91cb102ee0158b3f0af6044459d402b967e05ec54982a913a600ac2bc80bb07060c9ca1d8569000902ee59f802b0af205ec5498c890dee2d0c504843b268a2c0a015c9d302f62a4c1548327079a0e0ca38802b0dea02ec5a043cd96862cfc2f59377171a20749588a08842310ec388417ba6ee0f345a1821102f62d02108c3cd16860dac4e99377167e084463e92251fe6214c3c7865b166a530459b8447881e2c7a1e6c9d3079a0a949bb8b41236620e47a4817714b50f3615286a926ee1bd47b48a5b163e2c0c0bb85fb04ea102c3c994010ffa2cf429b85fd167651fc08843898cd2143a170c1b305c10dd613a8c070c22185444c86c08223296c55f887d0c4102ee49c893b14b62fd459f40938126149c295851902220dd48be838916562cfc207836b0db22dd405d8aa1268a4274587438986d645f4a9e884b0fce3cbc1c48b3b0d6a21245b58b0b268a0f3454e43898712172c29b836b2a7a212c79787e722fa111c58f884916024d1454795671409111e1b5953d109e103c464950113e50e261b5953d10961c041c494ef06d654f42e58537109e2cb44648a68871318fc3228b4086eb14642958527012604445ae8b5906d654f4425870106ea2d7c1bcc63f29dd0dd6293809316ba0dac28c953d109e2c8c4258f2f06f21fd49a28fdd161104468be811116462d741b5953d109e212c797870106ea0de654d956714210dd65ae8b372a6e2d7c9a28b0908161c7a088c37506d645f4088837916562cfc23a86da86f345f49a286db109e212c3f38379163e21245804379a0c23cac27884eb141104468be837906d6044458f86b5165904461b5953d10a61e8c4258f2f109e1fd43b6840f0222259c5a0861714361c44918411186d61b640888a0886f30ccc595817f16ea103c36c8b3e86eb0ccc1ba8b2b02fe2a8405dc0bb14310dd68be8375151e27dc207836b04e217448bf4375854a0daca9e829b10963cbcab389f2861f17443b687f50c65024e2958093154a14642938b61165e29ac95a87950e0a41845a140938a561464293809315aa04ac5978b61064e0aa480b8a6b045a0c3c5bc861314390c3e906836505520c9c32786ab06ea111c907857916ee3e8450e409396c20de45bc8b4307122cbc20790610fd61f0c9a28b1316ee024c2f688cf061d0e265a1847f165e103c5528b430c920a9c1b382e70d522ddc50e85ed04e21c242e893950b5a17fa1bccb2f1686418446187ef0b3a3fcc7f5430f8c062db20e2ce7f22a63e5c6a681c51a2900b63b4802d294e2ad2016cb07161e0c3c3b4802d1102144c5848379160500b61738b070cb62c3c187878f109e1fd43b4939315120e245018b8b0af20aac1af878d1a8a199c26f848d005a0e84aad85748f1b209428985b711051da65878ae10ed20c3c583865b0f1e214c3d1884b1e5e213c3fa876d1406244c388437986f229323b4cb070cb60c3c3c7884f0fea2e2c50147118bd617441388c09102e225c1c786090722093c1f7814701310c3e369836f06e20c3c1af899d1fae28e2376cf2f0e022ff40bb402b85524474644904900551a6642287a310821db41408c61071d1536559854c8d133fe40f38f248c67225c10b80c28a9b153431946538cd6193c2cf83848c774334622463784da37ba31ac36f06e228f2319ca4306ce2922120c02d048118b65fa80450de116b629c85ac8b571f444274379aa5e17ac28e90b50b560de2313c51b1185185e424870510a254f22e4c6ab0bbe0c122e3d0351259170634487b90fd912de29c82751e15000600084b68b7f00043764533800214ca2dcc001144515f6000857c892f000424b437580020dd2235c00108d516c6000926281ef000407b44178002105a2d0c00111bd167e00092dc88870004221459b80023b1a2cbc0010ca5156e0008e368a97000464640978002) (ReplayFast.packedGroup 6 0x3a5400340318132005403d80832376383c0a3811f1a1a00c475d8057183a3ab438c842308e9015e707808b1a8e042c14c403180ae00c475c4057823e34348dd8e0f0132091c60e81e51d5a370c180930c806346ec707811f1a1a00540a380990632015c087803110f2370a087c0571cfe06cc6c7824700f6020c2388ead03060fbc74d8ebd05be16247bf4099a37a026475280150632091c03d808303ee047c68682c11a8e0b3c75683e1261a043c6e142cf810601ec12380151d4a026408f8d0d05824d1c6a342c1828e0a641f0826a823f19fc75c410f83c63c0204cceb9237a043c686841d1d4a012c00a8247028e033c08f8ead08663a6c1ef8895013237ac0cd951b055b472c133c0a11cfd047e06780331d4a012c1f080991bd64f047528d1908a613a2087c41d1d4a005421c843d1d5a3a6c8dd8e0f028e034c167804b07ce00e412393c0802b01fc03d80831cda23f412f82671ca23af48dd8e0f002a047c1568ead021e3a94160841d1d7210f474d83bb072e0ebc3d387b325760b3e9438d1885833ab4133811f04be38bc03d808300fe23f47288eb9048e067c6f582c1028206c46c742c181a600dc02486ff0e424c6c255410f9cda099c00a811f04be38bc01b807b010601fc47e8e51009246ec70782ad1d5a034c123930b00f601b4041813b029205046e18eb31b1e03cc485810e855b005404190251d71047e75e83ef07d63ab48e78e9a8063091c03d8083261a0b0404c40159cda46ec7078d0d019e097c717803700f6020c03f88fd1ca201241338ebd048e00c4759801507d60f9474d8ea50732099c12f80830d1a4c9200ac2471cda099c75e807b010601fc47e8e510092097c71780372376383c68680cf00623acc00a811f06ca3c3438587330e92406475c82ad1bd607640cd8dc3059e363a156cd0d011602a473f81b31b1e03bc41b922102c9047e2708e0e802b46ec7078d0d019e097c717803700f6020c03f88fd1ca201241338ebd048e00546e180311d660ab4270811e855b0fac1f28e9b1d4a0e6425c92da823f033c7288049261500c60a483f126150056123807b010601fc47e826704be38bc7288201006e46ec7078d0d1d1e00c46a380cf1d7a04ec17880151d664a9439f811f055a128c6f584e983be3aea00ac083002a39fa270c141099b363c13dcf931cfd00c60678e5100923af4044828b25861c943b09201046a0b9c178856104f6370c0188eb3029253fa16bc4af05ad131e2018d36896f46e470744b18cda37aa255d1711a8d026e0a0809a88eb4bd474d4447893e42f21e6d0bd1d490e9e540874a8737485c717437981a6032c7568bb71a8d0be6128824d1c5e394417c908c86030fb41f083e71d663a9474d84b121790bde6398149028e04ec0a08eb31cda370c6c790ff01e64e8418082f70c4612bc1e043478c4a0c6c82789e882f309b40bc4341814254ca182cffd0a0d0ba604780ed0e961d3439087390e861cbc688881b02ca005c8d586630dc10ab607882f1023109ae02280cf00664c2a0d7c2f117264b0a0d4d0730b3d061e22b80ae82f7176c84d9387050104460278f0481d34bd41cd84e1099902b600080ff022201ae33286f50c9602b43568f6902f61464295852900d63d442ef90af0aae0d840da8305074e43341db83c1004237c4150838328fe3fe42f3818701d2291c5748ae115e22bbc57c8af704da1a9c1e240e9852e11bc780890b01d202d401d8a4d14ce0d1c52a403b86d200ec0bb4187852e11bc50084d513e60da4742406b82f6000437a8f690c96199479c86f50a3214a429595390dea3da4332864b06c2061c0d4838328fe3fe42d7846f052e1b2c0da81a104d606bc26383ab0f3a2a6c508806b1d0109ae3548a15164e2c2c5a78b691e7a2d9a0d4c1a9159a2d645318b0b29463e2a0d4c1a9035f2a245019565149906a629b84c70baa2a6c1748a1116462984a6e8cc8830f291c5708a85140218dc57a417b80021bd47b486650c9640cc882952d1e4a11bc2d7836529be1b343658513052e05ec79c818715ea2a5c57083ab1d25061e3758187153e29ec0398a2e830f09c41398acd16ce0bcc531417ba06616bc33286ad0352155c83a8305035e165a088c00101fe192c37a8665138e3da40888361135a264ca3c827302f6277428c85df215e06a428989d713a2146c4ec417b84e23da44e6864b18fa09cc3ca89dd0e0a42bc424851313b1044637a8f69139a192c33285710c163d4428985af13ba34c44ec40ff8c961bd433280ff06be3cfc7b4860b1ea227644e685af1a62277207fc381105900060008aeb00562d0c05d89d3070205c41af86f5227902ee5a08b3f052e00ac5a1800115d6044407f836506fe2afca9380bb152503fe0158b4300022bac07f9523157e16f49d789d2822300ac5a18b41167e0a5c0008aeb26ee146408880ff157e274c157946306962cdc16d8b1f249a2cd207fca5b00022bac1b6952701fe39ba088c02b16860004575836506fe1b9c55f8e7f2a4e03fe1ad8a92817700ac5a1800115d6518c4e9402b81fe2d04504802b05b6296c2fc8371292e02ec32d8b3481ff274c015800115d6528455f8a9327262cfa015c0ff13a6296c2fc800115d64ddc49e864f055605c41ad933b2a9e18d455f826b141219743ba86dd0462213c4258b3d0eda3e243f386730d8e)) (q (ReplayFast.packedGroup 6 0x3ab475e8ea51b1a3b9438d40b582a61a0434681a90a1612bc2a040579a1a05840038eb303ee003463983fd016a370c0a9805701b7139405081b6816b03c40038eb307fa006400682f700be472c2228c3b1cda363c3ee811901320b9c728807725de1074a3583b7184e090203bc20b0e35017e00382671d65015e0ac93a121fe03cc7c28f71095e11aa018c31f06ce39b474782f90d2a3af2003c0071cfd00660678d0d001a032c4788d46800f02a4686863d1bd63ae40d98006802b47ec8b140079b1e03bc04580cf000e146426b800d05ee31c46368f7924e207e438c9281002a1254247874b0e9e177475287430fbe0f8c0b2816709ba09c4152840d094a05d49174007801a001c24f8ebb0946370c9d084a11d4a135c00c8d0d002a00c200ccebb001a0bdc003849f09423a9400c81f90e9a1cbc2518dc32742363c26b820f1bd64b2ca8d82bb1d71006600680d301963ab42b78d46800f00340038ea507c6069406780cb1a1a46146a340079d7212c42618d8f09ae03bc00a8d0d000e017c06984d91d5a473ca8d400789ae130c00a8d0d1b1e03bc0d28f7900ca546c00392f4802b363c077800d05ee033c38c8f79083a4bd4a8d400da376383c0068d47016a370c00a8eb300ae343406780771d5a00646f581df1d723aec25180db183a10cc74d83e90349036e00a8eb3016a370c0068d47003237ac0ef8ebb094646ec70780571a1a033c0878ea4803300346a380771d5a46ec70780571a1a006480c80151d6602d46e1885b083a307475284a716fd01de02b80192032005475980b51b8646ec70780771bd636343e4849f094e0f3203bc0151d660fb48dd8e0f00ae343406780b51b8600346a381df1d76128c0d240198032015e00692871a8d00668dd8e0f1a1a033c3a680b52702370a00ac0b51b8600346a3801500ae3ab45db815902be363c736807700323a3c06d881b03d23a942548eba80ef46ec70787390e9639fc03b80cf0152343203bc0b51b8646ec9c08e0e80af46ec70780b51b8604ec06980771b1e015c05a8dc300ee363c8dd8e0f01a600346a3812d03ba3a3c1c68e6d02be045c75d813b09523a940fc83f7074d04b608b8ebb016a370c03b8d8f2376383c0698deb24e24a8c43792eb1d4a127c1fb8445063639b208bc0b51b8646ec70780d30276011c0068d47002a077c0f483011bd63a3c9c0838d25461d4473682e705e21a547288ebd08e60e6a03bd1bb1c1e034c05a8dc3027600346a38c7300ee3aec0ef81e91d1e0e34736886503f21d3480c85651b1901de08b80771bd5045e0ac91bb1c1e02d46e1813b022e34345bf8719093e108c61d8e9a822f02d46e1800d1a8e46ec707801501aa3d8c40283fd1d4a3a6c254932f23b60a3a05ac0b5099902f625081a4816b46ec7078107016a034c0678ead1a1a473c05e951b000102f68dd8e0f002a054c1bc40b5816a46ec707814103f102d68dd8e0f0282041c0068d4703ca3aec0eb8deb0e9a1d3c39787df259602d4759951b1d7213fc75292f5083a10f409640b5801a351c0eb91bb1c1e406400a8153176e3ab473f80a109ca0ff46c680a9836a3ae2006c00d0061026e05e8522801b09ec8dd8e0f1b1e050425f8d8f2376383c0a080cb001a40848b1400da376383c6c78141019607e400685fb1b1e46ec70792cb02820584a0b81171b8603bc04780b518da1d2c3a68743203205940b384e708fe026c1b281f10a32055c68c8ead258e546c8e78f2b1a1a1fac42d94eb0151055e262852d217a1a24766951a813746ec0478d8f01de1d2c3a18167081e00340b282750e9a40642fd81171b86383c6388c6d1d1e079c75d809b08ba3ab47528eb9113e343442d80a90bba3e5490d41179b1e46ec7078161019602d4636811703d60d940ab874b0e720ba403d41579b1e46ec70781412985047e0af907909c900368dd8e0f001a370c09d83c6801b09ec00691bb1c1e10fc39287311b1e0504a0b82bd023e3c040a892e6823f46ec707843f1b1e05043928731282e0af4006801506120b9473682891c5e3df46138f52821f0f8c0d2409985de01ea006d1bb1c1e023c21f800d1ca2026471787250ec2092410082350cc209ec39187450e4a1cc48dd8e0f18e231b46c7814101de4b2ca0b828902ca059c23f882906ce4f9a04cd1bb1c1e10fc39187450e4a1cc404782170132363c0a080ef2596505c0b282a50c920c6c1b3838f0ef60b0a04cc09905b239fa04cc2e71f0a370c1778e6d02ae2f3a006ce512376383c21f87250ec21cf44588e2f00f6370c08f8099001a03bc1198d8f021e1b3a08fd1bb1c1e10fc392873d00f6370c3b088b11c5e05040a38d8f1cda043e16a8f84813346ec707843f0e461d1404787250ec239444588e2f02ce059439e807b1b8640643988161016a02641b281f10a323c041c68e7f066a0b447c28d8f2596505c23f86491d720b0c0da87791a1a1f947b3885a813346ec707843f0e4a1cf403d8dc30ec239444588e2f1d1e0264367833d0406081473f91bb1c1e10fc39187452032023c0b28eb9067206d43c98d0d0eda216ca8680a88133054417d87f71cfd01ee09d916680af1f747394015802a00c66f5863d1cfd00561568031083a00541238eb3029646ec70780571a1a001c75c4057a3761c647074007883a10e421e81b11d5a3a6ca8d8d8f01a6) (ReplayFast.packedGroup 6 0x50743b585810b060c843f987d50efa2efc79482c509260084063896d0211008620e85470006071465486f680070d8c28a8021040e000c8e542079d5e3d5c71c4021845600820e2c547000e07147ab826504c638d476e8549205212620b1c2f91625042613882a50432175c23f86470e1e1bfc38d87150602042417782870ed61d9c3f9877d07a23d24161833f2436058c17695650472153c10383a90df108e62b1823885df0bbc055430184e20a9410c85d70c8e22743bf816301550bbe045841105dd0be62a382f9107a2a9450e82f715f90be65898001143a0eac2ea840d154a191c2a38b89043224b445a88b71002200c0b080a30f8a1dbc3c08425272245d4539835f23d208a42d18ad5255a105a17bc2711bdd0bbe23f8271054a0cfc3ca870509e507d60fa81ef01ae0302174ce6f0dce39ea171c02d16250b860008b6d116a2c4a16fc67708d50456230811485b30c3c42742d78d66036a05dc35f01750b3e1ad821080eb193c15580752a9d007e2f5801e858300ec3b9861f1e3d0aee24b83f90d0615ac2609086855b0fb41f88ef2854f0a9c19c416588c2516a00dc01b02c903e600d80f8847f006c11f429f80360cea009c01b00250a7600d8876844f006c113429980362eea144c01b0a8909ee00d88dc84cf006c447424180362eaa11ac01b173908ce00d95488303006c0c0421180362e3a107c01b1591082e00d8a5c840b006c33a4203803626920b5c01b02d5080600d898883ff006c4c241fb803625f20f5c01b12f107a600d896a83cf006c4ab41dd8036253a0dfc01b129106ce00d88d4835f006c4a24111803624fa07ec01b1fc902ee00d8934810b006c49340758036246a037c01b074501b600d890880d3006c40c405380362052028c01b1201013e00d8832805f006c017404d80360212021c5eb01f900c62f1812c80430a7c715401b803601a40378476803b199c2ba401b8062006c35986f7003a0084015c5290151008600e8519003624ac4a989610b9a230c000401b92d2258400e86f512de192c495801b08ca245428a85e3110623ec0968890803725bc28c88751256008436286c306be23ec448812d00350086868801b922a01a400d806d053e02cc0298051009a013c7ee881d1b7a34fc7248d031e260324044953d035e0d9447680751b09007e958881d1715007605d8869017606cc499802b022206fc47b88570086007400d801f004222945fa892e837f0074026838102e244bc0fd411190ae010c08888a5126202844738bf511ed02ee01581b3037e254c054909912ba14e44b49477055e02ec48a88fb0c821764809883929ba22aa0dfc02b036606fc28d89690152251c08888ab12c202842e688e706ea23ea0dfc1b312d202ec5578960805706cc0df896903ba25bc864802a83bb25bc0d981bf12d224ac0ee861912a107760df81b3125625a428f805300a2013c0888fbd0d1e19a434993611f8611ec31c84590626197432c88e8837f06cc4b481bf036602ea0dfc92b12de254c96b89471f5a212c3808fc7122a51d443a41b383661bd44b741b3925606fc034806d053e06ca0dfc5210a3e251c96b89528367014c026818383063a820d4c6f5035221eca9c41a98cca1bd489041839a861154754417586ce48820b3cff10d71059632789710781057e17082dc8103020408c41578aa60f02096c5eb0ba209c49588c09103a1cb207cc64f215619d41ad832526761ac4329832706b63cb4358857d01f2446c33583250c9e0ac48558b450b6e09e42cf865506260e744118bea823306ec0df80dd03fd045e32b86ca81ff17ac1b58211246102a608b89e501fe27842f580a9138e264c138843b181217449589225139a028c40e84090a2a178c7cc4117815a03fe4f180a9138e21cc43889a117ea2782054c001015203fc08c811713c102a600089e513c2043c1af864b21a2273409680a90fd61fd47ee89d0825b21d44f289e1021e2e144ec800106be192c86889cd0862275c3348989126a26b415893931369046608c810f13c90466332899306b626b44f180010c821a8c89f883f0efa04644da82a3063645d4463821713ba42fc32689df0a7219848a293f5283e236423d89d706ca27642d08ed88233278c4c98001227e20e43f288410eda0d6c4d6837f13c204640b0817d13b24fa44e8411985620d644d085b7084e4e24423857905c6277208bc10f13ca278c000864129de20e43f28117281e44ec28c8118822f278c32094ef0b9a26d408b83651342549c4d682ab132609b434c4117936a1904a7788390fca21047c48875022e277c8ec8519023243e45d889ad0bee0d1c4d0411982c205f488c89d8822f26d42fb89a12846264a087c6d301b71bdc05ac297000d02a60b0817d27aa276203bc0fb21b9017e2aa888d0b71015e079813126ce0b5a018c06900da0a74003401981420612006c0492149001e75c84b71cfe001c31e8dea800f39fc054827b00ae34340458161000e3acc00682f71b1e03bc05a8dc30032017c1ee84011d5a3634986871b0e2e1cf43a181190062059202fc0071d66017c22240199cda363c6868019016a370c02b807725de10740b08d8d1d5a043c0038eb300be313427240778e3601dc39e807a816b363c02b8161000e3acc0fb800d18e6054c05a8e6d01b6043e00c8161000e3acc200840507ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2c64980f307da0fc46478c9d03ba3152079c2e70a7a14e402b8c43046e14dc02f80f30eca1f8c3ae8bd3006a01dc64381510092015438680c70532048e2c28c9c81e7017c02b8c4305ce14f429c853701e63e148ef82bd186209248c9407780be015c621807717a603cc091824923be30c203bc00b19260fa402f82fb1906015c62182e700aa14f429c8493017e1ebc3d8875d0e6e08ec1458c55177203649b2807680bf015c621800b19260b9c29e853918ea092c11b875f0eaa017c5e98145190e05261f480be828b31d402b8c4304960b9c29e8539046e1d7c3ac805f17a6050461891250016324c3b287e30242353c64e41418a7a14dc15f821c80bf002c6498c7505ce14f429c80571886092c11b87650fc6048464e8b830246321c7c28c410cd6017a091c2e70a7a14e402b8c43046e1c54024800b1926015401c83e90dfe325c0d381b11832033c5cb41218a7214dc12983f10b09015e17f8c75060e002c64982e700aa14e429b8057193a094c1f885850fc61e2c19182bd1f0a2f4c15f8831186102fe29d853709260ec202bcc55024204ac09181dd191e015c2608c8b017e0334068814080af002c64981210246077464783ed093e015c12d830919060bfc63a830b060e2e0c29e853b0a7214dc16f83c11f0a154c5e98c31057e08743ab87b30796322c1c688f501c63062090c05705fe31d4185830705ce01545c1853d0a6e04841e0846b0aa63e146188bd3057e08743ac8787064504861858307170618a409080bf19160fe4444412186162e0c0908c8f01a6033460c8bb90396156a090c0c704b6100c4ba84c71832048406780cb02832e5c8c28bb8817f002c64983e30096015c17f8c7500aa14f429b80bf190e3a0c6208c311f0a00dc5e9870b057e348205fc00b19260f8c02582e700aa14ec29b8039253a019c3c487b10762124c191898117a5015e17f8c75049e30c405f8b8318aa3a0c643862900ba0c2c183800b0d360aec645820904b620c4112814d0b1e14ec29b81dd1ad601346478bb901be11545cb842308d9002e02b800b0282310c17f8c75224a02fc129824f0c5232746188f7d04123a0c2a888231f890506005824b049a31d409bc6951939002e005814118320b9c29e8539026e310c11b87150e96054c02a805b191e050e20084e480170504173853d0a7204dc62182370eca1ea402b853b093e12d409584b91936322c97683cf191e11745dc9185001606da0a0c2e70a7a14e409b8c43046e1d943d4853b0282127c25a812b0972326c64592ed079e323c22e8fe317710506173853d0a7204dc62182370ebe012402b8bd3006a14ec61f8c0101de1bf4043808f23ee2ee209bc1371832050461f8c0102a614ec29c8c5501c6095c402827b14de322c64781551771050609b8c1900ae2f4c01a80550a7614e424f812b0972322c0258141190e0f7c1e587b30dfe031ca37414187fa315409ec25700d904ee25c8c8b0096015403083e5262904de1848c8305fe03ee1c68c7481bb034c6478c5504ae09ea05fcb830496094c1278c43193a30c4183830b02ad01de8cc8c0080c314ec29c849f0972322c1f283ca80af015c03081c51831015e02b8c7502a62e0c123824b04a6093c6218c9d18620c2c7c284050b720134257818480c33e1402b8c7505ce14f429c80610e2a08dc621830900c70e34641406180ae31040a980550e96315412e827b191e016e06981f880af0bec17f91731f09015629e853900c2015460c8141028e04ec5e98c7517da015c17382ff1f0a310c8c8820680af015460c813b17da05045e9814718ea052464981371706015a02ac0fb00aa01645f68139031e2f4a02cc1c300ed015607d805b00c614ec600805518ea052c0a1813d19262f4c5f68c3721fe407c64d81cb093e12e45dc8c8b002b117400a4055980207145e9813917da051464980ef00b20154030853d0a7608ac5cb80dd058a202c38a86f9011e2ee40e58163017e310a162c695193a018c03085390a6e1612115cc01038a2f4c0a28c930d2a3274077805900aa018c030853d0a7614e429b808b0dfa20342c242078a7a14dc11540fb81f6324c0a2820684570af416a822a81f703ec5f68139040d0b0e045828783462e5a11cc18f180108ae10e8c3081f70b9c02d80610a7a14e407d81c3039a072c6008c831772023c1158c43046e1ca4961422b85fe31d40a1820797a607160d38c9681f70b9c02c805500c214f429d8539040e2ee40e280eb01f603cc6008bd3011e050c37e8c750ebe0bfc11b8c42838b0b9c0318061026e2e0c29e853b0a72492c8f98f71093e12bc645846b07961eec3ae82370389081e0318061026e2e0c29d853901ae2fec92591f31ee2127c2578c8b08d60f2c3dd875d017e071662182ff18ea3e140a18bd2817f14f429c823705ce02fc0118f7682c70bfc8fc8b308213455c10e402181e22bb200cc36b04e252c2001c0db0006058c6578afc80072a940b18b770b960b5c0108a270d56178c28a800300320c6418d82bf13fe192c368866b052e27d46c491790886503200cc2a5179627d2001c16300020b5c0108a27054a2ddc2e583330a8e2a9c08482c50006153c00c87f882131de400ccf49256a27d2001c4930a2a081c2f186d10032000a010c2a502c600045bb85cb066611fc2a38aa7083a086446095651026) (ReplayFast.packedGroup 6 0x1b622a83c880bb00245f6929105ce093c1258c31117a310a00bc00b18321ec439b87af0eb600245f6805d019e034c62a8b97191e004c00b8c75057a325c0a084390ada30c2032c00917da206c24f929105ce1cdc023805500ce31540328c83023a300441b82bd063a047c63a406581b200245f6929105ce03b417582f118ea310c47c908d193a09446184011801630643d8873700122fb40088bd301da124c0864063894e084a02cc0cf00af065c5cb401180721e9c0088c01006f066c64b401180122fb4023853d0a7603c437c8087011e022c5dc8b9701aa0302005c7a7007200dc0058c93092600445e9400b8016038c62a400b80ae323c0ae87af0eba01643d387b3007200245f6806119164cbc64d800b28dd01863d887af00122fb402380550a7214dc1fb8805048e019c0668bb918aa35ac5e18c9c80af05743d7875d00b21e9c3d9876300122fb429c853701ca10040268e25048e127c2c28213193a322c14e8d3700ad01660048bed0a720fa41f383eb07be324c6478c9d1916057407284c7053a015e5c0803f988631d41ea8c30806f1ec439b800917da00dc8d58bd2806f1e9c01c801180122fb4023853d0a76068c0c78b971802022c07886f8801700245f680470a7a14ec0e481d318022ee4078803e8013002c5e981c50011002e005800900b230040a78037190e00e429e853b01de015c0e58bb9008a023c37c86fd0f4e1c8c0a48c93002238940a183f7191e4c6c6454011806e321c29d80390016002402c8c0101de015c0e58bb9008a14f404786f90f4e052464980110f5214e424f84b90426322a02bc00b0012016460080ef006e321c02a8539229a127c02b87b50426322c25c8c93092647240a440578016002402c8c0101de00dc64380390a7a14ec3aa8149192612e4645804b192e1bf404581ab172d005642f8c54801302a40058009180207640ed8c831936015c5e9901f002a127c0328c8a80af02a40048c0103ae2ee401b8c8700ae324c1f48c1900aa02fc3aa874d2985002601b8c8700ae324c1f48c1900122f4c24980bf23864b2a004c037190e015c64983e90152002c02a8539203e127c0048bb903c6320c03080158016407c60c8b831f0a193c25e82c901f50026005901f093e002464d8037190e015c64983e9183200e402a8b830a7a14ec29b804501963e1415e864f002a322c26484c1097a16e41648c3118ea093c0844009806e321c02b8c9307d202a460c800b00aa14e40f28bb900122f4c80f849f098a018626e8c8b0fb61ecc1a440578152306401b8c870072002c02a815300c61eb46008057193607945dc80450196023c030405782a6002c0318c19006e321c02b80550a7614e41ef8143191e016c22992930e95018e60c8037190e00e45c1853b0a7214dc24f84b5095e12ec25c8c9b1916012c1ef83490f6a1eec3d987550ec61d2c1d7806518023284031868f17a632747c283030b7230c2032c037190e0f7c29c83490f4a1fc40548c1903ae07645dc8c8308ba026a031c41d00aa14f429d80ef0dfa530c0fc80a5177245c45cb405796ae322a01bc03718a900fe04786f8806f00dc64b843303a100de02b8037007e127c60c8c8f19260fb40698c93034a306201fc06317720114005901f17a600d402b8c19191e00dc64983ed01a600fc63a805523ca01549ab870f193a093c1258c311d06310a031c065172e015c60c803f18ea0244459806280cb002c80f8057191e028c0328bb900da04d40db406da03e269a032cc190016407c5e980af08aa017a030c53d0a7604c407586f9283500de02b8c19007e31d4647800b1706054c1fe8037193a09946b580fd1772037c5cb806108f204c2030c53b093e12d425c8c9b191636a439592ec806f054c069800b00aa14f429d825307de00dc618825d009a35cc06f8bb9172e011401991e1011204ec37c80eb026100de129800b006e04ec7e0901f18022f4c053814080af00fc63a800b0a7214dc02b8c9307fa099c036813d193a1b2412e8c4318620184875901f039a072c5e98c8317720afc14591ac80c300dc29c853700c204ec5e187ba80af038c0a7803f18ea323c02a83ed00ae33b40268c43048e099412e8049193a30c409080370fc61d8c033886d019a2e5c5568bb880af0fb40a7800b0a7614e41ff83f3193a322c090880b0f660f2c9b1849f146a326a01fcc8f00162e0c29d853902a2098c02b8299007e38fc64e83fd1916019460c80591802150c0aa81cb17710196131803f07ba002c29e853b0a7214dc0328bd3203e127c7c283cb057a0b543da8c310eb2094410e4065991e034c0258263007e0f7402a853b0a7200d40328b9700ee2ee422a83c90f661bfc12880bd852a30c203bd1851926323c06981e5017a326a032c107191e07dc05180651772269c0fb815100163c440db406588aa02ba02bcc8f00aa038c06c80df18322ee45cb806519260fb402b826a80cb022402a853b0a72042c64d92c9096a30040aa805fa17a322a02bc06501be2e5c06c8bb90112038c60c80c702a2323c005805717a6061c64d90a717060af4327813303b649c4600405780162e0c29d8539203e127c7c2864f059212f464583cb0e564afa005c05500ae310c02f815105f6320c03b8c870016091c1268c9d18aa03f407180d901be30645dc8b97051630b2005c05f02a2)) (q (ReplayFast.packedGroup 6 0x192c8688b0a81974e4c54e40c9821e0d7c05a86c50d862bd421d812d1615031e13892b50bde0c3c3c940bf863605d205ec5df014e4bd441140b984321db44238a46815f17c432c8fb50001029e2c3857525821c0a052c17118fd026e1b58272813317ac42788530fea1e8ca4f94311715025621d803100590246aa7838a811f0dac39a4071a36205cca7b404f80e2060a011c02900460404027407190ce01c2045c1bb069a06f2044c5ed293d021e3e78e6e80f7439c10a40778c9e0b1c1e0405983320162036c69126b901061558fd50c9e1ac41a9835723d2083c2e280410dd20f02033c1710151019613c802e80c70cbc08988ae80c31b9c29a8c7680bf18ec1df405d9aca379c2498de080b7056c5e740598336504a02bc1f1015101561ed840680a306fc26f404d84ea0b048aa404786c654e2020c4f5009d00fe9948d38807312241d240378d52174a01ac66901d1005610d8014804f0f8c15640178cd610b200ad2870251004e330878280230144144400b83720b4c0de400980122fb40088bd301da004c649805907ae1cec29d853d00122fb40088bd301da005c02386fd0016321c01a83fb239e2e5c0448c97177210cc9a34013802200d40138013177200540058c87012a049a013c00b190e00d45e48433192d004e29d853d00122fb40088bd301da005c0238015172e022437e873b0e461be401b8c8b006a0154013881b252202e41e182e7085e08bc621908d1862093c62a801318e9009e0048bed00222f4c0768017008e00540138b96806f002c64380390069009e064808900bd00560058c87006a4c4c0138035001649bc64340118016321c01a83fb002a05640088b97086a038495e804c802300dc0058c87006a004464e83e5191600e69a48c968023004400a4037806e1c5462a801502b2002c643803507f600245f685390026039c13d8ced04ba00fa01bc037002a005c0048bed008e015429c853710161bfc0678c1918aa099c0914037802a056401a824704f6315200ac0350016321c0048bed1926016464b934919160f8c00a81a70f5230643a0828f00b900d601b8017806a00cc00b8bd2806f323c0318c1901a6002c643800917da015429d8039193600dc5e980ed03f21d2c3d987390c1a015c93e4037806e010201cc05b0082077c0318c190072324c64b8ca109f231dc641869301f5016e0208c8f00122fb45dc803717a603b40308089172e067c64b40419802016c0458b9700ce1cbc3a28063183200245f68c8f0016321c01c8c9307fa169c308861d192e10f40d892f517a6322c96580410932019425487d30fca3d24276844502d231d41c6944080cf018c60c800917da03c464780d30072324c0058c87008e015439d927d00f6127c85e8ca119161a4c1f08c75063e1c2a02dc00917da03c4023853d0a761bf43a680631832323c02a805a80c7002c643803919260ff4647800917da011c02a853d0a7605740318c0101e2019c5cb803301a2022c37e86f90e2e01b45dc80d7009a091c38583e125de4d3c645406d80122fb4078806080cf06ac64b40638016321c01c8c9307fa018c24f8e2480c700245f6818f17a603b401a80470a7a14ec40d873b0dfa06445cb808922d22ee2020c53b0a72063201cc0391832323c0208bd300122fb403180f10471018e6478039183201045e9805900c6063c1618c0080c700245f680470a7a14ec1eb873b0dfa00cc1434061819a002c643800917da011c02a853d0a761bf402f873b08aa046c02bc447191501060058c8700122fb402b804080bf14f429d8a0a8083010464d800917da03b401a80470a7a14ec40d873b0dfa325c0d58b970112022c5dc8c4918010106004804117d900e664780d300722f4c0048bed00aa07e43a58739103601660058c8700122fb402bc49f094e017a01ccc8f01a60fb40058c8700122fb402a81f90e961ecc00a8c8b25ea107485e849f25d609a402b8c00802b14ec29c84a70795002e29d85370016005464983e902920ebc5e98059002a324c0058c9702922f4c0048bed0a72066c60080f100c200e46454061a556476c031403980160054649853b0a6e0fa41d7841d07ea11c40738c54802b00e4647800b0a7614dc00a841d075e0fac64e88c518a9005601c8015191d00e6005803900122fb402380550a7614e429b83e7075e108c64b8b9700c231d40d58c1901a632843478c9d04a6040a032c00917da034c24f92ea80c314ec29b800b07ce0ebc2118b97192e01840d58c1880c304dc069853b0a6e002c1f383af08462e5c01c800917da011c02a85390206094405e8c5480bb066c6004059991e108c00bcb970362325a008c68f1941002e62a800b07d632741f388c5191d002e0058c190f4e1ce40048bed0022324c00b8bd302b2017406980dd00b231546478c431802004c04c8c7480bb31540048bed008e01543d8803900ce091c0088c93002e2f4c0ac800b18321e9c39c87b30eaa09ec647805d177203646b98805080a322c64e932f146e094464d8c4318624d648468c0105ce01ea02ec0111926005c5e981590f561c6c3d387b300720174645806101be2adc5cb405d8a7614e4036401780721ec40058c190022324c3d387390f6600245f6804700aa14f429d853901da1be400b806700ca2ee462a8089172e037c02e8c75002607a464783f71916) (ReplayFast.packedGroup 6 0x10ec558821f15d101ae1b085dd081a1a9c5bb8b5515aa01ac57e8271208e00243c987fd0bda2cba035c66916ee08040b093d50fd61f0c0328b6d05c218041d5827c80cb177c0b5401f803e01945448ae106c22c3c0358ab5208e3fcc42993a700e101ae138911b064e085c0d4889716261d9c1b585eb0dad01960098b07003e2a240338200803f004c583801f161e02b45899393156a00b61a580a8803f00b4570864908fe1a9c586806516162c3c03582170e0615e400f8071815a2c4a035d4e10a7209c4152906305020c643b581a9105619645894065805a2b842a388131a8a2c3a016cae1057a00b405680c9163200cc58a402daaca293c15e80ad272a0dac001401d8cce0f4c05340138002007405680130086127c0358071005a178c032406b893e005c03582e300fe28445ae803b14c101fe6ce84310fd628642e38b6880d7005c65785a915ea2bc45008af920a202e44274043802e2d840018b6c802702b400e80010c96127c2ef80b50086019400990d1195e4fec0358b77143a031c57e406b8002127c00b86ab0b522bc45008af900d641442e885eb0cd601fc42787f5018643041118c790781019624f8aa500e200b428a8caf0105004e00085df0c96127c00b82e329c603243cb80650146025457e84b30025025600b8431012a105c57840a3802e2ddc5ae8b6f136202ba009c09516e629ac0098ad4812b005c21884ce80e3005c5508a9b08622a92032c649093e005c80d86a9054a16a450e8b7304e214e432f871316ee1744032406b95fa2a1457c93931561010e00b85c90cf2424a00ec0ad003a010c24f806a80cb28743b687f5112e0194a95406ba68a0b8c00b8b61000201ac42487eb0fea3f7459740658af2161c032860480d7005c658401d8086127c9a282e306c2000400b865b0862284421d8af1055601ac66f954f014a528453085bd158e556c00e8261278e08c45ad406b893e4d141718001008610c400b8a1108762bc415585eb0cb60d8436a884f1f12019c88a835723d20d942de80f914c22b1caad801d28464f1c5ad4043893e4d141718001002e2d745bb851d0cb62ddc00b8b5d295202a41b2945102fd005e05494c10a26005c369917d008601ac9a2807123620b8c28c85af0b6a0dac1ca86db0c5e213c04a8a19141e281426a922308be285a04ac51300d602a4a6080170da64d14171804300320252035c513015253040218001002e01ac5028095812a2caa035c06b13ee104c507406b86d602545508f3116a1010e05494c10f1a005c5748a0115de2be4290865b0ba2138c021884f08c62a5c3b681c701460a14523401781521e34035878d15fa2cbc05485132982287405f8017154a2ddc0658b6d215e1a7c063c0c714d5032eab28a6a802f144c054836100e221fc1548016817f287456a90470f262ddc3fa80bf154a4d147ee82e2817f02fc56a40c98cce02f2041ca8513ee04b4550407f8cd6020c03f859106521a741a084e481633bf43738ede813713ec12040918dea199479a403788fa191401b408d96ee286404d8b6880cb17a45b94049856e01941ac403b811a007404880490c36032405a826d06e2043c36286c301621e4c19c803a8163032413685eb0d4a1db43fa94c7050a527c20480a308c6532a024c3710bd61ddc130884f00921db414180c906e217442f58777048a1e44417884f0b0616040a3876d0fea0a143a3949e81230234064843b003a043c01dc35f15d1007604680c904da14dc2f5810f0c96032ca4f801d0076024421d85d10bd62aec1ae9393274e2a3c42782ab17c20e245914091811a192c06490d1160101661059453040100ee01d83710122214c3d18058812317ac91c85a50f1d01665c585790da603241b885eb0ede1c1c7f99391101e0a4411680ff278a2ba454785bd055602441a8403b8c96136c1b885370ba217ac19b8ac5109e2134425885304c23c843e1876d0faa3cbc3d1804901624e4407f821715ee2a7c155826f05ba0c641c981f721a21e3402c802d16b60704000401d811a007401d40b18c9602c4868802c8077032426d8b28803b1b4c04680cb171616042bc85eb293e192c0648371019e00ec427884b01a21db47c487e7082e0ac406682050a0a4e44407847b06ae08b40b0801d09de13041c28a8c80771b4c32583710bd61e3ca9e861b019a2ba4604843b1e4600ea067c0cb011a03241b880cf01a21e3c32d8b2081a317aca4f80c906e2213c42588530eda3e2479787a327220a4407f8a0d268a2a0a067c66b01962e2c2bc864b0d560dc42e884170562033c4278f8902f2203c2d785bd045a1b441ab801d09fa040489c40cf8666023406483710f1e54f432d80d08197023406483710bd6207478992b10f1e54f4065865b0c96033c068c6d319622b9c1be8d54819f1b4c57480cd86961414a4c40cb903a3c4c2f59239011a2aec064c26d06e214dc2e885eb0d4a0324a32881f103a3c7c78987712a7a116c99e40c984da0dc429b85d10bd61a94064884f2a7a113c22b8f1f0ee61b1a064c26d1f121144787408d821e00ce06485d10bd6032c1b582711812007c958843b230648941c8838f103a02340678147293e192c01990d1015624646b740cb8196032457a8fd70151032e0648acd274e0dbc42587e7019603342f58af500021e345ac86fb27aa2d3c0b08200819b))) (q (q (ReplayFast.packedGroup 6 0x27c0c091eb0a1e4e64012801b0d261a442dd84150466140c9e68033055e12b47ed823503fa015405988f3161e2b84526867b00b1008601082e8813f14a4019407780320cb419386af0cfa54c404f852909ea075426f80770a9a39ba04fc67d00320cb404d953127161a1c33e8019035a1abc19384830b7e13f4349832d046a0f7473d80219cee377c0108db6801b027c00640a18d46440200cc01901520abc019409f8f7a09441248e4e801b07e43a78e1f001a38b2001c003298902660018220812b000c625409380062c5a048c0031671023e0019076811b000c5b5408b80062b2a043c00316e9020e0018b5e8103000c4b3407f8006258a03ec00315e501ee0018b4c80f3000c569407580062a8a038c00316e101ae0018a4080cb000c57d405b80062d4a02cc0031621014e0018b2c809f000c534404780062c92021c00306c500fe00185168077000c48e40398006284a01ac003143500c600185e48057000c5b1401980060d8c00c401f80a60adc11383590832106c15c802e80331abc33e86870d261a4400f803302ca006400e9399005600c47aa807d264a36640004031806205cc0c08507060a14247f7863928da17141c1807a806352d483c402b803200740548173011500760158032803300cc015867d0d0e006400e8029047d007601980190652007c34386910062157428886930906122400e80a9291a08d423785fd00a9007627e801906521a1c33e86af02ca06dc94385b30151006601886870cfa1abc0b280190d2600e401d848309fa16fc00e8035036e524405440358d5e16fc288859320f2139c0d58069006a2c1c3ce8db7089a33f201dc6870cfa006401c80310d261a4401985110b26209c83c8079003e1abc0b2886b29a200ec0ad819503563d5403492e50662143406093ed0ffe091c2dd803f073e548c26581cd006a00745838f0d0f3a36dc39f8ade8077157435781650152000c03c85110d5e05cc9c581b70b76166a01cc6af091237c2018c511003e0064357867d0d0e1a440189079264a330402f40318d221a1c00f8033007619f43578165006205cc1c18038806300cc349851125ea132c3578019063214cc018403b8a22065414f93cd264a156403e90791fda3d5201ad0790b7e0f4c2e0401f803e00a60b980a8803f19f4343801f005200d401985290376056c08c40358d5e11848ef4029805200ce00186f68053007c28486910a0e122c8ef841b0b6a4e7c7f78035249e0eb404090cc803f000c12f80190d5e19f434386930d220c6437b801f21824b042d8850f27da00a42998032805315fc01491df25824fb4012924f053e239414b80352a4607d42d783ad233600e40e58087009e295201cc90303e100d612f82e5070601e402d849080672394018c5c1133e27149ba89aa803f097c35784f5003d006600c803123d215fa018c2110032097c35784fd003f43042d840198422000c00f907900f200c434386910dee0abc7aa817d041e47a437384f70a4a06241aa802f0b6e09642ac93ed07b200e40f3936b003100c6001818b1e8e1b9c37b401f80061a1c10186f6803b00746e681391b2d007609f85f48033083c08886af01ee06da00bc003008d004e06d8003815a000c00b8013141d005e00c8003002e284200cc0a90cd200640018001003e4d1403a8a0314020dac65c801c803f28644fb801f069628044f982a519720a6a00fd39313f9007630b8a1880332874001c0010006192c00f8515195e4344019801d006200ec0018caf003e1454019801d00621bd401a80188077291c2f5826d00760b64421401d800632bc00e804315f2299cab28b688087000c9a28aa0803b000c9a2801f0066192c8688caf0dea4fec1da8af91542192c00b956706d6023c7f98b6f10a6330c2c3801d0bce0d0436d831926ea1662019c6f516ee4d1437a864b21a232bc0218afd018e2a9200fcf69000500662f1801716ba2d840968af080070064001801716122bc45ae843b015a2d8200cc0ad0026000c00c801f002e2d2c5ae8ac70cd24e4c02c8a9a803f005c5b040198006004c00b80192942276c00b8b090d4a0a5c00b835f056219ac3258b4b16ba298405d85eb06e209b401d8065110203240cf8b5b19fa14e42d58fc8803319ac325801706fe1bd40488c15022d000e00c8003294202a200cc01f000602b4009801900662bf457c948f0c2e00d628f8ae8806702a4095803306c20e140b680930bbe00d44114033825600cc049803500d6010c21d8aa105ee2da2035c66b0bbe50dca349093041a08243488312806704ac335864b0066177c05e8f510aae024c05086a08067010c21d808d154100665aa8aef08762d42001c01f0bba103423f86a70026192c00c80ad00d619a400180710c9200cc0218ad50bbe02f41518b7716e614e42f491450cc216b487487c1042e44ac13e4033803e0064056801300d619a400185dd081a1a9c0198b6915a2299c05e809f16dd00ce00c801f015a004c0358669000601c4a52864900661f5c9c980bd11c602647e48ace80e3177420686a714f62a7405e8a9f013e28ba001c547000601c4550803b145d01c6322892d0432200c3b78781272245d451f406b96aa2b0c54c939316a100661b0801f002602b4035801900e219a41009453036501c623f8ac3043e2c8200cc07115f20064595407188fe) (ReplayFast.packedGroup 6 0x1afc42287a307220694938849a803f2954574892512522fd200ecac110723d244208f890c5a27c48238a3a803309fc3ec40118cca001c32782b528ee001400e85790022005400c8ae51242248c5fa8a52803319047e388411f4e1fd42f78cd90b2900565708905120e2fd452540118b9a502c40f87011581003600980078152003400382af082a48d4288817d0082018405a4007804e013c054801b158220e43f280270702001c5308a552a32297a003c0a9000e00362378027055e0a5c66c803f1d4d001e00382b30151001e006801b10f616bc2de85fd002206b40d09107000e3db400a8056800f0a5c371800680230a5c2fe85bd0046006c006887b0cca1ac403383590c5618e415c80111eda134429586e30266437478040118b7616bc6fc8f7f0dbe47349e7400da4ca009c016800d00ce0d545158353052e16f428c862b057200441148019055e298402789f314aa0b340004019932e262c99989a2801b499433286b10c9e137c0d98f7321f2040403785b70b7a027437786f3005e01441ce80190896065c00f81af001900b6013846f052e336473a4027804e02a41c082af003617342f79463004605c415b802d11ce14aca3d936d10f616bc2de85bb06b218ac1508f6d1efe50dc21b86b710821fd4304860508c615e4aa2953309aa52fc76a8319118d00b601c8651005a2aec3128a8e807327f431289f6805b103c2e685ef04da234c0168a990c4e0002016c26d0bde190c2138625268205ec2bc8acd08ca085c8d28ab4804f02a4332801b28c6008c01a807500f209b418d82f306da516403887a10bfa4fda00fc35b00c5006e000801f15f2021c320802714ce006c054808728ee2c3c01c8b2a8037299c013801f15f2021c320802d008a02a41c1801b02560da444d920d154101165338af915a2059c043402d96ba021c17a8b2a804f007c57c808716ee009c533401f810e007c5878fc7107e00b40118ad101520abc1c0946316ba2a8423f804921b100b6043801f161e3f1c41c8f13005a2d74199834f16ee210c533402d96ee00b4043401f810e190400f8b5d008a2ddc016c033219254e45a8835b15420c540168ad0808b021c320801f16ba438c41c87e5107e01140118ad108fe021c054945116562a848308049814214648ec8b6e808b0e04054401f8666021c0be81ff069e1444889801f15422d441b290f110723c4c7ef8b7700462b4404381ff1542286418d8fd114cd01060be82268073176434286bc806f284401b89950072264442e885917ea262a01cc039131a008c4fe898b0c4a265201cc17d059e0d6c0204037942200dc1578a010072283c0008d75285227f201bc2b529b20abc0218297006d00e601c803da662002ca468383055245cc12a815f285500e614b82af008651dc01bc46f09aa39d2006c8af065a0032018c0b11dfd006600c8c62805714dc01b40278bf2009c41a88390c1e1ae2014c37307720a9a013c27506ee17e436b4023852e001c011837f05620a5c17383330d5a1b4c01486e30002019c89d911506b20adc7c280a905660abc8248125039e07940248039036a00fc6c5841d00be00ac1d989410f2e10cc11485b1092e222c22482cb0aee009c01884210abe0152018c941036a362c985804b008a34f2015cd8b00ba00ac2808d871a0a0bf4055402b9b1600ac2f0806d007a36b4018406d86f61e64393871d1a22163201ec03d09263a0469d828b1c89017e27292c707fa134a01cc1cf209216dc7c281b900721394963818507fa3f9c04b4039839e3e1414b94450b620e749d5403180563d94249812e80574f6c6b44023804600a6033912e80470dfc90682b10cca0c5c960834306560a5c17386ad00520d2c2988023000e127c14b86910b621a1c2438485010a04540248193033a06841868d8b19c23abc6df8eb71b1238ac1f8825110c500a61a180290d260d0c01486870d5a0ac42d8800b0dc60cac1bf920d052e0b9c3328031275e3f5c2db85c504ee0454188806d217a0e8497d8099005500c61a18029001614ba015d3ab1b7e313c6c44029847a44c2011c0c5213e0d62010c6410001007634e800b0d2d006e5ae85c316a100660548519001619f4343869102c2078401986ad0a56040401f819b28a206840b781fb00160cb4193800d0b620a8400c801b000244643f78ff3006a0194138833e8037000401c807b005601f40458091085500661938a1f011e002435d883f10721f94000901b0c8244644158b4b0cc62b1a006c639091a4d2c7ac400b803a0064014800b06b6083a005c6870cfa006419386af005207ac28785bf0016144400d800d22e207b4054400d80321a1c33e83270d5e00a40f5850f0b7e002c288801b065a1a4c05481ef03da0d948a9800d070e11bc73a802107da39da006c0a900320b4c1688ce100361a1c33e83270d5e00a40f5850f0b7e1a4c18681ef065a07b48a9829f0016144404d8023065e0af434880330dca11bc7c6805f00620ef4220882704b24fb49508db1001a3d3c02a405f861a15cc9df855d048636c402f83dd00aa21546f681f9034a1d346e0872f1bc620dc6c140559e1a4c2c3998d69282e3772005c01900661a1c33e801b01520cb419783270d5e14a40c091eb0a1e16fc0b9949102e6002a012c0930c11006e0548077013e0d14343867d00321abc197832d00ee)) (q (ReplayFast.packedGroup 4 0x2e0068017008600cca3b802d052e11bc73a40038152000c338800b001e005428c8529011e014c032805b010612040278275078a01c42fe845f0fd6025200ac38300a6476420585cf00ca013c03886a904ea4ff440e8fdc8007002c001802d00ca016c03c8053000217b402785f300e221f4046802500562082001c0830016000c02d851b00a5000e00a806b002a291c1b38002802b01e403283730007000c014400b809e0194005846f00060b9c054802106d214ac1c1812b1d0a475c03481f28017013c0328015000611bc005800f004e11bc00185cf0f0a00fc65e402788161034023400ba916002c05482b500863afa00ac319002a000c2378021815201e4032804f07060a4c1b48e8504ae2e5200ac31b00ea01940548367056a000c237803f00223b7a007c0590026006c00380150bda0084016800e8043001c570802129de21047c48001004e18b4526402d805a51dc054402d8152006c00185cd000e2834000864119b21bb420f8773297e059c316803d11c100a601f846f0061009e01d849d121d004600980a90706001c3328011016a1b94027803500ca01e413a80730ba200a40384011857a0d940548383000e00440008641003e009c5088ac7285e2bc2013c5ed0b9a11fc31386bf108220e43fa87e50c124fa423384690047) (q (ReplayFast.packedGroup 3 0x4003800b000a002441c8f4915362bc4152817714c100268da8a9a800b000400282db29dd001620785ed0002001c2e686a31082010c00487fd000a0dd413889f2800b291c1368a008003001c0058001003e19040078af1006e0034a178005020a2b1a007c01100021904a7788390fca21043b685ed051a11a423382bd000e173400c847f118654649f480230a3247640078aef020a52b2007c64129de21047c488390c5a4ce4532400d8b9a001c35d88391e9221043fa8af1164600dc2f69047246250fc563400b8b9a002c009800728ee00b401e800f0d7621043e187f50852519452385cd0d7621043fa8fdd0039) (ReplayFast.packedGroup 2 0x1b0152004c000800700ca0004003800328ee023c029807f0102020c01a85ed081e1744138804f06d24f5c02687730f3e207c05b80f507220e3c0449231049a051c3fd40018026001c0008005151e2ba48da82a510723d240bb8a54800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29601 : (runProg 6 (evenMask 217) (s29601,get4 s29601 0) p29601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h24 h30 h32 h46 h48 h64 h78 h86 h87 h96 h103 h106 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z6253 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2865,(R Z7426 u24 24),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4122 u86 86) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1098 u24 24) u30 30),Z5326,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u57 Z2095 57),(R Z6530 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3088 124),(R Z7652 u24 24),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4406 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R (R (R Z5656 u48 48) u103 103) u112 112),Z1377,Z1377⟩,⟨Z2336,(R Z6822 u24 24),Z2336,Z2336⟩,⟨Z3331,(R Z7841 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z638,Z4708,Z638,Z638⟩,⟨Z1595,(R Z5871 u120 120),Z1595,Z1595⟩,⟨Z2678,(R Z7110 u24 24),Z2678,Z2678⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,(R Z5182 u86 86),Z899,Z899⟩,⟨Z1931,Z6326,Z1931,Z1931⟩,⟨(R u57 Z2929 57),(R Z7501 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z225,(R Z4206 u87 87),Z225,Z225⟩,⟨Z1235,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1235,Z1235⟩,⟨Z2194,(R (R Z6565 u30 30) u64 64),Z2194,Z2194⟩,⟨(R u124 Z3104 124),(R Z7670 u24 24),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z525,(R (R Z4513 u103 103) u106 106),Z525,Z525⟩,⟨(R u32 Z1406 32),(R (R (R Z5718 u48 48) u103 103) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2418,Z6902,Z2418,Z2418⟩,Z3382⟩,⟨⟨(R u78 Z688 78),(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1700 65),Z6010,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2727 53),(R Z7159 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,(R Z5220 u87 87),Z967,Z967⟩,⟨Z1970,Z6406,Z1970,Z1970⟩,⟨(R u57 Z2952 57),(R (R Z7568 u24 24) u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4272 u103 103),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1308,(R Z5468 u106 106),Z1308,Z1308⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨Z3197,Z7699,Z3197,Z3197⟩⟩,⟨⟨(R u4 Z557 4),(R Z4567 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6978 u24 24) u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3430⟩,⟨⟨(R u78 Z704 78),(R Z4967 u15 15),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1765,Z6082,Z1765,Z1765⟩,⟨(R u117 Z2748 117),(R Z7235 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4058 u15 15),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2001,(R Z6469 u24 24),Z2001,Z2001⟩,⟨(R u57 Z3014 57),(R Z7636 u24 24),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4341 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R (R Z5525 u48 48) u112 112),Z1338,Z1338⟩,⟨(R u124 Z2276 124),Z6734,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3244,(R Z7790 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z599,(R (R (R Z4660 u48 48) u112 112) u120 120),Z599,Z599⟩,⟨(R u78 Z1545 78),(R (R Z5822 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩,Z3501⟩,⟨⟨Z747,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z747,Z747⟩,⟨(R u4 Z1825 4),Z6158,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R Z7335 u24 24),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u64 64),(R (R Z7430 u24 24) u46 46),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4146 u86 86) u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5356 u48 48) u112 112),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u121 Z2126 121),(R Z6538 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3092 124),(R (R Z7656 u24 24) u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z450,(R Z4474 u106 106),Z450,Z450⟩,⟨Z1384,(R (R Z5680 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2345,(R Z6826 u24 24),Z2345,Z2345⟩,Z3341⟩,⟨⟨Z644,Z4730,Z644,Z644⟩,⟨(R (R Z1603 u87 87) u96 96),Z5962,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2696,(R (R Z7114 u24 24) u46 46),Z2696,Z2696⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u86 86),(R Z5193 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1950 u46 46),(R Z6346 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2933 121),(R Z7506 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4226 u48 48) u87 87) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1265 121),Z5411,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6590,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7675 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z535,(R (R (R Z4527 u48 48) u103 103) u112 112),Z535,Z535⟩,⟨(R u124 Z1429 124),(R (R (R Z5733 u48 48) u103 103) u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2443,(R Z6934 u24 24),Z2443,Z2443⟩,Z3388⟩,⟨⟨(R u78 Z692 78),(R Z4937 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1720,(R Z6026 u64 64),Z1720,Z1720⟩,⟨(R u53 Z2732 53),Z7191,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R Z5234 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1974,Z6422,Z1974,Z1974⟩,⟨(R u57 Z2956 57),(R Z7572 u24 24),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4282,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,Z5483,Z1317,Z1317⟩,⟨Z2235,Z6678,Z2235,Z2235⟩,⟨Z3204,(R Z7735 u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z564 4),Z4598,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,(R (R Z5785 u106 106) u120 120),Z1479,Z1479⟩,⟨Z2576,(R Z6991 u64 64),Z2576,Z2576⟩,Z3446⟩,⟨⟨Z735,(R Z4973 u15 15),Z735,Z735⟩,⟨Z1788,(R Z6100 u64 64),Z1788,Z1788⟩,⟨Z2753,(R Z7250 u30 30),Z2753,Z2753⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4080 u15 15) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1018,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1018,Z1018⟩,⟨Z2040,(R (R Z6478 u24 24) u46 46),Z2040,Z2040⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7640 u24 24),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z384,Z4352,Z384,Z384⟩,⟨Z1346,(R (R (R Z5535 u48 48) u103 103) u112 112),Z1346,Z1346⟩,⟨Z2310,(R Z6752 u24 24),Z2310,Z2310⟩,⟨Z3256,Z7806,Z3256,Z3256⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4668 u48 48) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2639,(R Z7070 u24 24),Z2639,Z2639⟩,Z3528⟩,⟨⟨Z751,(R (R Z5043 u15 15) u120 120),Z751,Z751⟩,⟨(R u4 Z1833 4),Z6182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R (R Z7339 u24 24) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1891 53),Z6294,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2916 57),(R Z7434 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4164 u48 48) u86 86) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1154 u24 24),(R Z5368 u103 103),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z6546 u30 30),Z2145,Z2145⟩,⟨(R u124 Z3096 124),(R Z7660 u24 24),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4486 u48 48) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1390,(R (R Z5691 u48 48) u112 112),Z1390,Z1390⟩,⟨(R u78 Z2383 78),(R Z6839 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3355⟩,⟨⟨(R u78 Z680 78),(R (R Z4907 u15 15) u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z5978,(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2707 124),Z7123,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z935,(R Z5202 u87 87),Z935,Z935⟩,⟨Z1959,(R Z6361 u30 30),Z1959,Z1959⟩,⟨(R u121 Z2938 121),(R Z7518 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4238 u87 87) u120 120),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1274 121),(R (R Z5424 u48 48) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,Z6630,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7680 u24 24),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z543,(R (R Z4540 u103 103) u120 120),Z543,Z543⟩,⟨(R Z1441 u96 96),(R (R Z5748 u103 103) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2450 u112 112),(R Z6958 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3415⟩,⟨⟨(R u78 Z696 78),(R (R Z4948 u15 15) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u117 Z2738 117),Z7220,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R Z5257 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1981,(R Z6446 u64 64),Z1981,Z1981⟩,⟨(R u121 Z2977 121),(R (R Z7577 u24 24) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4291,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1325,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1325,Z1325⟩,⟨Z2239,(R Z6694 u46 46),Z2239,Z2239⟩,⟨Z3209,(R Z7751 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z580 68),(R Z4608 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1495,Z1495⟩,⟨Z2599,(R Z7021 u64 64),Z2599,Z2599⟩,Z3472⟩,⟨⟨Z739,(R (R (R (R Z5005 u15 15) u48 48) u103 103) u112 112),Z739,Z739⟩,⟨Z1805,(R Z6122 u24 24),Z1805,Z1805⟩,⟨(R u53 Z2757 53),Z7259,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4093 u15 15) u48 48) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R (R Z5309 u87 87) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z6491 u24 24) u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z3038 121),(R (R Z7644 u24 24) u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4368,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5559 u48 48) u112 112),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z6782,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3260,(R Z7817 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z628 78),Z4674,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1562 32),(R (R Z5845 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,(R Z7085 u30 30),Z2660,Z2660⟩,Z3536⟩,⟨⟨Z755,(R (R (R Z5062 u86 86) u87 87) u103 103),Z755,Z755⟩,⟨(R u4 Z1838 4),Z6206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),Z7403,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),Z882,Z882⟩,⟨(R u117 Z1914 117),(R Z6309 u30 30),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2921 57),Z7466,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4186 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5383 u48 48) u112 112),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R Z2157 u46 46),(R (R Z6554 u30 30) u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3100 124),(R Z7665 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z514 u15 15),Z4491,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1394,Z5697,Z1394,Z1394⟩,⟨Z2401,(R (R Z6880 u46 46) u64 64),Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u78 Z684 78),(R (R Z4922 u15 15) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1689 65),(R Z5990 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),(R (R Z7133 u30 30) u46 46),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3610⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R Z5210 u87 87),Z942,Z942⟩,⟨Z1965,(R Z6386 u46 46),Z1965,Z1965⟩,⟨(R u121 Z2944 121),(R Z7557 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z302 u15 15),Z4253,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6646,Z2224,Z2224⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7684 u24 24) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4561 u48 48) u106 106) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1469 u30 30),(R Z5766 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6972 u24 24) u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨(R u78 Z700 78),(R Z4961 u15 15),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1761,(R Z6061 u30 30),Z1761,Z1761⟩,⟨(R u117 Z2742 117),(R Z7229 u24 24),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4049 u15 15) u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5264 u87 87) u103 103) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,(R Z6457 u24 24),Z1990,Z1990⟩,⟨(R u57 Z3010 57),Z7630,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4314,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1331,Z5498,Z1331,Z1331⟩,⟨(R Z2264 u48 48),(R Z6710 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3234 u64 64),(R (R Z7759 u30 30) u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4651 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R (R Z5817 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2608,(R Z7036 u64 64),Z2608,Z2608⟩,Z3489⟩,⟨⟨Z743,(R (R (R Z5029 u15 15) u48 48) u112 112),Z743,Z743⟩,⟨(R Z1816 u103 103),Z6142,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2761 53),(R Z7279 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4102 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z5319,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6498,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 Z3083 124),(R (R (R Z7648 u24 24) u30 30) u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4382 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1372,Z1372⟩,⟨Z2325,(R Z6806 u24 24),Z2325,Z2325⟩,⟨Z3317,(R Z7832 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z633 78),Z4690,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1571,(R (R Z5852 u48 48) u112 112),Z1571,Z1571⟩,⟨Z2666,(R Z7106 u64 64),Z2666,Z2666⟩,Z3563⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5087 u86 86),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1854 68),Z6222,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),Z7421,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3783,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1863 68),(R Z6254 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2880 u64 64),(R Z7427 u24 24),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4126 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1099 u24 24),(R Z5329 u103 103),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u121 Z2121 121),(R Z6533 u30 30),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3089 124),(R Z7653 u24 24),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R (R (R Z5665 u48 48) u106 106) u112 112),Z1378,Z1378⟩,⟨Z2339,(R Z6823 u24 24),Z2339,Z2339⟩,⟨Z3335,(R Z7842 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z639,(R Z4714 u120 120),Z639,Z639⟩,⟨Z1598,(R Z5914 u30 30),Z1598,Z1598⟩,⟨Z2679,(R Z7111 u24 24),Z2679,Z2679⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z911 u86 86),(R Z5186 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1937,Z6330,Z1937,Z1937⟩,⟨(R u121 Z2930 121),(R (R Z7502 u24 24) u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z228,(R (R Z4210 u87 87) u103 103),Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R Z5401 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6578,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7671 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z529,(R (R Z4515 u103 103) u106 106),Z529,Z529⟩,⟨(R Z1418 u60 60),(R (R (R Z5725 u48 48) u103 103) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6904,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3384⟩,⟨⟨(R u78 Z689 78),(R (R Z4931 u15 15) u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),(R Z6014 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2728 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R Z968 u87 87),(R Z5221 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1971,(R Z6409 u30 30),Z1971,Z1971⟩,⟨(R u57 Z2953 57),(R Z7569 u24 24),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4274 u106 106),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1310 u30 30),(R (R Z5474 u48 48) u112 112),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2232,Z6666,Z2232,Z2232⟩,⟨Z3199,(R Z7701 u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4574 u106 106) u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6979 u24 24),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3441⟩,⟨⟨Z732,(R (R Z4969 u15 15) u106 106),Z732,Z732⟩,⟨Z1770,(R Z6086 u46 46),Z1770,Z1770⟩,⟨(R u117 Z2749 117),(R (R Z7237 u24 24) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4066 u15 15),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z6470 u24 24),Z2030,Z2030⟩,⟨(R u57 Z3015 57),(R Z7637 u24 24),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4343 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z5531,Z1339,Z1339⟩,⟨(R u124 Z2278 124),(R Z6736 u24 24),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3245,Z7797,Z3245,Z3245⟩⟩,⟨⟨Z619,(R (R Z4665 u48 48) u112 112),Z619,Z619⟩,⟨(R (R Z1548 u86 86) u96 96),Z5826,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2622,(R Z7052 u64 64),Z2622,Z2622⟩,Z3505⟩,⟨⟨Z748,(R (R (R Z5040 u15 15) u48 48) u112 112),Z748,Z748⟩,⟨(R u4 Z1827 4),Z6162,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R Z7336 u24 24),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3793,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1874 53),Z6274,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z7431 u24 24),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4149 u86 86) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,Z5362,Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z6541 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3093 124),(R Z7657 u24 24),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4478,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1387,(R (R Z5687 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2346,(R Z6827 u24 24),Z2346,Z2346⟩,Z3351⟩,⟨⟨Z645,(R (R (R Z4904 u15 15) u86 86) u87 87),Z645,Z645⟩,⟨(R (R Z1604 u87 87) u96 96),Z5966,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u124 Z2700 124),(R Z7115 u24 24),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z916 u86 86),(R (R Z5197 u87 87) u103 103),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1952,Z6350,Z1952,Z1952⟩,⟨(R u121 Z2934 121),(R (R Z7508 u24 24) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5414 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,Z6594,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7676 u24 24),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z538,(R (R (R Z4528 u48 48) u103 103) u112 112),Z538,Z538⟩,⟨(R u124 Z1430 124),(R (R (R (R Z5734 u48 48) u103 103) u112 112) u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2446,Z6935,Z2446,Z2446⟩,Z3390⟩,⟨⟨(R u78 Z693 78),(R Z4943 u15 15),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z7196,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5247 u87 87) u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7573 u24 24),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4286 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,Z5486,Z1319,Z1319⟩,⟨Z2236,Z6682,Z2236,Z2236⟩,⟨Z3205,(R (R Z7744 u30 30) u46 46),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z566 4),Z4600,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,(R (R Z5789 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2581,(R Z6995 u30 30),Z2581,Z2581⟩,Z3469⟩,⟨⟨Z736,(R (R Z4975 u15 15) u120 120),Z736,Z736⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z7251 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4082 u15 15) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1023,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1023,Z1023⟩,⟨Z2046,(R Z6486 u24 24),Z2046,Z2046⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7641 u24 24),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z387,(R Z4354 u120 120),Z387,Z387⟩,⟨Z1347,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1347,Z1347⟩,⟨Z2313,(R Z6767 u24 24),Z2313,Z2313⟩,⟨Z3257,Z7810,Z3257,Z3257⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4670 u48 48) u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2649,Z7071,Z2649,Z2649⟩,Z3530⟩,⟨⟨Z752,(R (R Z5052 u15 15) u120 120),Z752,Z752⟩,⟨(R u4 Z1834 4),(R Z6186 u24 24),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R (R Z7342 u24 24) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5170 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1903 117),Z6298,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2917 57),Z7439,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4166 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1155,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1155,Z1155⟩,⟨Z2151,(R Z6549 u30 30),Z2151,Z2151⟩,⟨(R u124 Z3097 124),(R Z7661 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4487 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1391,(R (R Z5692 u48 48) u112 112),Z1391,Z1391⟩,⟨(R u78 Z2384 78),(R Z6842 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3357⟩,⟨⟨(R u78 Z681 78),(R (R (R (R Z4914 u15 15) u48 48) u86 86) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),(R Z5982 u24 24),(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨(R Z2715 u120 120),(R Z7127 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R Z5206 u87 87),Z938,Z938⟩,⟨Z1961,(R Z6362 u30 30),Z1961,Z1961⟩,⟨(R u121 Z2939 121),(R Z7523 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4246 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1276 121),Z5430,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z6634,Z2221,Z2221⟩,⟨Z3158,(R (R Z7681 u24 24) u64 64),Z3158,Z3158⟩⟩,⟨⟨Z544,(R Z4548 u103 103),Z544,Z544⟩,⟨Z1447,(R (R Z5749 u103 103) u120 120),Z1447,Z1447⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6961 u30 30),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3417⟩,⟨⟨(R u78 Z697 78),(R Z4952 u15 15),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1744,Z6050,Z1744,Z1744⟩,⟨(R u117 Z2739 117),Z7221,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,(R Z6450 u24 24),Z1982,Z1982⟩,⟨(R u121 Z2979 121),Z7582,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4298 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,(R (R Z5492 u48 48) u112 112),Z1326,Z1326⟩,⟨Z2240,(R (R Z6698 u46 46) u64 64),Z2240,Z2240⟩,⟨Z3211,(R (R Z7755 u30 30) u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4624 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R Z5800 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2601,(R Z7026 u64 64),Z2601,Z2601⟩,Z3475⟩,⟨⟨Z740,(R (R (R (R Z5014 u15 15) u48 48) u106 106) u112 112),Z740,Z740⟩,⟨(R Z1813 u103 103),(R Z6129 u30 30),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2758 53),(R Z7268 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4095 u15 15) u48 48) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1033 53),(R Z5312 u87 87),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6492 u24 24) u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z3039 121),(R (R Z7645 u24 24) u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4374,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1363,Z5564,Z1363,Z1363⟩,⟨(R Z2320 u46 46),Z6787,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3263,Z7821,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z629 78),Z4676,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1564,(R (R Z5846 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2661,Z7087,Z2661,Z2661⟩,Z3538⟩,⟨⟨Z756,(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112),Z756,Z756⟩,⟨(R u68 Z1848 68),Z6210,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),Z7409,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z885,(R (R (R Z5176 u48 48) u86 86) u112 112),Z885,Z885⟩,⟨(R u117 Z1917 117),(R Z6310 u30 30),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2922 57),Z7472,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4190 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R Z5390 u48 48) u112 112),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R Z2159 u46 46),(R Z6557 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3101 124),(R (R Z7666 u24 24) u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4498 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1395 32),Z5701,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2412,(R Z6883 u64 64),Z2412,Z2412⟩,Z3375⟩,⟨⟨(R u78 Z685 78),(R (R Z4923 u15 15) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1692 65),Z5994,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z7141 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z943,(R (R Z5211 u87 87) u103 103),Z943,Z943⟩,⟨Z1967,Z6394,Z1967,Z1967⟩,⟨(R u121 Z2945 121),(R Z7561 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4254,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1282,(R (R (R Z5457 u48 48) u103 103) u112 112),Z1282,Z1282⟩,⟨Z2225,Z6654,Z2225,Z2225⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7686 u24 24) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4563 u48 48) u106 106) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1470 u30 30),(R (R (R Z5768 u48 48) u106 106) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6974 u24 24),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3424⟩,⟨⟨(R u78 Z701 78),(R (R Z4962 u15 15) u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1762 u106 106),(R Z6062 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),(R Z7230 u24 24),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4050 u15 15) u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1992,(R Z6458 u24 24),Z1992,Z1992⟩,⟨(R u57 Z3011 57),(R (R Z7633 u24 24) u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4322,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z5502,Z1335,Z1335⟩,⟨(R Z2266 u60 60),(R Z6719 u24 24),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u64 64),(R Z7760 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4652 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1532 78),(R (R Z5818 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2609,Z7038,Z2609,Z2609⟩,Z3495⟩,⟨⟨Z744,(R Z5035 u15 15),Z744,Z744⟩,⟨(R Z1817 u103 103),Z6146,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2762 53),(R Z7288 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4106 u15 15) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5320 u48 48) u112 112),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u124 Z3084 124),(R (R Z7649 u24 24) u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4396 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5570 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2326,(R Z6818 u24 24),Z2326,Z2326⟩,⟨Z3318,Z7835,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z634 78),(R Z4694 u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1579 u15 15),Z5856,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2667,(R Z7107 u24 24),Z2667,Z2667⟩,Z3564⟩,⟨⟨(R u78 Z785 78),(R Z5090 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1857 68),Z6234,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),(R Z7423 u24 24),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R (R (R (R Z5141 u48 48) u86 86) u103 103) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1864 68),Z6258,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z7428 u24 24),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4130 u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5333 u48 48) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u121 Z2123 121),(R Z6534 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3090 124),(R Z7654 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z436,(R Z4469 u103 103),Z436,Z436⟩,⟨Z1379,(R Z5666 u106 106),Z1379,Z1379⟩,⟨Z2342,(R Z6824 u24 24),Z2342,Z2342⟩,⟨Z3337,(R Z7849 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z640,(R Z4718 u120 120),Z640,Z640⟩,⟨(R (R Z1600 u87 87) u96 96),Z5954,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R Z2690 u60 60),(R Z7112 u24 24),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u86 86),(R (R Z5189 u86 86) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1945 u46 46),(R Z6334 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2931 121),(R Z7503 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z232,(R (R Z4212 u87 87) u103 103),Z232,Z232⟩,⟨(R u57 Z1242 57),(R (R Z5402 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2197,Z6582,Z2197,Z2197⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7672 u24 24) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z531,(R (R (R Z4525 u48 48) u103 103) u112 112),Z531,Z531⟩,⟨Z1423,(R Z5730 u103 103),Z1423,Z1423⟩,⟨Z2439,Z6910,Z2439,Z2439⟩,Z3385⟩,⟨⟨(R u78 Z690 78),(R (R (R Z4933 u15 15) u87 87) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1706,Z6018,Z1706,Z1706⟩,⟨(R u53 Z2729 53),(R Z7176 u24 24),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3879,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z969 u87 87),(R Z5223 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1972,(R Z6410 u30 30),Z1972,Z1972⟩,⟨(R u57 Z2954 57),(R Z7570 u24 24),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4275 u106 106),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R Z1313 u30 30),Z5476,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2233,(R Z6670 u64 64),Z2233,Z2233⟩,⟨Z3200,(R Z7728 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z561 4),Z4590,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1475,(R Z5778 u106 106),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6980 u24 24),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3443⟩,⟨⟨Z733,(R Z4970 u15 15),Z733,Z733⟩,⟨Z1782,Z6094,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7242,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4074 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5293 u48 48) u87 87) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,(R Z6471 u24 24),Z2033,Z2033⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7638 u24 24),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4346,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R (R Z5532 u103 103) u106 106),Z1340,Z1340⟩,⟨(R (R Z2290 u106 106) u112 112),Z6740,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3246,Z7801,Z3246,Z3246⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4666 u48 48) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1553,(R Z5834 u120 120),Z1553,Z1553⟩,⟨Z2623,(R Z7056 u24 24),Z2623,Z2623⟩,Z3506⟩,⟨⟨Z749,(R (R (R Z5041 u15 15) u48 48) u112 112),Z749,Z749⟩,⟨(R u4 Z1828 4),(R Z6166 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7337 u24 24),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5156 u86 86) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1879 53),(R Z6278 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2885 u24 24) u64 64),(R Z7432 u24 24),(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4154 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1151 u24 24),(R Z5365 u103 103),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6542 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3094 124),(R Z7658 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4480,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1388,(R (R Z5688 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2347,(R (R Z6828 u24 24) u64 64),Z2347,Z2347⟩,Z3352⟩,⟨⟨Z651,(R (R Z4905 u15 15) u86 86),Z651,Z651⟩,⟨(R u32 Z1612 32),Z5970,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 Z2701 124),(R Z7116 u24 24),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R Z5200 u87 87),Z917,Z917⟩,⟨Z1955,(R Z6354 u24 24),Z1955,Z1955⟩,⟨(R u121 Z2936 121),(R Z7510 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4230 u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1270 121),Z5417,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6614 u46 46),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7677 u24 24) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z540,(R Z4536 u103 103),Z540,Z540⟩,⟨(R u124 Z1435 124),(R (R (R Z5736 u48 48) u103 103) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6937,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3412⟩,⟨⟨(R u78 Z694 78),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1734,Z6034,Z1734,Z1734⟩,⟨(R u53 Z2736 53),Z7197,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5251 u48 48) u87 87) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1976,Z6438,Z1976,Z1976⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7574 u24 24) u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4288 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1320,(R (R Z5488 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2237,(R Z6686 u64 64),Z2237,Z2237⟩,⟨Z3206,(R Z7748 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z574 68),Z4602,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,Z5794,Z1485,Z1485⟩,⟨Z2582,(R (R Z7000 u30 30) u64 64),Z2582,Z2582⟩,Z3470⟩,⟨⟨Z737,(R (R (R Z4995 u15 15) u48 48) u112 112),Z737,Z737⟩,⟨Z1790,Z6110,Z1790,Z1790⟩,⟨(R u53 Z2755 53),(R Z7252 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4086 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z5298 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2052 u48 48),(R (R Z6489 u24 24) u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3036 121),(R (R Z7642 u24 24) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1348,(R Z5550 u106 106),Z1348,Z1348⟩,⟨(R Z2316 u46 46),Z6780,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3258,(R Z7812 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4671 u48 48) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1558 32),(R (R Z5842 u48 48) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,Z3531⟩,⟨⟨Z753,(R (R Z5053 u15 15) u120 120),Z753,Z753⟩,⟨(R u4 Z1836 4),(R Z6193 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),Z7398,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R (R Z5172 u48 48) u86 86) u112 112),Z859,Z859⟩,⟨(R u117 Z1905 117),(R Z6302 u24 24),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2918 57),(R Z7447 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4174 u86 86) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5376 u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2152,(R Z6550 u30 30),Z2152,Z2152⟩,⟨(R u124 Z3098 124),(R Z7662 u24 24),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4488 u48 48) u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1392,(R Z5694 u120 120),Z1392,Z1392⟩,⟨(R u78 Z2394 78),(R (R Z6847 u30 30) u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3359⟩,⟨⟨(R u78 Z682 78),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨(R u53 Z2721 53),(R Z7131 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R Z5207 u87 87),Z940,Z940⟩,⟨Z1963,Z6374,Z1963,Z1963⟩,⟨(R u121 Z2942 121),(R (R Z7530 u30 30) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z281,(R Z4250 u87 87),Z281,Z281⟩,⟨(R u121 Z1277 121),(R (R Z5447 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R Z6638 u46 46),Z2222,Z2222⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7682 u24 24) u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z545,(R Z4554 u106 106),Z545,Z545⟩,⟨Z1459,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1459,Z1459⟩,⟨(R (R Z2452 u103 103) u112 112),Z6964,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,Z3418⟩,⟨⟨(R u78 Z698 78),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1750,(R Z6054 u24 24),Z1750,Z1750⟩,⟨(R u117 Z2740 117),(R Z7227 u24 24),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3907 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5261 u48 48) u87 87) u103 103) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R (R Z6453 u24 24) u30 30),Z1984,Z1984⟩,⟨(R u121 Z2981 121),(R Z7595 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4306,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1328,(R (R Z5493 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2241,Z6702,Z2241,Z2241⟩,⟨(R Z3232 u64 64),(R Z7756 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4626,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R (R Z5801 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2602,(R Z7030 u64 64),Z2602,Z2602⟩,Z3481⟩,⟨⟨Z741,(R (R (R Z5017 u15 15) u106 106) u120 120),Z741,Z741⟩,⟨(R Z1814 u103 103),(R Z6130 u30 30),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2759 53),(R Z7271 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4096 u15 15) u48 48) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),Z5313,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6493 u30 30),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3040 121),(R (R Z7646 u24 24) u30 30),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4378 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R Z5566 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2322,(R Z6794 u24 24),Z2322,Z2322⟩,⟨(R u124 Z3291 124),(R Z7822 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4678 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1566,Z1566⟩,⟨Z2663,(R Z7091 u46 46),Z2663,Z2663⟩,Z3540⟩,⟨⟨Z757,(R (R Z5072 u86 86) u87 87),Z757,Z757⟩,⟨(R u68 Z1851 68),Z6214,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z7411 u24 24),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,(R (R (R Z5177 u48 48) u86 86) u112 112),Z888,Z888⟩,⟨Z1924,Z6314,Z1924,Z1924⟩,⟨(R u57 Z2926 57),Z7477,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4194 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5397 u48 48) u112 112),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R Z6561 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3102 124),(R Z7667 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z517,Z4505,Z517,Z517⟩,⟨Z1396,(R Z5704 u120 120),Z1396,Z1396⟩,⟨Z2413,(R Z6889 u24 24),Z2413,Z2413⟩,Z3376⟩,⟨⟨(R u78 Z686 78),(R (R Z4925 u15 15) u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R Z7148 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u87 87),(R (R Z5212 u87 87) u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1968,(R Z6398 u64 64),Z1968,Z1968⟩,⟨Z2946,(R Z7562 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z306 u15 15),Z4258,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1288,(R Z5462 u103 103),Z1288,Z1288⟩,⟨Z2226,(R Z6657 u46 46),Z2226,Z2226⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7687 u24 24) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4564 u48 48) u106 106) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1471 u30 30),(R (R (R Z5769 u48 48) u106 106) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6975 u24 24),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3425⟩,⟨⟨(R u78 Z702 78),(R Z4964 u15 15),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1763 u106 106),Z6074,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),(R Z7232 u24 24),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4051 u15 15) u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z5276 u87 87) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1995,(R Z6462 u24 24),Z1995,Z1995⟩,⟨(R u57 Z3012 57),(R Z7634 u24 24),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4326 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,(R Z5505 u120 120),Z1336,Z1336⟩,⟨(R (R Z2267 u48 48) u60 60),Z6726,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3237,(R (R Z7768 u30 30) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4656 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1533,Z1533⟩,⟨Z2610,Z7042,Z2610,Z2610⟩,Z3498⟩,⟨⟨Z745,(R (R (R Z5036 u15 15) u48 48) u112 112),Z745,Z745⟩,⟨Z1818,Z6150,Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z7295 u24 24),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4108 u15 15) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1082,Z5322,Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6514,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3085 124),(R (R Z7650 u24 24) u30 30),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,(R (R Z5571 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2328,(R (R Z6819 u24 24) u30 30),Z2328,Z2328⟩,⟨Z3319,(R Z7837 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z635 78),Z4702,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1591,(R Z5859 u120 120),Z1591,Z1591⟩,⟨Z2672,(R (R Z7108 u24 24) u30 30),Z2672,Z2672⟩,Z3566⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5095 u48 48) u86 86) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1859 68),Z6238,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2843 117),(R (R Z7424 u24 24) u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z833,(R (R Z5148 u86 86) u106 106),Z833,Z833⟩,⟨Z1865,Z6266,Z1865,Z1865⟩,⟨(R Z2882 u24 24),(R Z7429 u24 24),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z175,(R Z4134 u86 86),Z175,Z175⟩,⟨(R Z1101 u30 30),Z5339,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2125 121),(R Z6537 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3091 124),(R Z7655 u24 24),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z440,(R Z4471 u103 103),Z440,Z440⟩,⟨Z1381,(R (R Z5673 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2344,(R (R Z6825 u24 24) u46 46),Z2344,Z2344⟩,Z3339⟩,⟨⟨Z641,(R Z4720 u120 120),Z641,Z641⟩,⟨(R (R Z1601 u87 87) u96 96),Z5958,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u124 Z2694 124),(R Z7113 u24 24),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,(R Z5192 u86 86),Z914,Z914⟩,⟨(R Z1949 u46 46),Z6342,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),(R Z7504 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z244,(R (R Z4214 u87 87) u106 106),Z244,Z244⟩,⟨(R u57 Z1248 57),Z5407,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,(R Z6586 u46 46),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7674 u24 24) u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z532,(R (R (R Z4526 u48 48) u103 103) u112 112),Z532,Z532⟩,⟨(R u124 Z1424 124),(R (R (R Z5732 u48 48) u103 103) u112 112),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2440,(R Z6916 u64 64),Z2440,Z2440⟩,Z3386⟩,⟨⟨(R u78 Z691 78),(R (R Z4936 u15 15) u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R u53 Z2731 53),(R Z7190 u24 24),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R (R (R Z5228 u48 48) u87 87) u112 112),Z970,Z970⟩,⟨Z1973,Z6414,Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z7571 u24 24),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z334,Z4278,Z334,Z334⟩,⟨Z1315,(R (R Z5481 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2234,(R Z6674 u46 46),Z2234,Z2234⟩,⟨Z3203,(R (R Z7729 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4596 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1476,(R Z5782 u106 106),Z1476,Z1476⟩,⟨Z2560,(R (R Z6981 u24 24) u64 64),Z2560,Z2560⟩,Z3445⟩,⟨⟨Z734,(R (R (R Z4972 u15 15) u48 48) u112 112),Z734,Z734⟩,⟨Z1787,(R Z6098 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z7244 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4078 u15 15) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2036,(R Z6474 u24 24),Z2036,Z2036⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7639 u24 24) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4350,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1341,(R Z5533 u103 103),Z1341,Z1341⟩,⟨Z2295,Z6749,Z2295,Z2295⟩,⟨Z3247,Z7803,Z3247,Z3247⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4667 u48 48) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R (R Z5838 u48 48) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2635,(R Z7067 u64 64),Z2635,Z2635⟩,Z3527⟩,⟨⟨Z750,(R Z5042 u15 15),Z750,Z750⟩,⟨(R u4 Z1831 4),Z6174,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R Z7338 u24 24),Z2806,Z2806⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5158 u48 48) u86 86) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),(R Z6290 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2914 57),(R (R Z7433 u24 24) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5366 u48 48) u103 103) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2140,(R Z6545 u30 30),Z2140,Z2140⟩,⟨(R u124 Z3095 124),(R (R Z7659 u24 24) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z464,Z4481,Z464,Z464⟩,⟨Z1389,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1389,Z1389⟩,⟨Z2382,(R Z6829 u30 30),Z2382,Z2382⟩,Z3353⟩,⟨⟨(R u78 Z679 78),(R (R Z4906 u15 15) u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),Z5974,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64)⟩,⟨(R u124 Z2706 124),(R (R Z7117 u24 24) u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z5201 u48 48) u87 87) u112 112),Z922,Z922⟩,⟨Z1957,Z6358,Z1957,Z1957⟩,⟨(R u121 Z2937 121),(R (R Z7511 u24 24) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4234 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z6626 u64 64),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7678 u24 24) u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z541,(R (R Z4538 u103 103) u120 120),Z541,Z541⟩,⟨(R u124 Z1436 124),(R (R (R Z5737 u48 48) u103 103) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6939,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,Z3413⟩,⟨⟨(R u78 Z695 78),(R Z4946 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1735,Z6042,Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z7211 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5254 u87 87) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1979,Z6442,Z1979,Z1979⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7576 u24 24),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1322,(R (R Z5489 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2238,(R Z6690 u46 46),Z2238,Z2238⟩,⟨Z3207,(R Z7749 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z577 68),(R Z4606 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R (R Z5796 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2585,(R Z7015 u64 64),Z2585,Z2585⟩,Z3471⟩,⟨⟨Z738,(R (R Z4998 u15 15) u120 120),Z738,Z738⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨(R u53 Z2756 53),(R Z7254 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4090 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z5302 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6490 u24 24) u64 64),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3037 121),(R (R Z7643 u24 24) u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4366,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,(R (R Z5552 u48 48) u112 112),Z1349,Z1349⟩,⟨(R Z2318 u46 46),(R Z6781 u24 24),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3259,(R (R Z7814 u46 46) u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4672 u48 48) u112 112),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1560 32),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R Z7083 u24 24),Z2659,Z2659⟩,Z3534⟩,⟨⟨Z754,(R (R Z5057 u86 86) u87 87),Z754,Z754⟩,⟨(R u4 Z1837 4),(R Z6194 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2810 53),(R Z7399 u24 24),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R (R Z5173 u48 48) u86 86) u112 112),Z864,Z864⟩,⟨(R u117 Z1907 117),Z6306,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2920 57),Z7462,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4182 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5381 u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2156,(R (R Z6553 u30 30) u46 46),Z2156,Z2156⟩,⟨(R u124 Z3099 124),(R (R Z7663 u24 24) u46 46),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z493,Z4490,Z493,Z493⟩,⟨Z1393,Z5696,Z1393,Z1393⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6859 u46 46),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3372⟩,⟨⟨(R u78 Z683 78),(R (R Z4921 u15 15) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R Z5989 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z7132 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R Z5208 u87 87),Z941,Z941⟩,⟨Z1964,Z6378,Z1964,Z1964⟩,⟨(R u121 Z2943 121),(R Z7535 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z291,(R Z4252 u87 87),Z291,Z291⟩,⟨(R u121 Z1279 121),Z5449,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6642,Z2223,Z2223⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7683 u24 24) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z546,(R Z4556 u106 106),Z546,Z546⟩,⟨Z1461,(R (R (R Z5761 u48 48) u106 106) u112 112),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3420⟩,⟨⟨(R u78 Z699 78),(R Z4960 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1760 u106 106),Z6058,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),(R (R Z7228 u24 24) u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3930 u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R (R Z5263 u87 87) u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R (R Z6454 u24 24) u30 30),Z1986,Z1986⟩,⟨Z2999,Z7599,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,Z5494,Z1330,Z1330⟩,⟨Z2242,(R Z6708 u64 64),Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7757 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4650 u48 48) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z5812 u120 120),Z1498,Z1498⟩,⟨Z2607,(R Z7035 u64 64),Z2607,Z2607⟩,Z3488⟩,⟨⟨Z742,(R (R (R Z5022 u15 15) u48 48) u112 112),Z742,Z742⟩,⟨Z1815,Z6134,Z1815,Z1815⟩,⟨(R u53 Z2760 53),(R Z7274 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4098 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R Z5317 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z6494 u30 30),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z3041 121),(R (R Z7647 u24 24) u30 30),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4380 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,(R (R Z5567 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2323,(R Z6796 u30 30),Z2323,Z2323⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7831 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z632 78),Z4686,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1568,Z1568⟩,⟨Z2665,(R Z7095 u24 24),Z2665,Z2665⟩,Z3543⟩,⟨⟨Z758,(R (R (R Z5081 u48 48) u86 86) u112 112),Z758,Z758⟩,⟨(R u68 Z1853 68),(R Z6218 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),Z7416,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R (R Z5179 u86 86) u120 120),Z892,Z892⟩,⟨Z1928,Z6322,Z1928,Z1928⟩,⟨(R u57 Z2927 57),(R Z7489 u24 24),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4198 u87 87),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5398 u48 48) u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2189,(R Z6562 u30 30),Z2189,Z2189⟩,⟨(R u124 Z3103 124),(R (R Z7669 u24 24) u46 46),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z518 u15 15),Z4506,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1399 32),(R (R (R (R Z5710 u48 48) u103 103) u106 106) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2415,(R Z6900 u64 64),Z2415,Z2415⟩,Z3380⟩,⟨⟨(R u78 Z687 78),(R (R Z4928 u15 15) u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),(R Z7157 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),(R (R (R Z5215 u48 48) u87 87) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1969,(R Z6402 u24 24),Z1969,Z1969⟩,⟨(R u57 Z2951 57),(R Z7567 u24 24),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z329 u103 103),Z4266,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1302,(R (R (R Z5466 u48 48) u106 106) u112 112),Z1302,Z1302⟩,⟨Z2228,(R Z6658 u46 46),Z2228,Z2228⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7691 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4566 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5770 u48 48) u106 106) u112 112) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6976 u24 24),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3427⟩,⟨⟨(R u78 Z703 78),(R Z4965 u15 15),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1764 u106 106),Z6078,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),(R (R Z7234 u24 24) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4054 u15 15) u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,(R Z6466 u24 24),Z1998,Z1998⟩,⟨(R u57 Z3013 57),(R Z7635 u24 24),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4330 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5508,Z1337,Z1337⟩,⟨(R (R Z2268 u48 48) u60 60),Z6733,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3243,(R Z7783 u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),(R (R Z5821 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2611,(R Z7043 u30 30),Z2611,Z2611⟩,Z3500⟩,⟨⟨Z746,(R (R (R Z5037 u15 15) u48 48) u112 112),Z746,Z746⟩,⟨(R u4 Z1822 4),(R Z6154 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R (R Z7333 u24 24) u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4114 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5325,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3086 124),(R (R (R Z7651 u24 24) u30 30) u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4402,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1375,(R Z5583 u120 120),Z1375,Z1375⟩,⟨Z2334,(R Z6821 u24 24),Z2334,Z2334⟩,⟨Z3327,(R (R Z7839 u46 46) u64 64),Z3327,Z3327⟩⟩,⟨⟨Z637,Z4706,Z637,Z637⟩,⟨Z1592,Z5868,Z1592,Z1592⟩,⟨Z2673,(R Z7109 u24 24),Z2673,Z2673⟩,Z3568⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5101 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1860 68),(R Z6246 u24 24),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2857 u87 87) u103 103) u120 120),(R Z7425 u24 24),(R (R (R Z2857 u87 87) u103 103) u120 120),(R (R (R Z2857 u87 87) u103 103) u120 120)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29601 ok29601)
