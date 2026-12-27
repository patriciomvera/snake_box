import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33745 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 3288670245) (lf 123157382692916) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 15234875406) (lf 5302214667) (lf 5302214667)) (node (lf 1859787) (lf 999883789738131478) (lf 1859787) (lf 1859787))) (node (node (lf 10403045515) (lf 1035922481221517356) (lf 10403045515) (lf 10403045515)) (node (lf 16040386703) (lf 9371927874227233570870) (lf 16040386703) (lf 16040386703)) (node (lf 14430134467) (lf 1044959919931719728) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 6936804518712649908250) (lf 974899) (lf 974899))) (node (node (lf 810731505810817156) (lf 1026932874152804428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 981896874993238092) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696388745191374874) (lf 828739303424589836) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020088513050675347548) (lf 104464611000356) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4228128783) (lf 139647037456504) (lf 4228128783) (lf 4228128783)) (node (lf 1441185969645944864) (lf 8486511200076538052698) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 134705812644037) (lf 7674728318260832927758) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309863) (lf 855787289467928636) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1080962874132250676) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1022408384944848918) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 91269531746326) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046280383705464964) (lf 1035926879268028468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 13691191372) (lf 16174686381) (lf 16174686381)) (node (lf 12544308436063285182484) (lf 15235317828) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 9224480056518695862450) (lf 118757591285786) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677910037) (lf 126452897726542) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 9298167931624653324364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605901) (lf 5903624714399380570126) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310257855) (lf 103365233573926) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 9298185957018279116896) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1044957168870948878) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408193) (lf 114361960628286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1026919679140855860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551566) (lf 1022407286104293408) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 999903580947726358) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 1035927978913873974) (lf 5436219409) (lf 5436219409)) (node (lf 31339638579237) (lf 131955757547606) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 15235530844) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 101165807632416) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 1080981567373705302) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 9372081008709192351820) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332555800609) (lf 5903651735997144842254) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 14899609648) (lf 3260681) (lf 3260681))) (node (node (lf 125905692565667) (lf 94566053691436) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821732469624815622) (lf 1144039658134372452) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 7674584206371291693076) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440975) (lf 127556503011396) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1646725) (lf 3441023) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 126456051843126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353741) (lf 1022420480512458788) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 999917874599100438) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 139653010145376) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 7969660049559096819724) (lf 6510288969) (lf 6510288969)) (node (lf 66528440295513) (lf 999917875270189088) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684845205) (lf 1035953267681312868) (lf 12684845205) (lf 12684845205)) (node (lf 1040447) (lf 1144040757645852750) (lf 1040447) (lf 1040447)) (node (lf 123709555343520) (lf 7305658328797149446158) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326229) (lf 107764488110136) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 9372026947921477763116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159881) (lf 1022424876948422668) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 999906879348441108) (lf 893027) (lf 893027)) (node (lf 3473751) (lf 1044953867785830488) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 12080578612) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1022405086275698708) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 6789122477532624715798) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 1135001673158066220) (lf 13624369291) (lf 13624369291)) (node (lf 1071953479747289230) (lf 1035927977907241014) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 981902380672499858) (lf 855785090914435128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 846761398515499034) (lf 2023669) (lf 2023669))) (node (node (lf 3691175955) (lf 112159112495180) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091735) (lf 112158239735884) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 104463000387596) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020088509751603462204) (lf 114360215797796) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 4228046863) (lf 810742496161595436) (lf 4228046863) (lf 4228046863)) (node (lf 13624713411) (lf 8855464095949909688410) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 891790797719519246) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 107764756545596) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 11611234443) (lf 8043744285419708792884) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 1022435872735952918) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 96767089967126) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961593089371192508422) (lf 98964099989511) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 14630469710) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419557713788998) (lf 124809469542470) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 991349) (lf 127553684439066) (lf 991349) (lf 991349))) (node (node (lf 2214797333) (lf 9060679758) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1026932873280389196) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 5682272792713718054926) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 118758396592166) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11476967587) (lf 139649520484396) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9298194964217533874272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 14899724350) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1080962874669400116) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1022420480244023328) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974511) (lf 7969876227838769135638) (lf 1974511) (lf 1974511))) (node (node (lf 14026940559) (lf 13691297868) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 127558584352872) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 999903581618815008) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 1026940568519524430) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401323098144) (lf 693632414114856974) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3195149) (lf 7674692312553558081592) (lf 3195149) (lf 3195149))) (node (node (lf 125906229469349) (lf 8265123224305089069100) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 9372081023002843512934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 7231952420594004721684) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 122059078991942) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384601) (lf 100064618266629) (lf 1384601) (lf 1384601)) (node (lf 11879669927) (lf 139650191573046) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353681) (lf 124805576359972) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 1044957169407819798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 1089656) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 138553766936676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901657) (lf 7231799293808627335180) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466164280) (lf 1044957170078908448) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684894349) (lf 125352379449351) (lf 12684894349) (lf 12684894349)) (node (lf 4228358201) (lf 138546787582030) (lf 4228358201) (lf 4228358201)) (node (lf 1892579) (lf 6936804512115580141582) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 936849883737489464) (lf 3277079) (lf 3277079))) (node (node (lf 12282306727) (lf 100067638165556) (lf 12282306727) (lf 12282306727)) (node (lf 15638012103) (lf 124803965747212) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 118757188632596) (lf 909355) (lf 909355)) (node (lf 3391835) (lf 1818716) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 8043699249423435006004) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 7305631311597431685142) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 12080685108) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1135007169977974838) (lf 1450033) (lf 1450033)) (node (lf 5570600981) (lf 12348842040) (lf 5570600981) (lf 5570600981)) (node (lf 2007219) (lf 104463939911706) (lf 2007219) (lf 2007219))) (node (node (lf 118209782161559) (lf 1144026464598868044) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 963882478497087564) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126021967331803290) (lf 114358605185036) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105000128700) (lf 14899511332) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1288063580033433614) (lf 100067101294636) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 8338874188302428700867) (lf 9371981937213971415130) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 8560226076996030562318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522869) (lf 118759872987196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 8265123228703135580212) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 15234940950) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 999900282412793878) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 12214902838) (lf 2214731791) (lf 2214731791)) (node (lf 3691405347) (lf 16107044942) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 124808529150032) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 8560036935707285307424) (lf 8389566517) (lf 8389566517))) (node (node (lf 5972959257) (lf 981902375571374166) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 1035940072535146572) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 7010438366023221690382) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195139) (lf 101166881374256) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 8486421102795223040044) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1135030259722158176) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 999881590580625428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227975) (lf 7969930296323065118788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869320014184452) (lf 3416479) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 1144013269855305780) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1022431475360464928) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 891795195766030358) (lf 1974385) (lf 1974385))) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 14630715482) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 16846225512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 999906880153747488) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107127819) (lf 119855828107354) (lf 6107127819) (lf 6107127819)) (node (lf 12685058221) (lf 1144034160575987790) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 7010483402019495477262) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 8560136028093227171896) (lf 3326221) (lf 3326221))) (node (node (lf 8412526037914533249156) (lf 9371927868729675431980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899528773) (lf 1022398488668962828) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 8560117993903508357140) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375445) (lf 972891874896052304) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 11543814188) (lf 1138699) (lf 1138699)) (node (lf 11879637135) (lf 1008906378532208694) (lf 11879637135) (lf 11879637135)) (node (lf 1080987069898653840) (lf 1022424878693253158) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919390896) (lf 7010483408616565243930) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424645268) (lf 138553901154406) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687688) (lf 7674566187574735667212) (lf 123159866687688) (lf 123159866687688)) (node (lf 1024123) (lf 96768029491236) (lf 1024123) (lf 1024123))) (node (node (lf 103364831690892) (lf 1080990363466727526) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228325409) (lf 8855446079352376918102) (lf 4228325409) (lf 4228325409)) (node (lf 59930430971973) (lf 101164599672846) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490079) (lf 999917876880801848) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564335817) (lf 1022399588314824718) (lf 14564335817) (lf 14564335817)) (node (lf 1941731) (lf 127553281785876) (lf 1941731) (lf 1941731)) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3506535) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 9298077846437966217268) (lf 15637749925) (lf 15637749925)) (node (lf 51132458639373) (lf 124804502618132) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 999887088273063958) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758472331) (lf 963869285364187188) (lf 13758472331) (lf 13758472331)) (node (lf 7583703057) (lf 123158993305676) (lf 7583703057) (lf 7583703057)) (node (lf 6241689621) (lf 16845865020) (lf 6241689621) (lf 6241689621)) (node (lf 2056403) (lf 8560226083593100328986) (lf 2056403) (lf 2056403))) (node (node (lf 7896026202252887867526) (lf 123154362794062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 8855419052257054507084) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332555817037) (lf 14899314700) (lf 53332555817037) (lf 53332555817037)) (node (lf 14093884496544902529086) (lf 96768163708966) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 794657) (lf 117659287601196) (lf 794657) (lf 794657)) (node (lf 6778593349) (lf 1135026961187274842) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798886) (lf 118756785979406) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506487) (lf 999906882167013438) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 8412724202890844700724) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 1022435873004388378) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 846759199492243478) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 124809066020952) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 96767761055776) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 1026938371845161046) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 9298239989218691383372) (lf 101717107974297) (lf 101717107974297)) (node (lf 139653010940118) (lf 7969669057857863204878) (lf 139653010940118) (lf 139653010940118)) (node (lf 3383707) (lf 108863462883376) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 963864884029276204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151012419) (lf 9371981942711529554020) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755017) (lf 7674566191972782178324) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440973) (lf 118760409858116) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 117659958689846) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901350691461298454544) (lf 1044959918857977888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 999913476552523798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 15033475168) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 126458870415456) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288983) (lf 78074720927756) (lf 6510288983) (lf 6510288983)) (node (lf 17114783927) (lf 108862389141536) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797013) (lf 1026943869403299936) (lf 10805797013) (lf 10805797013)) (node (lf 138551150149804) (lf 1144037459110920270) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709958062288) (lf 720654011879129102) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178773) (lf 104465953177656) (lf 3178773) (lf 3178773))) (node (node (lf 56628540153895) (lf 8855464070661142249516) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416069) (lf 1022407284762116108) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 103364025614356) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490133) (lf 13959397456) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9597722763) (lf 981879282806915077) (lf 9597722763) (lf 9597722763)) (node (lf 16040468623) (lf 9298122883533751631926) (lf 16040468623) (lf 16040468623)) (node (lf 712787) (lf 15235072038) (lf 712787) (lf 712787)) (node (lf 958563) (lf 999887088541499418) (lf 958563) (lf 958563))) (node (node (lf 10182836929063844724740) (lf 17046683655) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 7674638245168773726220) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 8560118002699601379364) (lf 2089211) (lf 2089211))) (node (node (lf 2214813711) (lf 1135033558995271782) (lf 2214813711) (lf 2214813711)) (node (lf 4094042145) (lf 9371981935014948159574) (lf 4094042145) (lf 4094042145)) (node (lf 107598678058756990325784612) (lf 103363622961166) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227941) (lf 12348784696) (lf 3227941) (lf 3227941))) (node (node (lf 2751782949) (lf 112162266251316) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022431474152505358) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 7010456384819777716246) (lf 1958115) (lf 1958115)) (lf 3375457))))) (node (node (node (node (node (lf 548875) (lf 3514795) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 125356405981236) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 16845488142) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 8559982887014198624278) (lf 1859755) (lf 1859755))) (node (node (lf 11476787339) (lf 1035922481355735084) (lf 11476787339) (lf 11476787339)) (node (lf 16040583311) (lf 8855446061760190873654) (lf 16040583311) (lf 16040583311)) (node (lf 14430134419) (lf 15235153968) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 7010591495007622332442) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1026932874287022156) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1008918473160114252) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 101164465455116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020088513050675347516) (lf 882795693092667428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1812127759) (lf 1144052852877934716) (lf 1812127759) (lf 1812127759)) (node (lf 1441185969377509408) (lf 8855446081551400173658) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 134705812644005) (lf 882783598464761870) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 999903583497863228) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 3020251171) (lf 98964100202548) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082829) (lf 1022418280549646358) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 6789194535126662774806) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 1035926879402246196) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 138552156323916) (lf 16174686377) (lf 16174686377)) (node (lf 12544308438262308438036) (lf 1022431477910601798) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2007157) (lf 122056126201882) (lf 2007157) (lf 2007157))) (node (node (lf 2214797335) (lf 131950321729614) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 9371954907919625748556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 7674512145478718750734) (lf 6510321741) (lf 6510321741)) (node (lf 140203773386943) (lf 104464745218086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2885984291) (lf 131952938975276) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 9371972933313251541088) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 14899331086) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 999917877283455038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1171591) (lf 3473785) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 9371972909123995729972) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735119) (lf 8560145016600784257046) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 1080963975053443126) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 14362280022) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 127558583386204) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147495) (lf 7010609512704666730528) (lf 8121147495) (lf 8121147495))) (node (node (lf 14563877013) (lf 117656804851798) (lf 14563877013) (lf 14563877013)) (node (lf 101717040758936) (lf 117655797940302) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332555735073) (lf 7010456380421731205134) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293449) (lf 127555160834096) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436579) (lf 1144008871808450604) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 9298240003512342544486) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 8560027921910960783380) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 114362497499206) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253521) (lf 3473791) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 131953610063926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 1022425978070679588) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 118757322850326) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403094675) (lf 15436144742) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 126459138850916) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120967257) (lf 999880490532110348) (lf 8120967257) (lf 8120967257)) (node (lf 66528440164409) (lf 118757993938976) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 12684845197) (lf 1080989263820882020) (lf 12684845197) (lf 12684845197)) (node (lf 8523341879) (lf 131949449314382) (lf 8523341879) (lf 8523341879)) (node (lf 827491) (lf 91268994875406) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 7674737348549831868472) (lf 3162391) (lf 3162391))) (node (node (lf 10847144912192706764806) (lf 1135001672419835948) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13490512069) (lf 1022425976460066828) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 107762072190996) (lf 893003) (lf 893003)) (node (lf 3490135) (lf 14496268376) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 138550545711156) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022407285298987028) (lf 14698504387) (lf 14698504387)) (node (lf 9224444023323630321834) (lf 6936696430122569564182) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 1144008871808172039) (lf 1155085) (lf 1155085)) (node (lf 1071961176731369614) (lf 9298194941127789690934) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6241853523) (lf 1022435875017654328) (lf 6241853523) (lf 6241853523)) (node (lf 2056437) (lf 103364428267546) (lf 2056437) (lf 2056437))) (node (node (lf 5838921751) (lf 112159246712908) (lf 5838921751) (lf 5838921751)) (node (lf 135802505339063) (lf 1135019264605536332) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245001371) (lf 7969876222341210996748) (lf 122610245001371) (lf 122610245001371)) (node (lf 139104664527037) (lf 118758262374436) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1288063580436119574) (lf 8043591158634331406380) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 14161584323) (lf 8855473103149164445786) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 108861181181966) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375413) (lf 108864268189756) (lf 3375413) (lf 3375413)))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 1400995) (lf 963869284357554228) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 124804636835862) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 6936804516513626652694) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 1135006071204577332) (lf 79174434898054) (lf 79174434898054)) (node (lf 1080961228892078224) (lf 15033172046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12618104419557713788950) (lf 1044959921408114758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121131061) (lf 6125057710773940551712) (lf 8121131061) (lf 8121131061))) (node (node (lf 3825410069) (lf 138547525812302) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 9298185946023162839116) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441861196) (lf 5903633721598635327502) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1148555359906676926) (lf 11140825126) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013854883) (lf 918828887218683948) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1080987063925211232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 7231799298206673846292) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342661) (lf 127556100358206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 204817) (lf 3219847) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 9298239976024551850036) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 1022421579755667488) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718439) (lf 882787996511272982) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 13691314252) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1859806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 104464342564896) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 1008926172358901850) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107765) (lf 1035947767908483150) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323032608) (lf 999883789201260558) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244301) (lf 7969840217733447778360) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 8855419034664868462636) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 1135039055815180400) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404873) (lf 7674674278363839266836) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244369) (lf 13288308806) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646745) (lf 138547525812229) (lf 1646745) (lf 1646745)) (node (lf 12819243179) (lf 8486421108292781178934) (lf 12819243179) (lf 12819243179)) (node (lf 1080987069898653896) (lf 1044959919126413348) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1085498367919587536) (lf 14899396630) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 1106040) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 139653278580836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 82472767504396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466033208) (lf 14899478560) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12684796045) (lf 125353386246244) (lf 12684796045) (lf 12684796045)) (node (lf 4228358193) (lf 1144052852273938510) (lf 4228358193) (lf 4228358193)) (node (lf 1859779) (lf 7010591488410552565774) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 999913478834225208) (lf 3326231) (lf 3326231))) (node (node (lf 127005875314855) (lf 819754093462863924) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399365) (lf 124809469067276) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 122055723548692) (lf 614443) (lf 614443)) (node (lf 3440987) (lf 15570108508) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 8265060178308352278580) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1022425976996937748) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 7674566193072293806102) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797121270128132100) (lf 12080701492) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288702993) (lf 13690847308) (lf 3288702993) (lf 3288702993)) (node (lf 6241853509) (lf 15235219512) (lf 6241853509) (lf 6241853509)) (node (lf 2023651) (lf 882790195534528538) (lf 2023651) (lf 2023651))) (node (node (lf 118209782145171) (lf 117656670355534) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 8265123241897275113548) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 972854491500707852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105000063164) (lf 127554355527716) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1318945) (lf 9371765739143089799212) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 1080983765390327898) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 114358739402766) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 12617220156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 8486484157588052852788) (lf 33538124898341) (lf 33538124898341)) (node (lf 1062963875027697804) (lf 1022405086678351898) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484269) (lf 8560117995003019984918) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 12214919222) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 983118) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 124809469624400) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 91270202834976) (lf 958565) (lf 958565))) (node (node (lf 5973155865) (lf 1008923973335646294) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 9298194953222417596492) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 7231799294908138962958) (lf 140202699612375) (lf 140202699612375)) (node (lf 3416479) (lf 103365904662576) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 8855355984270085161004) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 9372081019704308629600) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498665) (lf 82473304375316) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293511) (lf 8560226106682844512324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 9372080995515052818484) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 1022435873407041568) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 999907978994302998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 14630821978) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593222676) (lf 138553095848026) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061472918) (lf 5903597691702104670220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 107762877497376) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1135026961925505114) (lf 14698111123) (lf 14698111123)) (node (lf 139100905971885) (lf 1080987063388209230) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025179297) (lf 7231844330904412749838) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162383) (lf 103366441533496) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 8855446056262632734764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416071) (lf 1022399588180606988) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110461640) (lf 101165002326036) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391829) (lf 999917878491414608) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006739467) (lf 11543085063) (lf 1006739467) (lf 1006739467)) (node (lf 16040468647) (lf 100063611830326) (lf 16040468647) (lf 16040468647)) (node (lf 1080987069898621072) (lf 1022435873809694758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367650955440) (lf 7231844337501482516506) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 139653412798566) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 720652912367501324) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040507) (lf 7231952429390097743908) (lf 1040507) (lf 1040507))) (node (node (lf 103364428988556) (lf 126452763656294) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228259873) (lf 9298167937122211463254) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 7010609502809062080526) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 118759604551736) (lf 3522847) (lf 3522847))) (node (node (lf 15503646887) (lf 8855256909476329340980) (lf 15503646887) (lf 15503646887)) (node (lf 15638077641) (lf 1022405085873045518) (lf 15638077641) (lf 15638077641)) (node (lf 2056429) (lf 5903651740395191353366) (lf 2056429) (lf 2056429)) (lf 3277149)))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 9371864822732938641460) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 1044959918052671508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 8560009908611962896406) (lf 7315693613) (lf 7315693613))) (node (node (lf 11611021453) (lf 981883683739484212) (lf 11611021453) (lf 11611021453)) (node (lf 11216124826914660876304) (lf 125358016593996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7852498965) (lf 16845881406) (lf 7852498965) (lf 7852498965)) (node (lf 1859795) (lf 114359544709146) (lf 1859795) (lf 1859795))) (node (node (lf 963870386017198214) (lf 125353251864654) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135801968320663) (lf 981896877006602316) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 127552744914956) (lf 68725987057755) (lf 68725987057755)) (node (lf 1720444884832141374) (lf 828753597075750950) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 15100813465) (lf 119858310889516) (lf 15100813465) (lf 15100813465)) (node (lf 6778626117) (lf 9372081016405773746266) (lf 6778626117) (lf 6778626117)) (node (lf 135805324288167) (lf 122055320895502) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522871) (lf 107764890763326) (lf 3522871) (lf 3522871)))) (node (node (node (lf 122887) (lf 3375481) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 8855446060660679245876) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523139599) (lf 124804905271322) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523751535) (lf 999902481436082198) (lf 8523751535) (lf 8523751535))) (node (node (lf 5435957261) (lf 981884783385329718) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 123159664394326) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 124809469689944) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 6936804522011184791584) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393367) (lf 1035945570965700694) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 9372026965513663807564) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139652943790294) (lf 675618015605342222) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 114361021104176) (lf 3178761) (lf 3178761))) (node (node (lf 99517145063587) (lf 981879282807193644) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687948871) (lf 9298240002412830916708) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 999887088138846228) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 122058944774212) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1187973) (lf 3359103) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 119858981978166) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461164236816) (lf 15235022880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510795824) (lf 8560226081394077073430) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 131956428636256) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120901719) (lf 5903624713299868942348) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 936836689597956128) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1144039658134208590) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 999887087736193038) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3195157) (lf 7674728341350577111096) (lf 3195157) (lf 3195157))) (node (node (lf 56628540137507) (lf 8855473077860397006892) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047028805) (lf 1022408384273760268) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 104463537258516) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359063) (lf 14899871824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10403029131) (lf 981879282806915079) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 8265123229802647207990) (lf 12819194023) (lf 12819194023)) (node (lf 745555) (lf 16845684774) (lf 745555) (lf 745555)) (node (lf 958547) (lf 87971265249306) (lf 958547) (lf 958547))) (node (node (lf 10268876947) (lf 17046757502) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 16912449656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866572952) (lf 96766418878476) (lf 123159866572952) (lf 123159866572952)) (node (lf 2056411) (lf 101166076067876) (lf 2056411) (lf 2056411))) (node (node (lf 4228128795) (lf 1135039056553410672) (lf 4228128795) (lf 4228128795)) (node (lf 3825606689) (lf 9372026971011221946454) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076771388835266596) (lf 7969849201842958352398) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260709) (lf 14899675192) (lf 3260709) (lf 3260709))) (node (node (lf 3288670247) (lf 12080234548) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022435872199081998) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 7231817313704694988822) (lf 2056431) (lf 2056431)) (lf 3408225))))) (node (node (node (node (node (lf 286739) (lf 3375461) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 126455917625396) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1022399588717477908) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 84672461881366) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 94566926450732) (lf 13624270987) (lf 13624270987)) (node (lf 855780697633505422) (lf 8486529194683838267446) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698569923) (lf 16845766704) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 999900282681229338) (lf 679987) (lf 679987))) (node (node (lf 3691192343) (lf 1035940073541779532) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 1026932871938031692) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 846753701934104588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14020088513050675216444) (lf 107763145932836) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228079639) (lf 98967589650476) (lf 4228079639) (lf 4228079639)) (node (lf 4765294659) (lf 9298167939321234718810) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 999906878945787918) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522861) (lf 104466221613116) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417387) (lf 1135006070466002996) (lf 1417387) (lf 1417387)) (node (lf 112713566560397) (lf 1022425977131155478) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 7010555464011580047382) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 1080962875541815348) (lf 5301739535) (lf 5301739535)) (node (lf 16174686353) (lf 139651667968076) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 10335518746) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410071) (lf 131950455947342) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 8486529206778466173004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 999880490666328078) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443678942) (lf 108862791794726) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3422855203) (lf 11543707692) (lf 3422855203) (lf 3422855203)) (node (lf 125907840344261) (lf 8855473106447699329120) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 127552879132686) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 118760007204926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 8855473082258443518004) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 1022413883174158368) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 104463671476246) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 100064484589622) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 138552827412566) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 1859676) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 103364830920736) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 1135024762902249558) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 1135024762163740750) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332287299617) (lf 7231817309306648477710) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 7010609525898806263864) (lf 3326217) (lf 3326217))) (node (node (lf 99517413531813) (lf 8855401020266358947884) (lf 99517413531813) (lf 99517413531813)) (node (lf 963880284776317062) (lf 1135033558257041510) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66528037642281) (lf 96766955749396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 999917877820325958) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384593) (lf 3506559) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 12214796342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579089) (lf 1022435873675477028) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 122055857766422) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013707411) (lf 16107217008) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 131956697071716) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 81373255860236) (lf 6510288921) (lf 6510288921)) (node (lf 66527500640313) (lf 122056528855072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805747853) (lf 1080989263955099748) (lf 10805747853) (lf 10805747853)) (node (lf 17114325175) (lf 1135039055815114830) (lf 17114325175) (lf 17114325175)) (node (lf 843875) (lf 999895883829346318) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 891813887463702584) (lf 3211543) (lf 3211543))) (node (node (lf 11342766243) (lf 1144008871808794668) (lf 11342766243) (lf 11342766243)) (node (lf 14027399367) (lf 1022431474018287628) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 108861583835156) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 14899937368) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 139650057355316) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022408384810631188) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 7010483406417541988374) (lf 1941613) (lf 1941613))) (node (node (lf 9887652990688889487364) (lf 1144008872412823596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176731336846) (lf 9298239977124063477814) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5973368901) (lf 101161714286648) (lf 5973368901) (lf 5973368901)) (node (lf 2007267) (lf 999903581216161818) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546404981246148614) (lf 1135019264605519877) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 1144026463994495052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868874) (lf 107761535320076) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105000128748) (lf 122056797290532) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1288063580436119566) (lf 8264952087519248678956) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 13624729795) (lf 1035947769116541018) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 936826793993306126) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424565) (lf 936852082760745020) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 1400971) (lf 9298122882434240004148) (lf 1400971) (lf 1400971)) (node (lf 1062963875027697860) (lf 124809469149206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 7010591492808599076886) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 1144013269854748677) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 15301640270) (lf 1466419) (lf 1466419)) (node (lf 12618104419007622332438) (lf 16845946950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 7969732118148251156512) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893717) (lf 139646433083399) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 9371972922318135263308) (lf 66524279136309) (lf 66524279136309)) (node (lf 123710025195735) (lf 6789077437138304417806) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 14899527718) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 9298240000213807661152) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7674521155976508391444) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 8560181070686570725444) (lf 3162439) (lf 3162439)))) (node (node (node (lf 335889) (lf 3375485) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 9372026952319524274228) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 1022424878290599968) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958119) (lf 999906879482658838) (lf 1958119) (lf 1958119))) (node (node (lf 11879456909) (lf 1105998) (lf 11879456909) (lf 11879456909)) (node (lf 93089501971846011145191444) (lf 126458467762266) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 2056414) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 7674728328156437577760) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 1035947770123173978) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 119854821228622) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401054597152) (lf 84671925010446) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260685) (lf 846777891189915704) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 981879284820557868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 1144052852273938552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 7969822183543728963604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260753) (lf 14899789894) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646761) (lf 819749699107340332) (lf 1646761) (lf 1646761)) (node (lf 11879669903) (lf 9298077847537477845046) (lf 11879669903) (lf 11879669903)) (node (lf 1008921229187940496) (lf 15235055652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1085498367919587504) (lf 127553416003606) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 16912449541) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 131956831289446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 6493974566855176880140) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643491687329514818043960) (lf 127554087092256) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87971266199692) (lf 1135032459483644004) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228358177) (lf 9298140915524447191126) (lf 4228358177) (lf 4228358177)) (node (lf 1859747) (lf 828740402936217614) (lf 1859747) (lf 1859747)) (node (lf 3408153) (lf 114361557975096) (lf 3408153) (lf 3408153))) (node (node (lf 12282290339) (lf 7896026217641687826484) (lf 12282290339) (lf 12282290339)) (node (lf 14564270277) (lf 1044959917515800588) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 9932865556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473755) (lf 15571075176) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 8855355988668131672116) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1022431474555158548) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7969714098252183502870) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270329483268) (lf 918833289090400308) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703085) (lf 117661435084876) (lf 7583703085) (lf 7583703085)) (node (lf 6241853461) (lf 12349038648) (lf 6241853461) (lf 6241853461)) (node (lf 2023635) (lf 107762474844186) (lf 2023635) (lf 2023635))) (node (node (lf 819738705199775878) (lf 117656804573262) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 8412697194487219961932) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 118756651761676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 112161729380396) (lf 270361) (lf 270361)) (node (lf 6778560579) (lf 9298239996915272777818) (lf 6778560579) (lf 6778560579)) (node (lf 57731273252903) (lf 972855591012335630) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408183) (lf 14899707964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1022413882771505178) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 101165136543766) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957263) (lf 918834388602028086) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 16912449614) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1044959922079203408) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 7674638256163890004000) (lf 7852564533) (lf 7852564533))) (node (node (lf 84628054252200188107210772) (lf 1026938371710943318) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 9371981929517390020684) (lf 8120639529) (lf 8120639529)) (node (lf 123160269373654) (lf 7305586271203111387150) (lf 123160269373654) (lf 123160269373654)) (node (lf 3514795) (lf 104465416306736) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 918828890037256236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630151028807) (lf 1035953266674679908) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642343) (lf 5903651739295679725588) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 114362363281476) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 112162400469046) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553310987325458780586000) (lf 124805307924512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 108861718052886) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 14630838362) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447603) (lf 139652607492186) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798001593970114710) (lf 6493893502061884063756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 891800693324169248) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111115) (lf 1144034160575987719) (lf 14698111115) (lf 14698111115)) (node (lf 16980091061) (lf 123153356161102) (lf 16980091061) (lf 16980091061)) (node (lf 123710025113761) (lf 7674566188674247294990) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211535) (lf 855785090444673080) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113757855876) (lf 9298167914032467279916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286983) (lf 1022401787203895308) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461608) (lf 7674692292762348781588) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424597) (lf 118761215164496) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1812045835) (lf 11543830572) (lf 1812045835) (lf 1812045835)) (node (lf 12819243151) (lf 1135007169977630774) (lf 12819243151) (lf 12819243151)) (node (lf 8855446076609772716176) (lf 124805710577702) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 7674566195271317061658) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 16107110512) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687640) (lf 87970325725196) (lf 123159866687640) (lf 123159866687640)) (node (lf 1007707) (lf 7674674287159932289060) (lf 1007707) (lf 1007707))) (node (node (lf 103364831641740) (lf 126452897874022) (lf 103364831641740) (lf 103364831641740)) (node (lf 4094107697) (lf 1026938370838528086) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280644) (lf 846754801445732366) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178789) (lf 122058139467832) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 9297978767246163886132) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1022413881966198798) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 6493947550754970746902) (lf 1941707) (lf 1941707)) (lf 3342685)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 981883680853704756) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 15234924564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 87970996813846) (lf 8389501005) (lf 8389501005))) (node (node (lf 13758505101) (lf 981883683873701940) (lf 13758505101) (lf 13758505101)) (node (lf 11879686313) (lf 126457528238156) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262711205956) (lf 1022425980218163268) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1859763) (lf 972862188082102298) (lf 1859763) (lf 1859763))) (node (node (lf 963870385950048390) (lf 125353386082382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 9298140910026889052236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869901) (lf 5534689832924518449166) (lf 6241869901) (lf 6241869901)) (node (lf 1720444884832075838) (lf 8560118003799113007142) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 15100813457) (lf 123156845821996) (lf 15100813457) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 8486529217773582450784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1044913185855602702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 999907981678657598) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 8486529193584326639668) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535523106831) (lf 1044959918455324698) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 103364159832086) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 819754100241744018) (lf 125358687682646) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122609976631495) (lf 1044959922616074328) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 7010591498306157215776) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 1035945571099918422) (lf 14563877015) (lf 14563877015)) (node (lf 101717040857256) (lf 1135019264605880396) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843297) (lf 999881590177972238) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 118759067680816) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130211) (lf 1008900880974069804) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 9372026978707803340900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 87970862596116) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490125) (lf 13154091076) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1253509) (lf 3383707) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 123157516910646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556937) (lf 1022408385884373028) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 114359276273686) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 15301910628) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 15033368672) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 6051198665889813790732) (lf 5973401625) (lf 5973401625)) (node (lf 16577781943) (lf 999913477223612448) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894363) (lf 1144037459715145824) (lf 12684894363) (lf 12684894363)) (node (lf 516151) (lf 126451891093582) (lf 516151) (lf 516151)) (node (lf 123709958062240) (lf 87970459942926) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277077) (lf 7969876246530466807864) (lf 3277077) (lf 3277077))) (node (node (lf 10846928731713944436742) (lf 1035922480349102124) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5973352521) (lf 1022413881831981068) (lf 5973352521) (lf 5973352521)) (node (lf 1080992018976014504) (lf 7305793440084505690132) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408215) (lf 127557308317776) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476770955) (lf 981879285827190828) (lf 11476770955) (lf 11476770955)) (node (lf 12819193999) (lf 981884782378696758) (lf 12819193999) (lf 12819193999)) (node (lf 6107619411) (lf 1022435874480783408) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7010555466210603302938) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 112159246368844) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 17046683768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 7231952416195958210572) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7674692301558441803812) (lf 2072701) (lf 2072701))) (node (node (lf 2214780943) (lf 1144046255808168048) (lf 2214780943) (lf 2214780943)) (node (lf 1441185969646010416) (lf 1135024762164019286) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 130307766132933) (lf 999903580410855438) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861))) (node (node (lf 3825541159) (lf 117659824472116) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 124804099964942) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 7674539171474529533974) (lf 1958091) (lf 1958091)) (lf 3440993))))) (node (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 3825606697) (lf 131953475846196) (lf 3825606697) (lf 3825606697)) (node (lf 14698520779) (lf 1022401787740766228) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 6051252714582900473878) (lf 2056363) (lf 2056363))) (node (node (lf 11476885643) (lf 94567060668460) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731369638) (lf 1026920778652483638) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698569875) (lf 1022420481854636088) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 101165404979226) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5838675991) (lf 1080976069681348684) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091751) (lf 1035940071326990412) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 103363488743436) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852565098911132447113276) (lf 108862657576996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4228079631) (lf 7527082324569524437036) (lf 4228079631) (lf 4228079631)) (node (lf 13356277955) (lf 8486529214475047567450) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 107761669537806) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244337) (lf 882808887232200764) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 1144013269854961716) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1022431474689376278) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 999895884366217238) (lf 16175177933) (lf 16175177933))) (node (node (lf 5301723147) (lf 98964972961844) (lf 5301723147) (lf 5301723147)) (node (lf 132503030833321) (lf 14362001486) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 124807858061382) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 14899429402) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893719) (lf 8926462030) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 8855464088253328293964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057741) (lf 81373390077966) (lf 68725987057741) (lf 68725987057741)) (node (lf 1148555360443678910) (lf 114360350015526) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 11208532131) (lf 138550008840236) (lf 11208532131) (lf 11208532131)) (node (lf 918844288368394372) (lf 1035951067651424352) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 5682272796012252938260) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 12751437886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 1035926878395613236) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 1022418281220735008) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 7674728322658879438870) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 1135007170716205110) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 139652339056726) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 2056284) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147447) (lf 7969849211738563002400) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563942553) (lf 1144031961552699399) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 1144031961552699470) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 7674539167076483022862) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178765) (lf 7231970454783723536440) (lf 3178765) (lf 3178765))) (node (node (lf 125905692598437) (lf 9371909854331165917228) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035937878814244998) (lf 1144040757646000230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807456308923179341512744) (lf 6936804515414115024916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178833) (lf 118760544075846) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646737) (lf 3539327) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 138550679928886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353737) (lf 972867687720615972) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 10067083286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161191059) (lf 16107233392) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 15301804132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901705) (lf 5903633720499123699724) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164312) (lf 10738171936) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12684894357) (lf 125353252028516) (lf 12684894357) (lf 12684894357)) (node (lf 17047216310) (lf 1144046255204073550) (lf 17047216310) (lf 17047216310)) (node (lf 1876195) (lf 96766553096206) (lf 1876195) (lf 1876195)) (node (lf 3227927) (lf 108863999754296) (lf 3227927) (lf 3227927))) (node (node (lf 100616656707747) (lf 9372080991117006307372) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 114359142055956) (lf 909387) (lf 909387)) (node (lf 3359067) (lf 127557845188696) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 918833285265195060) (lf 11879653543) (lf 11879653543)) (node (lf 981896882577490058) (lf 1022418280415428628) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194661) (lf 7231844335302459260950) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887797105876965343236) (lf 819754097153851444) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176328683662) (lf 9372026953419035902006) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5973368853) (lf 124806918537272) (lf 5973368853) (lf 5973368853)) (node (lf 2007251) (lf 8560145018799807512602) (lf 2007251) (lf 2007251))) (node (node (lf 100615582834835) (lf 1135019265344110668) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 8486466156383682871372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868826) (lf 108861046964236) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1139548161054703804) (lf 11006607396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1288063580436086798) (lf 9371756731943835041836) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 14161600707) (lf 9298194960918998990938) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 999913476015652878) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473717) (lf 114361826410556) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 9371909858729212428340) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1044959918186889238) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676909) (lf 7674674279463350894614) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973581) (lf 1144013269854748679) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 15435874382) (lf 3691421747) (lf 3691421747)) (node (lf 122610110882003) (lf 1022435876628267088) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024117) (lf 8560027928508030550048) (lf 1024117) (lf 1024117))) (node (node (lf 3825475609) (lf 139647037456462) (lf 3825475609) (lf 3825475609)) (node (lf 8120639543) (lf 8855473095452583051340) (lf 8120639543) (lf 8120639543)) (node (lf 140202833862875) (lf 6936651389728249266190) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 8560118009296671146032) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 1026932878649892996) (lf 9372026976508780085344) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 7969669061156398088212) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211591) (lf 108864805060676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 598033) (lf 3391869) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 1135006070466347060) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434513) (lf 1022425977802244128) (lf 62127843434513) (lf 62127843434513)) (node (lf 2089199) (lf 107762206408726) (lf 2089199) (lf 2089199))) (node (node (lf 14026940557) (lf 14362386518) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 131956025983066) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 15571116136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 882793494069411872) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107127827) (lf 119855693889626) (lf 6107127827) (lf 6107127827)) (node (lf 68723570810925) (lf 1135026961187029070) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944727638820388896) (lf 6936696425724523053070) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293453) (lf 999902483717783608) (lf 3293453) (lf 3293453))) (node (node (lf 8412490009117514285188) (lf 9298140892434703007788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 1022395190134030348) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 828743701471100948) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342673) (lf 127556637229126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7379454317793767374980) (lf 11543085061) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243175) (lf 963870381587415094) (lf 12819243175) (lf 12819243175)) (node (lf 1080978823225868432) (lf 1022413883576811558) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 6789122479731647971354) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 16912523388) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 15436021862) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 7231844329804901122060) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496542763149099064) (lf 91270471270436) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 103364831690900) (lf 1080990363332509798) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228325425) (lf 9371927891819419615318) (lf 4228325425) (lf 4228325425)) (node (lf 1876069) (lf 999900281875922958) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 972878680756518968) (lf 3359007) (lf 3359007))) (node (node (lf 15503515811) (lf 8043600170231632674868) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 1022398488803180558) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 14899380244) (lf 1958125) (lf 1958125)) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 918833288083767348) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 1022435872601735188) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 720658409925640214) (lf 8389501029) (lf 8389501029))) (node (node (lf 11610988683) (lf 963869285229969460) (lf 11610988683) (lf 11610988683)) (node (lf 7583703081) (lf 119860458373196) (lf 7583703081) (lf 7583703081)) (node (lf 5973254165) (lf 124807186972732) (lf 5973254165) (lf 5973254165)) (node (lf 2023603) (lf 108861986488346) (lf 2023603) (lf 2023603))) (node (node (lf 963853893275631750) (lf 119855827861582) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322663) (lf 8486484170782192386124) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 9395994636) (lf 6510321755) (lf 6510321755)) (node (lf 1720444884832141422) (lf 8560081975002093977638) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 270353) (lf 11543363628) (lf 270353) (lf 270353)) (node (lf 5167980613) (lf 9372026973210245202010) (lf 5167980613) (lf 5167980613)) (node (lf 108203214782563847118798918) (lf 999917874062229518) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424567) (lf 127555966140476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3539315) (lf 1613957) (lf 1613957)) (node (lf 33538393350181) (lf 981883682867068980) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027648652) (lf 1022431474957811738) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 7010609507207108591638) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 100064618463286) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 17046683726) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 15235416144) (lf 122610110881943) (lf 122610110881943)) (node (lf 958517) (lf 999895885037305888) (lf 958517) (lf 958517))) (node (node (lf 10268893333) (lf 1026938369496236039) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 1080976068808933452) (lf 101717107974313) (lf 101717107974313)) (node (lf 139653010940122) (lf 7674521152677973508110) (lf 139653010940122) (lf 139653010940122)) (node (lf 3547567) (lf 107763951239216) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 9371864818334892130348) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834057990211) (lf 9298194966416557129828) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243913) (lf 7305631310497920057364) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 972885277826285636) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384583) (lf 3506557) (lf 1384583) (lf 1384583)) (node (lf 130304007577741) (lf 12214452278) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 124809469231136) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 936831192039817238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 15033171973) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 125359358771296) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 7674485122781442850828) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 999907979665391648) (lf 17114783959) (lf 17114783959))) (node (node (lf 119857170497674) (lf 1144034161180262490) (lf 119857170497674) (lf 119857170497674)) (node (lf 16980091053) (lf 1135030259721961550) (lf 16980091053) (lf 16980091053)) (node (lf 123709622460577) (lf 7969714093854136991758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 999903583229427768) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 9371954890327439704108) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 8560136008302017871892) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473749) (lf 122059750080592) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1812062219) (lf 94567060324396) (lf 1812062219) (lf 1812062219)) (node (lf 16040583345) (lf 963870383869182006) (lf 16040583345) (lf 16040583345)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 720660608948895770) (lf 974965) (lf 974965))) (node (node (lf 3556974613) (lf 17046741118) (lf 3556974613) (lf 3556974613)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 90169349013516) (lf 119311374549144) (lf 119311374549144)) (node (lf 2072827) (lf 828752497564123172) (lf 2072827) (lf 2072827))) (node (node (lf 2214813719) (lf 1135033558861054054) (lf 2214813719) (lf 2214813719)) (node (lf 4094107681) (lf 9371972927815693402198) (lf 4094107681) (lf 4094107681)) (node (lf 107598678076773038304280612) (lf 999902480899211278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195173) (lf 1044936275599786040) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 9371765743541136310324) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769540) (lf 1022425976594284558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941675) (lf 6789095455934860443670) (lf 1941675) (lf 1941675)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1008905279020580916) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1022405086409916438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 7305658333195195957270) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758734477) (lf 1026919680013271092) (lf 13758734477) (lf 13758734477)) (node (lf 11879686289) (lf 131955086458956) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711205908) (lf 124807723843652) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1728691) (lf 999917874867535898) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 126452763508814) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1008918474770874444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 5682263785514463297550) (lf 8389369947) (lf 8389369947)) (node (lf 14093884496544902529086) (lf 101166210285606) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123156108083344) (lf 125355869110316) (lf 123156108083344) (lf 123156108083344)) (node (lf 112713432342723) (lf 8855464099248444571744) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 9530212366) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375425) (lf 108864402407486) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 8855464075059188760628) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920481182758551622) (lf 15234973722) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 7969849206241004863510) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 1026920779524898870) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 15235481688) (lf 122609976631447) (lf 122609976631447)) (node (lf 138554908639412) (lf 999900283083882528) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805780629) (lf 1080981567239487574) (lf 10805780629) (lf 10805780629)) (node (lf 101717040857240) (lf 1144026463994839116) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800657) (lf 82472901722126) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227913) (lf 11811913776) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499043) (lf 1080958476085739564) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1135032458745413732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 6789140490831622602772) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359055) (lf 14899773508) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1384581) (lf 3408255) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178579145) (lf 1022418281489170468) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 972859989058846742) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 138553498501216) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 7231790286609372577804) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 114359947362336) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094669) (lf 1035953267547095140) (lf 10403094669) (lf 10403094669)) (node (lf 8523341879) (lf 1135033558256894030) (lf 8523341879) (lf 8523341879)) (node (lf 123709957996704) (lf 90169483231246) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293461) (lf 882806688208945208) (lf 3293461) (lf 3293461))) (node (node (lf 10847144904496058220550) (lf 9371981911925203976236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 1022421578413490188) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 7969876226739257507860) (lf 909421) (lf 909421)) (node (lf 3424599) (lf 122060286951512) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624254603) (lf 1026915281966759980) (lf 13624254603) (lf 13624254603)) (node (lf 12819161231) (lf 9298140897932261146678) (lf 12819161231) (lf 12819161231)) (node (lf 14698602707) (lf 124806381666352) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 96767358402586) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 963882479503720524) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 139654889193596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696388745191374922) (lf 7674674273965792755724) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68727329366109) (lf 103365099356196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4228128791) (lf 138547525812344) (lf 4228128791) (lf 4228128791)) (node (lf 1441185969646010400) (lf 9372081014206750490710) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 130307766132901) (lf 104463134605326) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 7969849227131725791292) (lf 3162407) (lf 3162407))) (node (node (lf 7046766631) (lf 119858847760436) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1044959917650018318) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 693636812161368086) (lf 1958059) (lf 1958059)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p33745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe3978008a2bb154c279515b86f63bb28acc1791acd455e042860aa2ab36940bc8ea8890312042418024a2a73b147a9837b1e6545460108019081d453e0ba816f00f602828a6c63f0b31452e0649146a2930e341e35147810a02aa8a2c043008e0a228a1c049099945061fd8447088144fe7bd913d86f63baa6dcc3e707da0e426dbcdb91a4210f46db4e7780ae00540e84e73808a011c1934d539aa6383c0c18e729c2f39dc70b81831ab142b67fd8804909f42b4427513b8d5a185c381c6f10e051e0e4178782a2733bfc6ec82c91ea544de1ff8ffca26b154c0cf51338f3e0dfa382c6f10e0944c6123860a8f8720bc3e1509d8de24274381512f836644ba15ec2bd0d4144be30d85630d6a0d24157832b0aee202e167878f901620bc3c7512d806200d4150822504c144ae2ff8670a2530dec7b0512783f231da5c2cb8500a144960288b850129448e3238726a24319142d2511f8a46405a3f3c7e710ba1fe42a34815a0be106a3e0c81510821f0288ec1991dd5446e417880aa23318fc2cb473f90721cfc0285103a2060142882c051220a06d288bc6ad0c2e158c17682eb035e0d1c2bb8703222b202442088528ec721243b14cad828a32b2419c85110661a1a3adc84b0eb5444e028808d170b1d2439e4b138a522c4a58ecb1d0a2e14745904b1d970a148c58e511188d201ba3cbc8410f2d443e35a8835908220d434347e590721f923a9c8490ea544361af8a66a0d31b3c25490690b2d1f263e4874990961d22668c147195b03440374c7b99a231ec2ca8caca2170d2c501510987261272883c051036e44163bb873ca2071cfc41c87ca8ef320e43bc51018f3e0df287fc14900dd43f615090fb8c920a2a87cc125026612aa87bcffd0d5e178c38050f588fe0e3c1e250f3864e0c7c074813b022d437e37d85110a1e17f486f50f1a1ae144c3058487090a08a4877c227004943b6069819f00d611ca875c6f90daa192c39350e98a96407680e87e6a1cf03440cf47df90821f7a3e2c8030f8943961cd8fbc902f20bc40b50a1888a428242dc85d10b61c5a871c7fb0a91438632c8291050d437e34a872ca1bb11f427f50db80da0aaa39cc7e703321ce43fc854aa15b21443fd4733909e1ccc3fd90ac8f7f21743df50d98d9218fc38b50d78c021a6c28950d58776165a869c0c7015543462ea90cf84360d12866c3ef00dd1d063a080508e3b1bcc38e50cb88fa12aa864c59d0bb1431e313866aa18b18ec38b48238c9219c22f6c8230bd9430e3238724a0c7418c38850c1821639aa842c6f1210942fe36b8724a17b0eec7e650bb8de21b2c38d50b98e66213a85bc4490cb542d6849860aa16718d404f8262a16321743f3471d86c21c72857c6f30e3942b60cc854aa157190c38e50a98c8e1caa853c381214b213c42887a090031b3438d47358e6a2002851c0e9023913d626c84aa89e313c403584f4a1430a4432d44d38dbe0c9a266c4d30d2a133284fc6f30e02427682c87198de61b2431f8718a13708742ec50998c3a1c263578708a12f0d9439348218e7220842f647ef8e6a1fba3f4c8510fd14256206840b0049424e20484050049424638b847188e21fa2847c61510b61ce4413908d852a1962845c5af0b3142268358860a10f15ac2b68024a10b1abc38150838d961c5a840c8550f7720bc3dd507f8c621c4a83ec65920f7213c4288828a0f33fec413507788f6147427f50758c7641ce3798718a0e30a5432d506f8ace1ae4315858aa0db027c1305059a0b2216a835c841102941a640b882f0fc1419e04f8264a0cb04f408a50638d1e1432830c479095117ee2fe85fb0a191c5e3798716a0bf1f9c42e87b6a0bb05241a2505b8fce416642e884ca0af03840804741904a1d0282ac2bb0d4203b41905053870e0f1a828c03700fe109405042f1806a08340d381d085cf0b9c34882f0a09f11fc28740e581ce0394350504d822a1b7c08b504b85660c827fac6dd1fe941261f2846ea08f15543385045895e12d435050438066050403750418b3a0fa4261459f8ad2167c305503f834e073c0e686bd05d540f60d381cea073012481c503b8aa211b281cc38d078940be7f983cb1d630f8c1f2842c9d5f08948174eab9d563ac40fc8eae9d5707fc1028eaa8987011c2615037808e084403750358c9e0d9a819c2250c6a40c6203860a898707d401183c8897b130c25e86a0a05f1934144502d9dda195476f502b82b20574177477790961dda813c20d204d40a60a2819ea04f011c0d381f48f5b21243d6502588ba01ba811c6f70c561ae4387471f8de61b341b1871ea0430fcc037501f80c613ca80ec85d0ff111c6399885e88d711ac03384709fef3fdc28a501b888e152a804c5630d6a186c804501986560dfa80bc4d90a8d16262b38588a02b1b7c35050138df6101c28947a590ce0e0439bc7370f4940467fd87f8a01f1ac430f834f0e054036379871b0e3a19dc2ef8702a017158c804c1b30af5401e2238546a00b0fbc2ed433f8de61f9c3f487390e66213442f87010bbe1c5a19ec33f00d20cf2801c6a50c3a1c0a800c4df0d8a3ffe35583330dd53ff637a847b0a3e13fa3cfc79f1ff7217442d4ff98a4612727fbc485090e00927fac5690c9a07cc2d54ff3871a0f327f8c6d90e593fbe1fd83bb087d175603180690555174e2e9806d0ba9) (ReplayFast.packedGroup 6 0x1ab438052178d824816902881aa42b1b048fcc47b23f1484e203850ca3ff47fc2a4521187160e9a907c6d5241b192c392520b86ce3e92904c635013e10ca903c61f069a1c0a902c7ef10ca4802901c6b7106947e6357851f067f214419f84ff10be47e2900c3610e351e9e3d387caa3ff1fec3fc90b91ff647f638085df0e2d47ee7fd84ff23f3179c38b51f7a23615d28fac3b1095147ce1cd86190d6611e424e87d70fa2446c3ed8575095247c62d683b10b4547be82c8702a3db1c044268ffb0e3947ae32685a2a3d31f6442b51e783ae0ec42d551e5870e0f128f1c5272302111c8bad17510ad478642b91df8e6a45a28eec61909b21acc23c852323b70e6c24e841b0f761f5a8e2c6a50d8a46bc26d8ffd07621fac8e285a2a3b31a9c23e84db2231475e32586d507ce0fd42d151d58c961b542d585a3042617728e9c19d0ac147460bb8e44a39f3b7c76c843d1ab947366b88da50dca36628e5c0e920991eae3d58050a393136c25451c790821b9c401c803107547163fb85ad0dcd470e7718ed9094e38728e0c32905d1465e3159196a2330e6c88c51bfa17220f28dec13b022946ee0a484faa3731a9c2d886e8a36f087c2ed50e38a36136440cc85121c51f161ff847d102620643f487c50fc614142218183095946d639e877d03b946ce0a484f6a3630a2c146822b03e946be23e84db1ffa12a43ef87eaa35b467c28151ab9dda3b8c3728ec0a27f44fc7a051a98b62435630c90d4a233147488c881aa34f072c17451a590be468e3f4881aa0d341a47f651a19c8a129c7d2519fa0b61c1a8cec20b03fa20c2428c7e9217221427fcc39b09b211e43598ff8a33704343b18730a33314948b451978d7216228cac08121a5464e04080aaa32317d4386518f8c9e42fa8c6c51922dd462e327872aa3131ae4315870ca30f06647735185a03a15228c1c49d0fb220328c0c52722ff18743804837888e20da8bec6a522f71874290917122f3416c380517789c6145c2a351758e6a151a80bc525202d45ce318870ca2e311f4290916f87fa13fa8b6c5fd0e4945ae6ae817f1a7d45a60cc8548a2cf08540ea5165843a175a8a6c47b224b0ffc27f5119893a1f543f5511781d2045287bc5251fc543ce35484e30dcd43c629690dd88fe143286ac39b0ae9425e30b8706a0ef137c3734f299e5216547e350699ef61b947f25067870e0f22831c72f0e6140fe26d86e690370ff440d503b80524492817c6f1222d3fde37d90f09fdf085c1a04cad8aca41a242ece7321e5214637890f690971bec7fb4849806a40fa420c6cf21a920fe37d90629073012481748378c823fba418c565229920be37c9096905b159488c4825843632b240fc6f521b9207631a906690031bcc400481b8dea41da408c3f1207515d62b1857481f300ac07c45978aca165a0dbc02d036d06e601681b8836b00b40da439d805e0e72048c0290121024e0148092811b00a4046408f8052023a04ac0290129043601e810c815300ec05441df807e077a0f0c03f03c1077601f81dc83c700fc0f143bf80820efa1e0c04107810ef602083bc8e371bcc38d45998aca16623e9c8510fa5201e42888068e8721743a1480390ba20423edc85d0fb51e4e42e87928edf21743b7477b904a1dea3a6c8250e991f36412881a8f6320943e6476790721d9a3d3c8390f611e6e3d3879a8f231e9c3c847858f4e1e123b9c7a70ee51f8e40187e28fb3200c3ec47bd90061ef23b8c8030ee117b641785ec901320bc41647f7908220fa3c6c8410f191f5642087d48feb2104404479d8f3a1fd23d5c79d0f551f3e3ce881e8f6b1e743e747898f3a1ed23c0c7f710391dfe3fb87888efb1fdc3c0476d8fee1df2004c84b00111cbe424872e8e8b21243bf4687906e1a1a3a1c8310d0d04d63b6813480a31d14028473d8e86014239dc73d00a11cc639d805080131cc40045163835e15ea845c6390aca422a855c6f321551c0637887008e0f1bc438350038de2400a281c6f50a05141637a850489ff1bd427f45018dea14022bbc5630aed15e62b185788af7158c2bd5149809245228a3c043228d36e62b58db8a0cb011483251238df2448a869c04321a544862b49120a1eb012487a50fd844a43f2854c6f92151430e37c90c2a17f1be485f504d808a413282bc03320ad414e0249052a1470114851507f8dee41fa841c6432105413e37d904ea07b083481e5041842641020fac04703e90f2602483c8879b01241e643c780920f1a1e2c04907890f2e02483ca9fe701247f947298df21ca2393c6f90e4d1cae37c872a8e4b1be4392472d8df21cb27f8c6f91fe1073e01a81ce8a231bec288450f8df6143a28ac6fb0a29143637d850c8a271bec28947118dee1c420d6c56d03590e462b583908b5715a42d54117808a045a08cc04502310476022811c8237011408d40ab808602aa050c031014104060198100822b011408a458b8ace162a2c7c5670b1d16a62b485a88b4f15a42d345a58ad216922d1c5690b45073601a81cc83ab00d40ea41d1806a07420e9c03503a50ea601b83a8874f00dc1d343ad806e0eb21d5c03707550ebe01b83aea01f1bc4807458d8ace16322c8c5670b211c4e37b87128e1f1bdc387470d8dee1c328a5c043229539de01a8e76a25b18a489650d78df6435a8b0c23b046e33da8afc1991d95)) (q (ReplayFast.packedGroup 6 0xe3e1c7831506360c3482a8116871f01ac03483c909860e3c18d9304a0af04dc82b53bd834e073296dc47d25b54eee2c882190b114ee631683a30b214d6631a82648f031a9c9ac46618cce1984305475f8f021d7a9dbc4070a214ed61af8801065e495692a8860a7671b34839485b90b620ea8e0c6170b6247029d8c51b09c620629d7c83b0dd54eb61bb86eaa4bb45c4290925ca48747bc38b46758366490a339c6750bde19ca9d5c62708c219aa420c5651081353e0c48d4ea75304e408b53a78e02416c89253a5a03a45da9d1c6c50a36137c9d0c701273f46fc37341b7840a06da9cec5330e594e6e1f283caa38f18f42b285b5238d4e6609d811aa72f21544048656a72b11fc26553938b761b9a9c8c52d209d4d6e30d833303664d6a9c7c52d24254e369ab86e6a7171b9c4018596a7131e343fb883505a2123c37553878dd24e163fb882aa7071b6c2d1508d8c2a42329c0c41b088a19aa805c39b20154dfe2e486450cd54df632390bea6f71b9424e5379a57e41ca921d2ef055e490a9bbd11b0fd91ef620f87bd10194dd62978724a6e708640ea537187de0eba9b7c2af0e854db61dd908310c61f0c21f536b8a3644943f788570e114da637c86d926cf0acc3505365852a0df29b1c5ad052219628e0c86310c2446c3fb85770dd206bc8e0534fa69e218a9b0c1cb0c5e097a403c80710514d7e9708860a6bb16ec9adc57726ae1ba29acc5bb0ae94d5e403883ca3ef47dc4215355828e4d4e069819ea6a30adc07e82eaa69f202432c534d8206412a83cd0790e2d458e1c99162a69716547f5527388fe404a92cc62f24b127562929272939f275428b8525139d27564e4851f13a94d2607680eb0d4110de21b85f5085d4d1e15a82b906754d162ca81dea68704ec108830d06814d0601480bb0e614cfe2fb860908651976331865d0c154cf617081008afb0fbc313857ca677188c2ec53398d7a164299bc3e90b3a0f1a3b5c7890ed54c7e325872c8eff1cf43bf829aa20f4c7c88e41b7807e00b40d0910703be1d143ba87310b7a06da998d3310bb54b0603692c0a66b06647714f299e523f9a999c06d266301a4279532f800a0772996c64f04ea1caa995c147033d4c7e8c7853d263e48fe0a3923f26414c7e98f8fdb1fca14fc7f4532987d20f2a993c5ef0bfa10ca992c63524f54c8e035819ea643051c27c531f8a7a43b632890eca63b19547f65107805a16dc2d79106a63701b40328472a0fb184483e531987ae1cfa98bc6110d620d2c381531585e6042c94f8e62a6271b7432681f30b491e8e40487a2a62317d4304825ea61f18cc986c6bb0e1d0c96101802d007a04943a0431d864a1a5c18e530b843e4a322bec57d07514b9606192e48ecf1d9c086530981de1a82983c30f060a1a82982c3130d411d3e3b6874ea60716141d55301810602aa97fc7450ee94bf63a48754a5f701cc05452f98b020eaa97bc079018602aa97ac69d0d260c8a979c21503a141f683e8700a5e30bac1778217039d4bbe157832b059d4bb635792eb8a4a1c12974c0d12051433601b90cca5cf0d244d352e580f202825c0c5250a3e2e02971c47f099d4b863fb86e8a5bf1f8c42252dd933a0d3456f52db8d8a137c25452d9869a266296bc5df20e54b5636386c514f14b4e88a8574984f050416f834497f33144613817d17f14b466528c730b2a32f2967c30902354b36032806306894b2e18492c982760d0a842c61f21094b1e4d2834d15f54b1624084cea5871b2438c908910594b060358342a0cf0f8c83352bf8fee218295ec1a103694aee12781cea5730eac21652b7869a0d2c4c252b5806e00c421852b3a15e4ac6808854aa55f1b4c1ae810b031e4ab621e84aca53f04e408d476581f21d6c3b24d518306354294cc35d253d1b4615786d089eb136494c84f4a5571a9438252a988f2498a953c4d90a914a9630c9276a5470ff420f52a18d821c6a94fc10b0da64a5294ec1f3064d4a6e0748116a53315243ed87f8a52f19fc2f384fea52b0cac15782fc8cef219442b90af0e36177c33b8700a5272ac42238a9ea52318cc387528f8d8249ba946c3f50bb94a2e0d986b50aed4a261b18800a50f0abc41a52858d5e1c12417c6d90c9e20ba941c22504c54a06112828aa4ff159c93ec6bd0d4149ee112860aa4f306cc1675277873615ea93ac1cb05dd49ce3578700a4e328542238a20a0330d2c80c479b865e1baa280c47b0a011a1e3cd8686a34f1af48d3526f8e02416438d526d8db61a82935c6bd0b1149a603c8024a4cf187c38052658c861c7a931c10b24c3136c255525f89b6127292ec61d233d496e09b8114a4b3072c2c546d18aca1b4441a52578d621c1292ac7f70dd5494e3a1884ca4a301b403484faa49f042c36984f588f213d2926c6a52301492e1578a06a197042c86552498c12098a923c10b0da6432a922c13d0235490e3c88686a483051c27d923f80ce067a91ec145068548ee2a492398e6a211223ac06308e948de1b090aaa44b04e408a51c988f247228a0c6432156111c9129140a46b072c3178590a46718748bc881aa463416c40d522f880e4822916c8610e3548ae1ab870ea45311e424e52278e3640442a452258302152a911c6af09b21c144278548a4430f7c105921fa206115a19fc6c10d4a0cfa90ec85f243742e438052198c2e) (q (ReplayFast.packedGroup 6 0x52261f884f6a90f18c4387542d87de50b2a42c03d024e1cfa935c1cd24d6073aa41c06d00ce19241554003800602a2140c22d0502455aa40c047004a07c408a547f8192464aa3ec58503a151ee314866ea8f347542e954778bde17fc12f5475806e033c213806f002e0ea2a23c0cf288d408610e9020a8e70224043860aa8e30ad4012546f8046073aa36c0c908d951ae313860aa8d318741fe8521083548a62949228a8cf0fec20d507ba0f6196aa32c3e5078d0a3637c864f0e4a1a4c3054285851a17fc142546394d23fd457954618a22144c23f8538885f10bc219862d1151517e42a911b0af551760629192a8b74fac94d8512a8b311fc299850ca38f1b3c26d91c6a8af189c10e8669219a10b2a2ac6a524853f166cb8fd3087a3f12a29cffb210532b61dd85b11959514682693eb0d41513e2628116a89b1d24a0b544b8c46162aa24c0210789511e21380a0a61303c49845445882e51060399440a88701a4032819ea88302bc047543f8c5a162aa1ec1a103b950ee01783d90e8150e61f3806ea86f15540cf5435857e0cf2a19c65108d545761f3814709664572a18c411074d2e1603a80bb170a506aa17c0c901554fde0a384fa84cf0fd49fb425d84ba17dc133476b821a1dac1e053f7828e4fdaa16c5850bb150ae0a48342a8530524a04542787de0eaaa12c0c50155508e0a4942187ea13da3d7c3e90789130e26187aea4fb0acc93e541f870e0f8c1d3541d87da13caa0dc0bb082a023aa0cc0bb082e023aa0bc075011d505610f806ea8274d2408b541186220c64350540f87ce0f12a06c0e1022d0c0618583010d41502e36c8728a813087c1a2540787e2155c27c531980824c62a02c00d002601ba005c00b002201baa01c419011d5006031806709f5419e1f89066a7ff0e241d442e382020b6417186a080fb01f403f860aa7fb12dc9fc53fb87e204f425b84f2a6070fbc98153bd841a4ef29e0c62927814fe609e929aa7ef00c4065806ea7eb1a94381530f8d9a0d7c195910120e52c761a9930e96270e2c1d6427984f22c742928b1284f3147c58e426d84da09e4305474f819e108c03f80a08127024c3a792bca7e7036c16480f8a7e3160c17851b5827a12dc08b477d834200fc8da41e18efa07829f7c06700ca0eac9f6c02303a14fae25f80ed022d4fa60749064a03f019c80f53e783f206840dc53e5843e085c2c553e388e611b49f0c627086947961f191e4a04303548104c0d981a16546094c87894e30ba630c081210d317e6308c5f190e0b2c60753df9ff61c6a915c6330d1a48aa9eec05900aa13ea9edc73707054f661f884faa7af20243f64cbb8ad232ec1cd8b37224f16bc5984cbb8b7616c41cd8b2e98d732ec8938c6aa7ab0b2c95e53d3806a00c413253d180ea0232979c5670ada4bca882c14309f531866308c11058a302a630c2c70592318265dc20503fe3172640c1a122092f9605b80bf17c931de1708cba98df31bc64081fb18ed31be10481ff18dd4f3e60984a718092926035806d0689291e5238a410b5e2922522ca3f0b6229124f8c32f13e132ee2b3856d19754f369e68b9d0b762e929e6c5b10b6a2e7a626c57318994f2e349869b0ad215ac1e384d0a793333c65f86e519254f1e1fa85d8a78b4f142a2854319714f166588541195d4f0e2b3856d043207429e0c2a90ce14efe2b3856b07554d0e1f583a8a60b0bdc60f52c987d60eaa864c14900de086c864525985e20a1a864c21704c141063a287309977085c0e84c8398b6324c1bd8c82985b32a465d84a7185925a6150866c926f0354239475b86ae1ae438745a182aa054c01244c98c761b04839438f8d7a4962172c03d05ca34fa189c5ef0bee0a2a172c03f1ac601046c5831309920c346b885a10d7a0e3c6cc875b07d20f8c6d282e51b0d1d6e35e803f1ac601046c588a91b0e25a46d282e5926e357c24b82e51a4d16860208d8b0b420e3c6cc45a1a0ae349c0208d8b092e361c1f190571a4e0c4c0208d8b070e168445444c9862601046c584c9097236643ad90411a4e43246c3838711521af42d0c5810b423692864d0411a4e01046c584c90972125c6cc506781a611b2820c75b0082362c26484b91b320c4c01f8d6320ae0b9417186bd1abe35c44548d87126e36944b4c213219124de372857312d122a61c383aa8eb701046c584c9097236641f18d870926367a264c0411b1613246cc875b00d60f8c08c8d8701c2125c693475b899236640208d8b007e358c8208da5023a0c4c01080e11a4e168435e83ab092e361a2d0c313007e358c9a18d710dca22a424b82c91b0e357c2c383aa899301046c5813d06350c4e0208d8b06260e3e09e84b906370f9c27b4313871e357409c803f1ac601046c58c0318020c4c18d85a12692045218dc03f1ac601046c58c0318024894010801f01d607d4260806d07910c4e1c78d5d027200fc6b180411b16300c600831506360c4c18690550982045a1c7c03f1ac601046c58c0318021d6c260838f09920c541868d7f06e235c2264c0411b1630043ad8c03007e358c2d09349023a130626084c90d411d6e01f8d630eb60c4c49b92c91ae124de1bd83711ace09bc6bf475b841e08442c7cd6706f635c2261c75b01f10e3e6cc803f1ac601046c58c031802419c6c3838f204e41046af858f1b4a15cc49b84db12d1) (ReplayFast.packedGroup 6 0x17b486a86530835560e206840b28e200940df82e8ab03186c2ba557f86a2027c99f90b2991b0ce407f811102950b46354878d0fee4e2416886eb092a32322b2c5650c8217b2424c84905cd55f623f86a0a5471474951504386a21af491a838f039649d48d393e507de097404d9042a9e3008c1d194f0aaf70aec0124cff8d5233fa2d4c6dd0b5154263549508a4bf11e492f55758c7a55d2abcc39b0f0155de1d58436a9db1b740f98322a6bb4c4ca768ff4a07f18c49864cff8d8a40fa67eccff082633f2405c0690bb91a0630a81b30b764d742bb8681101555d62248656aae718f42dd860f073611243c08807900e195aab8c2912adf0894859556da5ca05b2ab5c5d51e8d55a60eb8329063d556604f8dcf2ab1532615a94c8aacf192c36a85a4aacb136c24f556381c604029c4c6a9271155861f683a6aabf042c718555d8726532a3e2c3bb0f8a2102aadd3b92a3138ee29794d29b9f0d440cd80ff2a4d373671d8dcd1b9d556631a85ff264e4d649e981c52049532611394c8aaaf17d43048264aaab3d341c98436a1df0894a8c8635044a159c91a81cb21dd54662b3862f246a5464a9d5553a5ee05c2aa8c2950701553e11581ef035910be21b83e3085d5536a5193090c1608b40ab554ba9ee055aaa4c03500620972aa3c6a9073642549ab8780aa8b055c0718174aa87193c1b28ff0aa834ce4a9c858aaa7f48d41c7927d071654e2930c6c524c154f622e83aaaa7748d41c7953987de0e9a595c6130c1e2caaa9bc02102ad54d60be8382a4eb1af493a553387363d32a97c5630ce93da60f7952e9a033da420a8d00a063189c8185531a28e0a22943c6c7250d54be36d9120aa5b0334050552b89b62dfaa94c1bf04c93d760af82e104b935de1bc8d7687130e242074e3b9b9e125424c8f5c9aef38ec0be8d76a943528475f4dcd9b92124c6e654a1a94238c2a93c09f02e954960bb8e2caa4711ec1ff8504a16f18f485b552180ca018c1a154f38b6a1962527d4f3149e0cac54854f3865e53caa8fcbcb17772eec2d88bc2aa3b16ec5e2442b884a10ac305535d8c1e4d7297ed2fd25f51e4e3c9883a9e9b183c2dd951d0f01371e6e38f4caa3b201c32c551b8e862012a8cc3890c15545e2f795158bfa10b27a5c38907593d1e10d83429b8f371c24c84951e8e3d2ca89c3ed075554460ba80cd229d543e0e18024a9f753c4a7d83a6aa1b0e241d3550b80a21ed422a55098d8a136c375550782860402a82c04907860092a81c06d09ed540609e8116a53b1b7494e54ff8c9a07bc0d693730b49373e7b78dcf092e3d7aa7ec0d505550a3e14390d3051d40169de9004a9f753c403683ef039a162a120c615048153e621b8433006e424aa7ad4f5107953de00e8488a9eb1bd423d8832a9e70ccc4fa50058b1640142c851c78d52471aa78c5912776073285dc36121754ece1af93b2a9df193436d85a50b5653b610f83e90bb953ae3148670a9d33c0411e8d08a9cf0acc0df94daa9cb07cca5b8327063e0084a71c13b022d53860f986dd26260c7c2d683290dd14d8e326828726c61692a6fc531231d537632482a10c5219b412f85ad035e5352a6dc22b03da06b2a6cd3131fea0fa487ad0f52072144aa6bc5ad052219caa6ac6170d5a15da84ac5bb29390ade34f82b7212a1452a69d4cd0b42143c288848729a3103401254cf83e206b2a66c48508161432a65c407013e18d421a549d8d8e5272a64c1bf0359458e230809f267e10dc8b1881ca04b118c81254c7a98e1a7c28654c78a221434347848505d206fc2d054c5a69e1b041ba94c38b7653069af84c8a97f189489186890e1d52f610f85dca69f18ec30784c90b764d3aa5dc63b06920a5498750e18c9a4c4c0f985ad21c152e611286290c1552de7fa87af262552d635a85bb295d4e3e23f938ea9671c4c38885ef0d121c9a41fc7130bea20fa9c3d3870cb152c63c28858a3df47bc839511188ce4442a57c32d0d8e1ba2a51c60529454876308921ca93f1844a4f409383f2024a171c14105c54ed636093b49033145c40c535b8d6a4d6a8d7c6c5235d488e2929222a4c71b4c93153b986a24ee2914c6af245151563609454a6db190c9b6533187ea4cc2954c6d3255152b637e92c6a2331acc88c4849841a21229d9c63b276552ae312949aa8eb0faca3a53f382564fca93ec56724f94f560fc93d4a68b07fc9a248518a3e21428dcc6c3237152a61f684f68eb718b43ad548f819a523aa16c219285951f610c947ca61b0d549865407828e501aa06c13728194fee2a893faa0cf155c83352bd83f24af23c0c60f0f014cf60a0933c90831904420537f8c464dfa97cc3ef25f14bee05792faa577085495d52cf82764b3a8cec6c9233920c63648830905b1b2441642e580760b92454c3e31151529e1f693bea63f1b5498f52358d7a48d2a52c3e52291414e1f19052a07b00d481e54a3a61202240ab54a182fa35ba90ed21d276551c615b9470a93f47bc9d9549d865e1ba2877d325084a09827fbc09f0ace101c7fb84350c16054c0aa83a321dd4a0e1509282a9370d5c38953b98d7a072c40e93b90452089c01282b701fa0bbaa4cc3572045525ea0f85a2a92b1b742d5549387ea13ea87fc21b21fd52461d4801d0141523e10a824f05555236419879505f550fe1d3943f0755522e1ee80c10e61)))) (q (q (ReplayFast.packedGroup 6 0x511ab0ac1e915c1584e81f960cac233e447c484971bb1583e30f834d23dd58360f48ac915be4854570409180e602bc04856078c9252e2afec3ed09f553d634784d49edf3b9c7bc837b1e7d319e27895fc873f2b7c55d84791edd07a60f4882f18ce5814a7a84f11576297426d832f02160e7c7b954f5a1d653d2b02c40728b153d655d8aab238e2b629c4c6d70a661ca27bfc4db1f212a0e37c864f206528c677189f39b3205f4731472d8a1a1a5439641e983d258144178a31159227cc56f918929e928c64f8833d0d52324454186111462147c7bf8700a50f28049438a5c94631bc44f88a7b14621b1c157931706962e0e9c4885295071bc44f88a3b15060d2cacd8853170527ce0f48bad231227cab02d03f15be319c30886a915922aaca97c51f22f244da633c1e915b52e0e354870527ea147c3088b8283d358143239607297a13c420381e90c4e1aa456f91730e264624a55868f15ae26748098a01157606cc0b1847909b610cc21a845f0756008c0e98c672a5d582e22f83aaac0b07a4b0256098fee33fab03c1e90d52581456486f508f654be313882f15be280452e86c70e264624a55834715ae54bc4ce56058c4e4c3456f55ffa3120eaa1cfd2cf1cc507a6323839f297a13c40f4882f2bfb0cf44f895fd1ee552f629990be83d307a41cf534d8db21c9a7b7c6fd0d522aec26d936f1ede0d344ce439f873e5804a5e834d26990e7eb0094bd069a0e7aa5ec6a9297956761a58a00a97b3dfc382534d868e0d2ca46898c9eff21348588f7ea0972aecace8a009eff52f45644e7389b63dfa42ec7f70fbe136c9a641e983d20e7e4ce826986a252320f4c6a9240e214c3fb87df080e51640f486a92bfe29720f4c40728b2189c32386f90db20accaa183651ce6539441c92b52c0605540a9850910ba421c93e81e903da182c2d0826907220e7c2ec866f08ca01bc19c904b0206498455d5603880e404c86b9587890a121cac3860aa56b018401b803100b64f8c95a534da69a5422b00c51f15914d36194934d095557fe3cd95fd89b62aeaaebd2070e0218744d754bda26e2aaaa46c2a12add2e7e0818b9ea7b70fac1d7536f95be29743829185a37e1e6a5d2ca9915ae2e941cd95d69edf2974354879b107a1f4c85c849d072648d45d2cadf24322b5a5cfc32920952dc628b91852bf528869ed884693e718c498689f315b6138c5038333159e145c5108f6e93b327642d889da944316b457285b126262bb24f9c631261a2dc427189f30d522b945318acf0ac61bd423d8fe093e7138c3548a3513e61e6c41e87e92bf628825b8d59f0d522e0c51d8b9f15061bd423d85630d8e0abc7f0936f09b620ec5b8949d23721b5c2d68ba50c9616940eb835d29194e9697b82849fc357f43cd4f77889a4e94afd4f6f9ede2924af494bd1fc11a0619986809edf3ddc7b7481d844a20727bbcf771017524c1fa880aa9eb1aa45008ad714ba52d415785630d8e53d2afec83b26df1b1c9b755fb8a2e4532afcc2b301fe0ce417555f78c96168a93dc633245649eaafac3ed075d1f9e29187e6abe720243ff51838a46138c35495790b76460c88d867f10861b9a8efc6c7065e477a3f3c4470fce206aaf1c6132bc6206aaa0c037006a16428efc6eb23be2112340c3490d01543ea879540a3071aa41cd91832af157c60cc835d06fd57be8b4901da03a206a4f8c33313e1563e5648adb15ae55e4ac5d58f1009442635487d50fee1bbc37585ad0cfe44242c45095abca1aa4ac58a99153e295454d819909c648ec84a558babca57b427181992b162b9488c8aceab17138c35484530a9e1ffc3fe911b0fee562c3cdc6c70f3557b6af68adaa23311ec88c55ed94ba551c56b55eb86660cbc4f455e9949246eaaf2d5e50a46147456455e7811245440ab55e59532145c54b55e3a7ae42daaf0c4872025577e230922eaacb11e4ab2526188f24982ae1c2b32b854a061129281051e4bdc0d38260abbb1184aedc6272bb3101c21955d790a61f5424e55d58dce124c2ba55d38226120c079537ba1aa0e6c9bd55d18b924c4aae7c4db19fe5736ada849cab67213485895b2a0c70ee483155cb8d5e48c69188704ab93453458655c7865e52741be85ad052219baa9ed05b24311146219953d08690ade15b86010d410e5e1cb8450856f0ad415b55c583e62e42ae1c351234d5706a3886a088a3114420d55bf8c6a027c977837d035e0a4413052ad87be4ab29b1c1ef26c54ab605d9365011d064608586d3255a0642712c1771c4956f61ef873eab771a3c28955b98b5a4352adbc39b28cd56d62d683930b1156ce8a68ab6a14b0cac85255b18256127aad7c3fb0bd956b60c18d9aab571b9c2468780ab5316b498955a7808e01242d555a58c120982a79c63929e5568e28f9219109a42c48a68ab0ab430cbca84559f86660cbc4f9559d86665422acdc6c72b3548ce28f86af2465566e1579388ab331abc568851f2b2f11ec380884d2162449455953658f921152852d207214a4d926b2c62f0b190ac60be8d6483bf0bf417f82b1007e41040ef55958c5a1622ac9c02b005e128aac8c5b50d861ba2ac7d0b110354d961a69364ab1b4534549558b94aa55e452f55898c7a1962a6dc2b929b50af601080230579561e116822b0049561622494668ca70e6c359856307fa1474309911b0f76) (ReplayFast.packedGroup 6 0x469c91a838f0c5e54ec35e95410dba0cdc19c83a10bb6005c03782a9208528e6417961f10021bec36f847f24fa07a451c8a9917420e6c5d186df24163e9c7de8f79283e0ebc18483ed09a12e8e16786a90a522ecc36094c50e362eb443186290c920a8488d95b90cd928e616783511ce60b3c1a8882f10021bec23f86df24fa07a454c86df100211fcb0f8f8517420e6c7c4941f26e20ebc1f684d1061228e25d0c6a917422e8c294927e974b0894a6e4a3b83d22a643548529157611e426d8ba494733e447cb86e51ea5287e304840b081a4f4c01249f19476112450f48d98dae14cc86146838dae1a822c5d389206a52f2273c6250e190b3e273868306aa319c1a382cf250e0d9cb0f89f1067a322436086f313e228049168a5c859f139c34183551002319c1a392870d82267496e815502a6587cb1086c110021bec0f486a908fe1b7c46d88d91532280455590870666190c839886310c2446c3c687f714721ba435c862b0b5a1a842c582ad035e0b3a96ed28706c24a1c36084e70d060d54b1088010d06435c943899d0d82139c1aa86fb03d21aa423f86df0a2617d4205871b10c6446c9b786b925b94dbe35082b929f64b7651c8a98a50f319c570500b8c86583a341cc672c3e1aa4341928717651a0e633961f03d21aa4341900b2bad1a0e0f486a90a522c8c4d786c10d054a1e360960ca4ff1874947500b909a3fec9508ae098cf20bc80588011e8a319a805c4e706aa0e7e4178f7f073d3e06aa0950e873f07a454c8adf0a520e7a7bfc8011e8b14cc8c74a398c422b5c8058a0091af14ccaa1485d88fe14cc28a44e7933a139c38a885d14723dfc52e832f06be235c15f833d06ce3d1246bc8d710b93dfe4ce885d09ce1b04811871115ae1aec500935b0b5a16c4af24b53806a00cc177485d89ce1b04354899d15be217452e835f2b3a583a42ec4e725ba1aa40f48a9915be14a48bf884d1ff62674360836109922d4c42e4e7389e23dfc55d4b538a5245fc42a911b0c42427456c93132ba216b4a4b485d975a583c3218b528d072c84b0786431605139e273885d15c21a0c4ce8a398692235eb098a008d0707a454c8a5d065e1a0c81195ec8d071a0ca1a8f5290bb20bc57046838c8e28e2273c80125ba58a442e84e706b61a0c9c48ae08d071aa456f8abb0a52136c9b744e790ba58a457092dd10021bec35488d715be2974378852922fe1b1c197936f10a6216426b84db09d2139c3cb87f70e6e2aeca4e837f06fa1b5c23f8533041202f4267810305fa077c3428683055a16c4943927f15ad2dce36b939c90bb58a43548b7315be14a48bf88530fee21745708e731001217657082b306b6200436c95430a66539456c8abb0d8611e442e4e73aa8614cc8254b73ac52200496e8b730a523e041b28ae096e72eccaa183650a6613c47398b72ac5307a454c5615a34a1c6a19fc47b067d49de3229276ac271aec388558f8d824242400c8012b1d57969898ad890030d844005091a122206aac7cac91002563cacec6431555563e0f48a990d8246948395497a1aa2b5a51cd0230c4a4e043878f890d760e6c51c52778b92525c2c447bd8c320e6c31286f70c920a8493d822507f24c4413181af01161ef493b480190022b82a8dc6192a3649da400c1e92bca200450083332a3320bc19e8f78900354641aa8800aa3320040f486a9204657945648a9915ae563c918c61907360ff4323862510361fb488d87bb246243529c0d371075e0fac33552318b5a4e0284ac7ef10352006400834703d209e43548adf159248c454c480195c2425440094b9ab3a2b7a84ac801105e52e496e86f903d2193c1129519212952e640081e904f2191c96e86f9198a52e415093111e7e07141ba83791ef248f4773520b86ee0dd47738f3f21ce01ac07f8147075e3d566f68fe3092e3ef2400c1e904f23e4a3adc861100107a63ad920b13e20cf40f486a92c2a1bcc360961306be4ed438d886106ce32247aa962789164a1ab0ec4712a45584e3ad8a5ca45b566c91652b58c8641ca905d6150eb607a495a84a509b613c452e835f24154ad681f96150eb61aa4b098a5d15760d7c360847f2026587432892b52c1941c630a9070a7bf4f7c41d5587a1ae561c28956258dba4482b11c15d1dc5588638d88610fee412ab0fc36115c1398e7718e6302ee3a823adc1e90eb613c455d84db0a723f92b0cc40728c1585e31d861123dd4fbe2dd878109261b9a3adc75b08fe07a4354901315c21b041b0961f0ca24ad4b06903f2c32585a95ac4070c6a532c04f9209256a0fac2398053053e089413090b306a24fbc1d181c10b41587e35481e90eb62b84360961d15b61d6c23f81e915c21b0480983610e3621843fb961f06ae5232b0fc4070c624ad436086a90c9240fc318815302aa101c37d88db1402421c199860b0dd208ac2d685a126262b648dc8ad70d7253c2b0ec361080e5834a65920907d64efc56d961b8df61924819560d8e36217c85c899d240e2b7a3add60d0d521d6cb098a012c3318c48c4871315ae0d5c340899cac2f18c48c4871314720d5c9a7829513191d6eb09961515b60d84500960d0dbe192419986c10c621bdc354920110c2219c3c687f70e6e1ba42d6931315b246e456b85670d721d6c2c4858b204655340d7834705a60df41bf80f50522064c0b6866f0132)) (q (ReplayFast.packedGroup 6 0x44bc2d682af068e1aa419786c706ae26a483792ef0f161e44423879b192a32442458742a0df06bc0d9906f15d544be1ab89a9225e5a7e8c48aeaab37271c9c789d09fc352d41a386a905e60cf41978aff0de232447f08a0d158e566c42992ed20061c140f48aa50a3e4e3c56a4fe18de21aa426d84791fc22832a5ad4b505e60cf41978f532d3b28341a58afea96b52d450655f1865e57c2a5ad69d20461c4c3128af9296a2baa33ac3490ce95a7683f8aa4ad37535488a9218acf3189cb3c5699844a0a841a89360ad2f0ff42f6569589be1e6a96bc56725ad40ce37d9032a9e318b4a7850318df640c295ac6cb256949b637d926ca54b1acc9524ba38d5e2e8a86ac6b321a92cae3088b2aa99f0ae4a67528b8c364a2a8dbc3f5236d470635691c08efb00b43be569380ca1772b48c6270cd94d5e30d85b125164d5c8dc568f8c325522b46c52f2d161c34a7286890bfa4dd2b45c52f0bde17d4b44d3752d0f1a5428650ef8c920a8487756858a6242fab41c51f0a522c62940c2a125015a0634490c2a93718cca4d55f78daa57dab3fc461086610dc9938405284e4eaab3ec649275559ee203863129c959e62308670acef189c33594570ce159d629886d720695906230962d0ab2066cb20567388c258b42ac951519a159c6196833d1ee559be2979212acdb042c73050358e4a40d4394566180d65982b35c647275547d636a91f52bed59962da85b1147d584e1aa9612903f1fa440f52878faa1fdc943565facbe4862aa0c62b2a8155261cd96649473552437d8a38acd3124c6f1566780c611b2b2fc5b12cbd59962239466acc7183c9c2c5bb27264e14763566180c611ba763c63d089a195a6bdcec702fa35eab2fd1bf21e5597604f825cacb718ac35c84e30d521f543fb95cdab9a43cab18c6292c0e089489682a1228a19b4338963126215966298937ca16f184c85b565783321532b2ac2a128f5594e3128712abdb14b423f95ed0e1d5946150866e92d318a43248968ac9f138c354879aac9b5484814564b889a196ab24c63b0cad591e37d85690c9a40ca633c83d107642e47fd8c66ac8b11142a355af8c3a56baa57c6ab295d4e4e3539392960b11342298b04ac87114c507564189ee5456313846107ea0fb4a8a93aa85fb0cbc17e563f844a19241508286ac7b16d4420563b89c607a2245c48b1ef1464628785110d1e4642b1cc14302d958de1128288ac6b09440a4855c84a31574a44855e848b0914128860aac670b840ba548b8cb2195ca4586e6ac630864888562f81c6541a2d3c6450b4d58b6230855e8eb70d8c3ad562b876210fab14c099081210cab10c62d2126588401254b5aaf24d5ca5a56278db6133ab10c3a308594a1e3549286ac3f57848d187dc9f031af47c054358fee1aa42b19434ac1b03d41735435a86a20d2936c56924d94e0e3269382abdb1a2426754e5a9ca1c32af2c6450db617242d155e18d8e136c86553ef8d524fbaa87c0132a1d575e314866cab9f1aa41cd939cab7317f414455b58d1e17d4289475ba5521f7c3ad4a3994723fdaa4fc63b293d56ae08e90a32bc1567632289f0aa0b54142d555658d525592abdc6110e01543e02a8100a4a7158c9299218a9f713ec26846ed90761bb2936c47f24d9521e203948729cb1a3c28654dd8d12448a8f8c3fb0cae47c421f480187fe2002a68d349023952ae8bf905921054d8e1159362a437486c41e5497a5ee51fc219521d8c764872a1ac6a90b7656aa9cec5bb271a1e028d4c6a923514dbe2da8596a5bb1b0486252d78ad2174c667528788f2573a93fc6450dba27c293ec4db08f21aa43ea87f7094256d467f527b8b76183c36086a910c62184905911b0fee0b062bb82c10dd148b60ad8432a41716ec2b186c10de61aa4431886122361fdcad58834a35f40f418e504b8c921bec3139602a08711247d04f7f8bfe098a2c4c6230b1139ce3148260991307b418f4c67a5ae1c025d9c4db1f492eb61d1839097435334a68850c973b05542068514964318242fe8ad783da0a3a52ec6430e2d28e62ff90b2942716ec5ce49f18d8a136c23c87df0fee12a48f88cfe90030eec8d747bd82de05d403d8156873f550403742d196422d5c2248bac859f27c450941e990022b7c0f48a9905a20e7c167904b1086446c3de8adb2af228e23dec8010f7a2b7a400c1e915320b441cf86a9174646fc82547bda9560b3a168c2cf1742200452e8f7f15c20d7c37986c7073e07a454c86a91556190c83988610fee1e6c168834720462b5caf685632c4e1ef2168cf7f15c21bcc1cf8a011002297415786c7067a0ccc1684ba19efe2b84379839f1402200452e82af0d8e0cf419981e915321aa456f834b174632445c14a39a9322b5a400c6df073e280419981e91532200423f82cf0d52235c5d08ba315be2aac5d98a3915b6408cab98ad69767200416786a903d22a6446b839f14020ccc5d08ba306ae2b7a5d1c52922fd2e8657086c110a621343fb8ffb0dd216b49898ad92c3e1c6258ec2b92af528e631986fb044a1924150927b228a097c1318a3905e228ee97b8288947348ac31986fb0d72070435082bb143d0e7e1cf8b1d059d0e7e1cf8a3914ba1b1c0f48a990d522b7c570852922fe0d7c4268ffb2b3a41ca51cc2cf163a0b3c40086fb03d228e45d08a3b15bd2e861a882b32a7e) (q (ReplayFast.packedGroup 6 0x1ee659b88190c2e2bf45c68b1f0a520e6c5aa95850c7a11241fd87b90f6e1fd43df90d50b5a16bc5d58ba6971b596c57e8b8d0a522b8c58d4b8d95fa2cdcb2d88190c2e2e4c5a68b1b0c7a11241fd839b28ce1ee43db87f50f7e43542d685af171a2eaeb1595f697272b8c57e4b37acb6206430b8afd166e2e4c29496b910aa1eec5b1954915c62eaab5cc52924322062b2dc819275a206c550556988f6145c30b93a6aabb11ec28b93a6a75b147ca9e481990321af45734ad990a61fdc42a88170d861a8c34886890b3255a437448e38c9240c240ccad91032238c0f4955d13aa177c97686c109c61a8c819871710c21fdc9d64213a45e532c6e7845d08c600dc45483ab002e556403785ab0426168aaaec819109a3fec9afc6c12401238e40c86c10d7a238c4268ffb0e2e190c55648e390321b0456c91f911c6193435e868917462a6c565938f157a2ab484189f110c12066471935f1032483a933c3e90432177240cc81903d24d7c56c86bd0a5e499c28f8acaa4cf4d7c40c81e90a5e1af4565881903d24d7c29888e30c962b6435e8abd0d461a248e289f10bc6214c38048198d7a2b64471935f1032499caae55798c222752933c4e30a4a192c3518689155a2b2c8f1853315362af44f887fd10a6151c9338445245e267aaaec81909c62b6435e86a30d1e2b2c55691e324262a6a40cc4e310322b62a4cc6650c15514e1ba8658a7bf46fc5d1527b813e18d4b3f4f4d8c8e4dd2571c68f0d1217ee29785fb26e9238e57188e30d7a2bac3448bb98c9e1c9a571c8e3177207a456c86bd0d122b8c575864f2cea4dd44d08aad157a20045654ae38d7a0d9457548e3977207a4571835b0d822b6435e88e30e32218442f87df21722e8c54d91f915964e3c55e847909b612a41dd8aac95c72ee40f483611e9a1b0456c86bd15c62b2c38c886110be42e45d18a9b271e2af423c84db0eb62bcc52f4f4d8d8247e456c4bb99e9a2ee493d935f8d7a2baa93dc6a315b2149427186c30c7e1c5c819886110be1fdc85c86eb06ee1c125dcc6bd17721b0456c84e30a4a489a7a6cf4d2ab913d60cc84f4a267138c40cc1991031430625b84f09e9b2b647a688570e6a138c8cc4f4d8d462b6429284e3177e1af456c85250d462e8c54d8ae524ce09a44cf4bbf8d8618442da93a0973f0fc449b4af38d461a243ef87f709562e7c3754aef829a548a56cc6bd0d762ba2557c86310c2446c3fb8aae953b183c2dd8a9c959b514c41d4abf8d824d7c96e4a9d8cb23d3441584930fee4e4a502c5b50b5e2efa11ac235083d26864718af123122bbc57186b311c62bc44d0862521822b64aae8af30d820d84950886110ce1fdc39b870d0e261aec1a38a0506663ffca8486e922660df426b8abf0b5a064c148855d0ac219b429684610c6e2b348488a9c95db49ec96e4aaf8d824fba4d0c8e315e22bb4aae8af315de4b744d08a9d207e281493d918915c52686aae8af315da2bbc96e88631012446c4718af12af22b8ca4c89a12d522aba860caef2aba2bcc36084e32182238c578903f140a3ffc1b093dea44f06641b09226a183066454e96bf0a4615243fc8ffb21825576b5e8acd2aba2afcb5c8ad909b2238c57884f12cb62a7483f91730d1e404c0ae9334acb7557455f96b915b22abc57786c508f2238c5788523223e0fec22387fd23ba596ab5ed55d157e5ae456c84d90a2e13c47f1565bacb62b8ab5cd55d157e238c578968d159a584c8c4949b140a2b8c4d086b703664ddc54e863115de1b14340935b15da16b4230960f8c8e19aa9bbc81b26ee4a92aaed4df0dae2b64aae8acd0a6658148618a9d08d62bb429184531fad557655796bf296b57ec85887f92437145c8b451ff8302367a819c5250d5e138c36091fe91c740cc55f8a6115b20664b5e8a9d11c24bb44268ffb2436238c566521b880e5164860caaf246e2bca471d3b115dd23865308ad903321494b5e8a9d11c2238c1a6834b134228149dc8ae32432213485890c1159a57ec55750c18c2e48bc22296b8a067298456c81990a4a5af454e86af08f2136495390e324461ff4566834d0faa2684aae849c94c3486c55f96bd153a1abc4718a6115e61b2c8fc8acd155e420c321885f21720d84b0789a1245e532c230845d277e2bb43089317248628141a395592065298690d8abf2d7a2a74a5a8acd2cde14bc243882f023a430453054b5a4362afc23c96bd153a1abc28f8851107a2abc9d3860d0c222bb423086470cd616b467f8aeea4375af454e86af271e52d4566847b2d822bccb2c8aaf15da486c9d356c1ad7a2a749c78acd10a2217c91b8aaead7b2e8c42690b12d7a2b3489b8aaead7b2e8c42b8735109a3fec29496bd155d5afe2718aeead7b48dc579901b15b214bc7f4501b8332406ab5dc33322655ae63568701109e152a899c36122664a82b5bc0d105555ad600c8116ad6702040ab56b1887a3972b57c461086d50561f99414ad5b368c0be8e6aad570ccc35586e8ad530a5485b511f888e447ab53c6cb21895a9622686110a8e213c38056a38d821c5ab50c63b0e3952d6294851f153a4e3c566521b8c1e18445718af10d7245ca8fbc6a90c22147c90d8cfe990307e4640512f9e7a371424b8f36a0df3b4c77184971b793f868dc85b123ed211e1b98f588f230334155448b941a3f84a5a82f3067a) (ReplayFast.packedGroup 6 0x57ec2388a5c957f42b48d447b983e658fa2bccabf0af2458c35d87b910be1fa48a68ab4957f15e48b1843929da07a440c86bb0d462bc457b8ad325ba16ecaa4920b157e218c43084db0d0a446c3ea8ac526f64e3c5514af1a2c610e4a7681e90d821c5440c86bd0d761a24569958506c22a8c38d839b10c6218488d91a921aa2bc42d686452b3a2d742d18ac505e622a429683671f3115e68b1881908722abc35d8af722c610e4a7681e90d764ed455184610f721aec8b193b515463da4179881908721b04351946710c21fdc431911b0dce5754249861b0af2269c0d783512aaf027caab9208ab0b458c35d843929da07a436088190d124e3c55a8ac50c86297426d8479195a2184ace8af0a76b458c35d8f6905e6206421c86c1156a2974431911b235243542d68b5c9ed3206421c8aaf22c653b40f486bb276a147457b8ad311de23cc53392890eb6218c562911b0a5a46a486a94d315e216b47b453b5903210e455791630d762bdc9da843922c61aec3518a67251221843fb949d22c61aec944885f0fd221843cb88630f8610e41b186c110321a242d685b115e2191489085a303ae2ad41d8832f05fe190ca9183ff0306110a9dac43922c653b40f486bb15a6299c551938f0eb62b12557caaf25b9458e21c94ed03d21b0438a88190d46185c8fc96b92d7e5614294920110c6218442f8aaf22361fdc85c95d52276481c2d6834706c2458c9da84db0926206435e86a30d125af44d083672b521914b2d85a3152a22a42968f98a2c720643518a6314aa458c4c856bf8c2e1b042d890d910c6218442f911b0fee42e4aea9218ad735ae421c86c11032185ca7681e90d460d84937871b10c6218488d87f72baa16c453056bd952e2b3c8b1899aad7310e440c86170d821a8c98985ad06c249bc38d886310c2446c3fb95d4acb74e3c203846124122662ad4ca9f271e2b02847c63b211d561621c86c110321a8c30b836124dd552636092dd257e4e4aa76c43929da4a2443087f72c9d410682081e2a9db1ee442f90b910c21fdc21c86c110321aec99190f328cf16b42d88b5d93424c4c53347b9a6be10e621c881916ba1ee489d884d1ff64e9e91b8ab296c74164857443996c62d741a683471032185c21c89a513aa215488d8ba4a647185c4ea42358bd608d28eec51f24312e9e28f8ffd0fde19da5b1c7b915ba2d7440c861708721a8c559923710c6217c88d90b922762e8c1a38b6329591ee63dc8afc969b48dc5a647b99566477456e8ba710322d7430b85252432215442b87bb0e6a55245688aa10d1e066495387b8974f2acc40c8ba716b94776559881916ba47748f3c51f243221348589136a3bb10e4344864726ea2b428cfc6172a5d420689b851f233d2d8e8b18aa0963f11842b04a9180ce4c8a4f1c5d90ce51ede23c87b68f7f11ec1cd851d09451d9606c81210ec91ede26c849c8e673fec91b44398d7610e457d45ed89b22df221cc43910322bd430785ed13aa2b722f6c73315ea18ec4268ffb210242ba21ccb6315a21ccc57a8819156610e43df85ed0f6d1efe307852907362c7c5d147b795864e3c55045ed9566420c42f90b917462a8440c8ab30d46183c31d86cb248617b41dd8a610d121af41a38213295917b6559908310be42e440c921910c21f7c431911b0d46183c36584790952124c2ba85af14c220643078ab32106218c88d86a310be42e490c88610fbe1b2c23c84a9092615d42d684ad02164c4c53244398e662bd455988190c1e1aec35184390bda2f143db8b7d0d96420c23c886310c2446c3ef87bf095a12a40858493152256a42ba47bf8d76420c43087df08f21b2c1d887bf0926477425547bf8762420c431911b0d46206430786890aea16b48f547b78d76206435e938f0a5a43c459e8f4b07363efa2f6c5af21b2218c88d881721aa210459e938f16f910e63998af51566206435d87b7167a4e3c5be908310c6205c21c8b93178910e63998af515661aec40c87b7167a4e3c5be908310c6202488d8479080e18ec30786f30ac61a8c34487bf0726479c1d891eb0b5a195c2bb8659088a10e421685ed0c6a08c44f151dd821647728f3c733210621843ef86cb0d761af434884ad0206042c548935d29d91efe399908310c6446c40c8af50c1e1af435186890aea16b48f588a91f791ede31d860f073611241fd95850f6e3fec3df90d90e2e10fc5e286cd076247767fa8a90a1030d8439948158c1e145c1cd83fd1036114c40a50178d9647e27d9d1e709592d8e39988190d761a8c57d83610c2e54bc4288b6310be2f2e31d90ae8e671ccc5594bb1909e4a9a5d5c819174f185c351952e8e671ccc57a47b9974e2b0a399cb5d10321ccc40c8b5d0c2e1ee457e86a30d1e1a24417903515ba14c4b378ac315a211e428f93a68e67185c2928732974f14cc9094b938b5e2102399c44d0e6627525c6c44d13aa213c80b47c58d9e1f125aec6bb15f51ee657e88190d761a243dc8bcb167a183c1cd864f16d211241fd8b5d1732147440d905f2b092d76392853326ea2df48ee8bb096ab16bc7d94b3781aa11ba58fd0812b091ee659b965b15fa206435e87b90a4a2c7c58d839b08a63ef49ed8fd8963f149490c88570e6a21543dd911b0a7a185c2358b1f161211347ed90170a662c4258fc39b08a64354aa48fb50b5a16bc45495f716b9))))) (q (q (q (ReplayFast.packedGroup 6 0x15e42b182bf09d21004a1d87310e7a1da43a2876d0b8220841ff843b0e5e078c371836f093e0dec0c6818f01b604320f1c54f0fb215e435e81e28e5f206430b854f0cae11142bc95330e5e18d4acd472f8a9e42320f1c1e3172117061008231034606d20f1c65904022a040f195c526ba3c6a200c947271e45344aa41a58872000433f8b350a9e214c3fb8cff0faa2154404911b0af2206415f86a3080213a449686170cb2195c06094d5040215d41cc802d24161cfc3e5845509c60692274c4e92b621bba200c5790872147c29281e9168e15e49c78b50834b185c32c8657018253541008575073200b4905943b0e7e1cf43ae87cb0eda11548468525036a127c00280f880032cd440c86170a9e1a8c42a911b0aea0e541cc94d5005a10e442987f71012213490586f10af2158c15f95d50dce1ba487984e9091a170492981a515b22a3c83e8657018200045b386e709d258ec67f86f10e5e10049c78946800353540d285c1005a000439e876d211a06d2397c6e709d242c43788401226e2552200c657018200b4a45873d0e5e1db420081b5046220825b3c455125a440a56cc43910a61fdc351854f0dce58ec59a8cff109a42c43ec8598951f1f642a786a30872214c3fb86e72c762cd467f884d216216643bec63d0af22ada2ccc579151d0bd63ec857905ea18e43208b6685eb1a8c37888190872214c3fb854f10aa446c30b86c32baa15d4373848d24a613a45b581e923722cd41cc8cff109a42c440488170fb215e42cc82f50efa195c547cb7b271e56145cb477d88721b0c2a78855102e165c1d8859910a61fdc35186e709ae206488d91b90b825354426876f0af21a3c344877d016a030405f907d16f62a3c2688ad902060d6c0c74b359032185c2a786a310aa446c2ba839929aa214c3fb8809102e482c37887d90af210e459d94ed166a1b0c31c908b23721b9ca1a86590cae0bd40fc84e901821df23ecc54f1032552490587d896d71b0c292965e8fb315e43ec8aa490931aec57f480dab1643523ecc5790d762bfc21c8b6b0fb20e4cb63963b03d22064b6486090c4e185c29289d510ae1cd4b22842c8fb3153c21c88190d462dbc0f487d90c2e4b4c4ea47d98af21aec21c8b6f0fb25b242a788190d462034ac0822513cd2036222963b03d2203439a96568fb310e45b7963b03d22dacb6486090bfe189c2a7857910321af435d86a30d221a3c344922f13ce5604406911b0fb2210c87986ef0cfe1b0c19484a1179203d48098433085a22a40b188490b552dbe5b596c90c1217fc313854f0af210e440c86bb0d4611849c7843316de2dfcb3c8cff0492210c4f3911b2b012dbe9c7854f0af210e440c86a30c2e15d488d884319fe2b1a5b5d6c90c1217fc313854f0af210e440c86bb0d462dac5cd89570c2e3da42ba87f52236214c42189d519fe07a45b78461275610ccb3c809d28ae13bc0cd8b1e9ed315e435d8b6b17365b2430486270a9e10e440c86a307264dac7b4960ca6d70e4c5cd83472a7a44ec42b8735276a18243138f6988c210b25b5d6c90c12189c2a785790872206435d86a316d64dac23095491ed2185c96991dca6d70d1c23d81e915fe185c9b58ab696d72dac40c86a3233e5522a5ad63b29692daeb6486090c4e153c2bc843910321aec3518b6b0c2e58348ee846110aa446c7b48574ad9315e455b88192a92185c35185792d9254bc56a56c98d1a238ab06d63b03d2185c4ea852510aa214c88d87d50fee535487986ef035e19fc194960d093d5b1e31384612a655b160f496c3ac76486ab5ec163086d54f628f8ad497232d848a68b90aa67101c21653ad8c4e10b2905d20b21a945d657f91dd15a9153e40c84390b6215e48ba8b612a92206421c85b10af2153c8ba9533166945d6aa4854f29da15e4a998ab68a9f2064aa48617087216c42d6857922ea54f49d696bd172219149d581e90a4a153c4ea56c18c1210b2a29d4530a955af69d68649087216b4a9e93ad2a92147c40c91dd0a9f215c39a8627275619ac0f4963b088a153a9d6c819087216ec2bc954922ea2e5c5b3851f229a10e440c85bb0af245d45cb93ad2a915ae6991958da37e593aa9ed53d087206640f4553d903210e4aa485bb0af254f48ba8b9723ba21348589585a26e2d9aa9ed53d0b5a19149d5553da2ea552440c84390b6215e45c8851f2a7a45345b05175887220642d89175134147ae6ac85531b2945d634485ad23d610e440c85bb0af245d457c51c98d8a47228bac6bd1152101c313842d2a92111423088190c2e10e40f4963b0a4a45d44ea55498d7615e457f55338d7a206430b8529243221543dd95b708220e6c7de88a9075a0ebc7e5801d00ce10f40558d9ea9db15e455294678d12192c21c94ed03d2519c9ba8a96a8cf519c40c851f23ba2134858958ca9db519c292843909c620648f0d1e12645519e35d8aa2a8a7213c90c53b583d258ec8b4480587361b0431d85bb0f0254cc402911b1ff6210c839836f0dd12afe55f871894d747a4535482d8b6220b2914c4db23d30e6c5d191e924514e2e2d8938a953b185c360863b0b764dec90c913b153a0daca62537b8c761b0442a8853109a20243fb8ffb0cb21ba41b784c8a41744545d151fb9012514a2e0c5c1040653528b1cfdb0aae3baa7ccca8b2b3a29e27b4c39308592d7685891fa95e3) (ReplayFast.packedGroup 6 0x10c0228e511cae298621e8d3a92ab1a94308863b0d822554530836906d64e1a530c9550d4a184431d86c1099253048fd886292ab1844352937b27e9251e022804909a9248e4928923004924b61bc83731f092386070925a90930124a1c48318a465a3a3c4c13b25351d5e0cc849e8007014439f87890eae000c1df48218a4245fa40ed4cf0b06169240cc1791af91f6638c908910610f261f283c88f5f16b4420477d80021bec300840d2b810ade00086fb08fe14cc36b82b710b91db634a85090e490e5624284870bea0e5239ec47b24051cbe04c84348ddf15a42b385d88ddb2e8c88a92a48dc7184438146bd8c4a4c321c6c5ab0b4a0e343d746bb8432073a2fdcd731d8605f471b459980020bbc1758217247915e671e817d1af1130e6b4817d1c55127e1ae901888731becabe4399800200d401982ec872b10342038f8085eb40f42d592670b49036e311928680030afc35188190872036c362847909b60bd437a80010c2e147c8ee925310aa214c426911b0faa1f7c3fb90b10732127424f86eb0dce0e5406e812b0b6244dc23c84a909860efa000c43901b6136c23c86c50002206435e86bb0d4615e42cc85ad0b762eec8fa87db10761e6c4178a8c8b3310e406d86c50d46136c373883b0fb60bd486586bb000220bc533457985ea10e406d84db08f2206435d91d90af22c2c397873c8af3000434486a30d7610e406d82f50c8e430c89185791032476426d84790d8a59e49d585ad0dce20ec3ed84a9076220bc13785ab0dda2a2c1dd8a748af313f4252853485eb0bd42fd85790872036c26d86c510321aec35185990dde47a45838b6b0dc607a2377cb5f161616c49c691a88b3310e406d84db0d8a000440c86bb0d12192ca3395cf23d22d947a681e90a4647ca2bcc43900021a3cb3781e901b6136c40c85990af11b8e21c80db09b61b1400088190d761a8c3448f4d1526573c8f486ee8bf72aa417ac43901b6136c23c86c500022064351868f0d121db43be81e9046247a417a87df0fee12a43739393076216b4afb85fb0dc659ac5c545fb9e9a59bc59742f5903210e406d876d0efa07a4000868f0d1217ec3b688190d4610e406d877d03d2136c1188a610eda1a8c21c881901b61df40f48853240e1a24000864b2b4e136c11891e90dc61af44cd88d324f62b3c31e82f48efb136c2cc476d8872036c26d80010d761db43be81e90fb210e40f480db094a13c4410881c908b355c0c48e14903b036c35188190872136c11884a50d761a240cc8ee3262a3e643fe881c904310e40f4819901b610e425284f109b63b8c00080db087207a426d84790d8a20743fe836515e5207606d86a3103210e426d82310d1e447c2a6873d088a189c203922d20251f6625284f10a6a06647709543094a29fc94f966c8efb00043b686bb0d123d34569476d8d46206421c80db09b608c423c86c500021aec34786890eda07a43be957327261cf441d966f0fb62e3c254926307623fd453f477d89b62e54377852f24191db640c843901b6136c36286bb2cc62bda39ec6bb29da2cca397c64119591bb636284db065e2a8c92393ab0fb616b437646ef978608c45b246e38002519c58b45bf9ae238d40be8ec081b7000406d85bf08722064377965903d258ec39796b9000210e4b2c81e92c761b8c397c8190d76166453346ef8b7e296434486bb0872000456280db10321a8cb5c81e91e9a2a9c8cf8ab881b7036c2df8ac108721bbc0f4800110321aec351858b15ee2ac4ab48ace8ddf537c00046e3800210e4b1d81e90d761a8c347879b108a066439a86e30a92148c28b8aa324262b4a371c5330a92145c56940db81b610e440c85bf00021aec3718ac529be58ec0f485bb0c1e1bbc5a78a7f0d8e4e12377c47b0a2e2ad489293d71d8d1b8e35d80db0b7e000421c88190d12193c9ba94bd03d258ec5a292d52cc5036e00086e315c6000406d86e329be2ae2371c439103207a4b1d859881b720648ee88530fee215440484390b76183c15f86a3293a1b8c0f48ec701b51b8e2df800129be2eac53745c1807e32022dfc82f0001166629291e087330e642df85748a03191c86340db8a2e138c23d87d5093a0e6424f87f72232185c8ee93b110a2213409487fb105242c48bb850109fe02fc06d85e701f21d743d884570b7619641bd86ee8af31aec55a454f86a25972274c5b110810bd6112863506a2027c6e7881d05ea098a200c63520d90bd60e28291204a5552118c6c5077619049c5421381821dfa0f1c6c520ed0696277853a831b18a494140018af2212440c80010af21aec8ba88190a9e482c2bc8aa51032000421c861713aa07a43ec913b031a0d1c2bc86bd0d461a249c79207156e26a45638213238e23820c6c57915f100063ec854f0af210e4429884d10ae1fdc858873519fe2cd40008599175e58ec8cc40018efa2cd440c86170a9e215488d843910a61fdc67f94d51012213437885790ac6196432b8291088a069476381e90002147c0c68821046255fcacd418d834a206430b88551012153c32b84450d46446c2ba8393166a000421c88530fee147c76381e919fe15e41fc842d0c6a4234acd400188722154404854f1032185c0d28ec703d2196432b80c12236535410080010d8e19fc17a8b350d4615d41cc8393005a214c3fb8cff109a1dbc85887d50de2)) (q (ReplayFast.packedGroup 6 0x2b42d98be9092644d45f34bcf808600cc2d983930d26180434d855527c640541f88ca280f302dc058807917ca2f3c5ec8bd328fe05dc5ea4bd9816e01e45ee8be516922fb40588bcf04e22f6c5fa8be30b2a2f640218c6117bd2f662d985670ad200d44af857317b12f7e05b807917aa01e405b8bdd01622f3c13a817b17bd01e60588079180130fe02391eb21fe41b2605c5b30726302c2ca8c5c80f301e48698bdc97eb15a42b5946496930fcc5a443bd870a0ef25eecbf525ee2f72618cccb18624ff461f4ca187a61d02637c3d70e8116ce65094a70b6531ae2b3856d18de4aec6354ca389a214d264bd44d0e75321e32882aa98bf087c8664c4b8ace15a42dd85b512c130e602292628b67328483b85b297bb02f405b8bdc8b6716cc0c985610b664f146564c259872329a60ac6a71fc1301e65e8c8719551f1e03c808102e50be617c8275189516ce2d987c71941291e2fc85670be215a42e991030ce11f1e60092f71e3516ce65085f90c021a742b385f10ad215b42b5868d0b66414c3e393bf075a509ca53806d07d6304c6038451275645949048169039e0bbc52493c918be291a603cc071941304e65a843d195526ee2a9932a8f8f15a48298c4f087a325a2d9cca10ace1f1c2d988a9189d16ce65090771942159c2b5942722ca3054300869b0ace15a49708cab182626ec979841102b6144c55689a100560f7c05a803b0b5e16cc90f8121025a30946528ca90aa645d260ac5671152328a3e3cca10f8e325c83b8c1522cb05944dd4c15a0ee3054a538caf092a32c2761c139033d2d262b385691691325e83b8c50969319a48b247c78f8e31543e38b49194130e665c84a718552d262228b491375301e54893be9693180434e85670ada1a340b48165192e3064979920925e2159c2b681d3187231a23e3c44519421f1c62d89bb02b605946038b49277d30e616589fa96930fb424a8c38937718042b385f10ad63b0a3e3c7c70a4a1f1c29f869b0c02053428985670ada4bd45a48b4f2456467c4dd8a1d03a606cca538c64a5eb145c3e352f38ace15ac1d65175896e14d23e3c5670ad645d41e980b500ee11543e3875301514b862b388a8a5ab0bdc45c4cb3996610f465452bd82724a6a929c6930d36011402484d0975318042f8868d24a52e065c08ba90a2e2e3a933d26715b9494e0b28167086a494a934c04324d14a0e4d08ac307762aca933c5670ad24f32931c0e1210d496e07091b4a4a71c3c13c43c98ad215ac1e4524784124c62916c0730119483620b8094800f4d142ca80070781480e05680aaa3f702ec39d51f5807e07fc39d4f998d3a1a347cc82eb25e547ce11e92bc83bb07f417b81dc97eb02c405e8bf4a3d316c42d78af497e347a40bb817917e147ae2b4856d041e07d28f0c14721cd29468f08c468917122c52851e9983e060c5f94c21984230bc2ca8c24a3c34c146214c0d981a306a8cfc5670ad640fc1d65199989e45fe621859518b145d620883ac993b185c356945f2431318e6318c17093232e2631c49709263062605cc9d0ae6318a5f0cc65092e302a5e8cbe117ce125c5e85115999e32842b98c6c9b130fd48814c838bf217c433686711906087c6c45103843a1bba86bc199195943562f8868d0e1908de62282371891432e1a58a0c9e373c6c9df50c787ea1bba848d2b715fd422e2aa8cca98e3155c9aa4c5d98ba15cc638507787d64efa836c6930d3a0c8413792f4989b3134620472f8c0217c439750158ada15ac80a50198be21a340b4870e992731b464982c9183940562d090d69f33159c2b6824d1ed308540e74c9f98d215cc64f4f1b8c02159c2f8856b07d63b0e21983ac98c303a46304e37a80238561f884729b130fcc3774d7d8a621ca26b9c3f1222213ea6abd2e110a532b60f48adc9903187c9fa4bc9a0b64bb25e1cee71fc615147ec4bbf9e7e2efc7d341f1804607c41e34bbf86e63b9a5ddc5430a823f525bdc6c10a2e1aa4b1d8b5d275d2d9eb1d86ea968b2c7480a4a6f8d121a3c4a348db89ce11ba46ac05500b213dc5bd8b6711b629bc024804509ae23345a288d508fe43c426a85f50d121c325a2c8eb0d522d145dd88fb0c86297443090910fee232c375903f0666224a5ddc8eb00ae016456c96591342176c47385b51fd92dee5b388db09ae23cc5bd8a8f271e23ac46a8b450d4a147c8fc88fb15b259644d08bbf11cd2ebe7eb8d9b087a3f225bdc8f316f623325d5cd9f1cce05f47734b7b96f6239c465805300b211bc2248b6711b629bc02180451b1e39640be916297371a945df4b7b94de2e6c5bd88fa9737232c46688eb166a2e5642f8b91a1722e8a5bfcfdb1f9a10f46d14b7b8092233456c937d134242f44684b6f88fe484a5b5c6d708fe251a5b3c53d27b92d9686c89a096bf1fa485c918d0cf62082279c05900aa13ca5a8c3fb26d92d1e29288da968b1b0436188fb15b22682537ca6f27b92cd632196a296674db44d04a6f94de23542968a8e960f16bc4d04af387762682537ca6f00aa005402b88eb0a3e23cc8c4949b2c26237c43a81cf11260d140d983331df52b6632586d52b4d2a3e02a805909ed2a368aa8eec94df23342a88a6f0aa6012402380130022010c26b8a811b1247ac0bb8d4902ae14b4468810b077622cc4d0864d29292a060be8ed514eb10f476d4a6f8092) (q (ReplayFast.packedGroup 6 0x515217cd12d023200340e986a500be018431a862f0bba2a7408c800d03a624045d18955109a16d47fd895f27664c4c45f423792c621fa0e9c119001a1abc0e98885240e2134399892683a700343578031006a08948968af50c22074c5d1870312120d1c9ac41d3801a44b457a8611023218ec1128855109a20247fd93b3118a43645e5897306b64382006c8ef001a08dc438400d91de00340e988e900be017417c82bf068a06cc0198035006e0ccc5a942f9919240fc44841d3873e2372006c8ef0e86003408c8031006a0be446285d7110a08948968af503a618cc13083530c760d1c148930f114d175e17c800d0736017c02e8343006a00dc2eb8a51114e06cc77945d7806600d42eb42f9801a046417c886d0d662014461486daa8e239217cc39b00be01740068343006e44b417c857510d90be602f805d001a0d0c019803505f2175e1aa82e685f30e6c02f805d068600dc17c888f0aeb0cbc7b042f9806a00dc0d98a111de500361cf800d05f2175c46988dd10361fac3ea87ed223611ec35481190d821bcc2b1839b0c324ddc8d485750f7e20d42d682c3262622822ebc39f12ce229c4a79377036608dc442400d873e017401b8061046e0be40068cad09f6148c2eb963b1f6e0e6c46e45d7806a00dc4b38885114e003e1cd81b31e05003617c805f00ba01841cf800d001e227c296811709ee52dc2ec834516aa175c32486250cda1c34344869116eb0c8413783228baf104402d806108de175a5aac06100ba13dc5aa45d7806600c45ba85d70832124c67045d780c2003c1e2805b006600dc02f8ddf1bba36ac25385d696eb00c401b8499092a342c20b8fb0913f0e7c02e805f068a2dd40198035006e3c346f58fbb1eea0e6c164889e96eb00dc5ba8b8189323efa5bac033006200dc6f0841919c52d5601980371ea92d4e6df8ef309323bda5a4d00f112125de01e919a910325dc44088a103665a6a587d00720222cd2545c35f065e0df2544c64324852a1e2b1910e92c744b44b14a8583063862535c1991d81294650888a706562312508c32f0666223a49fce711aa2383239cc7392bf524d635786112a5d23de3088b8c8233046447b48cf8666373208cc8e9126a20bc02e806103d2537c27b805d001a046401980371162233c26d810b1b5e392424c8e5e92773ee46f484991ea924d602e80610a7a13ec29e805d00b600cc01b819f033241ba489c32f1ee51ece1dd90608e8723741cf88ee892320ec24887428ed71a949d145d7927624d44898411006e11bc2eb893f08922d52301d3df19fd125e36f8001056610e21e4c39b20110e7e35c954085f30d540f0423786ae074a0f0c00105662d4a0e9c2250c664f4a056c001219a48d415586230b9e0e7a027d441087a4d92026c2c91bad012e29296a4800b01e42d980050096307c0b28c2b09323012025c00500f216cc1c986010d3617c434680ad02ca057c0b58c550e1e144c0258c51085a02d42098bf3009a03f45518c490696147c508404b80f2001405681650096057c6198bf102ca2d242b4827117ea46644d0404b800a02b40af807902ca30cc06f869d0c0605ac34d86010a2617c4346870f18aa012c02785b30d26159c2b4856d188a02cc0608bf318a201345fa80fd189e0e142498c5303c231dc17881d327860c8c52890b322fe2a2c5428a6b0ed507862f8868d0e1e3154301825f188208dc5ec89ce815b001403c85b3015a056c604849918a902b600280790d361a74079804d03c21a6c34e80f30792001401880ad0c0240642898497016a02cc17c855707e21ecc5a48c3f150e060c61d4a878b660e4c2b48b8104f21cbc8438049181a12642d947b3830630d224bc5b3009a2fbc24c8bfc8793318c2d942f9830630da0f0cbf118650136018856d0ad649a2002cbd101722f540028c7d0b66124c63f4005961e2f440578079015a125c00282f323d640a460f8bf305f2310a002c497161e2f440578079015a0014138902917e5001624b8bd716922f545ba83c9161e01e4025804f009a02b42d98a872052314c6219199189e0e1425383c10ed61ecc00281e0950f125c5878079015a40a460f449797ae2d245ea8b7507922c3c5e880af00f202b42b4906d23d6125c5448a87185230bc6118c2117a52a265ee8c46950f41b48f58b4916ea0f245e793c90ace15a45438a8914ee302c6034bdd8ad2314c62c919917a71b945444bcf9f3241b48f58b4916ea0f242b493c9151229dc96884a7185a2f3c5fb4497a0da47ac528849721cd2dd6349869b17a6134224bd06d23d62d24035813f27963e641e48bdd16ea16cc614849718092dd65ef85b30ace2f8424b963b18364f3c2b98b7497bf322c17b8c7297bb16cc2b3856917c22f7c9688bdd19792f7e2d984972c764f3c53b4bd797aa2f5a5eec57315092f560568b0f265601e462d4b0f97a201e45878bd50aae2f662a88c5697ab02ec65b4b0f97a202ec349869b161e13445fa8cb6961f2f4405c80af00f22f545eb8bdd17b216cc2b48c5317f631f42aa8b4904e230b465c92d108322c3a5eec5b307262f6e30085f108692f662d9849319892f5e5e880bb195e16cc2498cb097ab15a42b583cc97a70f949e54bd197a616cc03c8bd707262fac5ec8bd50aa62f425ecc5b30726051c5e84bd580f22f5c056819e97a72fac03c8bd7027e) (ReplayFast.packedGroup 6 0x247e1a89558923b1a9ca62491b8d825302484c6c12985241e30094a2920332ec2d948ef801a0fd410e8cd091d3036407c48e58716509a46ec00127e10c3618691bc91a702fc65048c99dd63ea40c08da281db0c9c18f80ed29c5231674e8d950306397a45fce670306367a458c1791a75229e0bb8e66914b1b6cad34781a5ba42b43c0489180aa012402280590d121a3ca7d405180a224bc4ae8055008601644c08891130613ec292963b114e23944528d9491230144497895d116225f422688a71122148c48848919122101c45f8631118922c602888910c4a22c44888407117e2316aec946102c6408a458c051125e23144ae4051995a22c40288891002e0164469844d1192101c45f946111de23a448088dd075610b4292862712f5237602188dc920332b445888d31122014422688c9117e101ca3088ef11d2005c02c854302fe42ac42f90b91202189c95c490192f648644b248e991ca150c47448ef82b6576431388e691d3012402180451a5610f470848e58092010c0228a611ca123764528d5891a7232446988b1114e01444488017008a0164203946111ba12641d584371c8e056c0be8ecc91bb22442039461002e0164abb8049008601140af815b1b5a05f46db48d380a2005c021805911a60eac6c048d39122010c4588d8f0a7211fc45383931192404c21b815f0932348a464c8cb195a22c4462c4470a46229a268c6890d1e1342453c043008a229a458c051195a005c02c891d116224ac45f88fd0752148c02a80531192067c46248c987362472462c043008a3b3c6c1817d1c95230e6798edb082a3b3a45fc891002e01642038631257122c6458885f21724c8a458c049251243644908ff5116d229e72b8d8d114b01540298049033e2a02028c8cd195a0144292805500a6067c024804303323b5453a8d5880a3014445288f286c70eec729405180a223aa17dc2ab228901464668cad166a21843fb87970d82224402a8049008a015c45388ab0d5622c423f805109a21b7c36d88c7068225e41b1832d295e0abc37582fb0b2a3d8c29f8f6491630154024804300b214e44a284f909be3f12453ccad11222cd443087f70d82229c2d690f2914f408c31586b9002a005c02b8059232e50fc1d381cd04b25762452c62b2619227e098812f0dd5226e67484171c8d224602180450a6e224444f894b1232228444d88a52156217c3f488a71a7a05dca9148a7809201140be8e53087a3962452c043008a06040bf8d3c91430154029819e913f0154029819f113e245c0cc889a913f066428b8ee4913701240218edd1ab610f476b48978a7e3b72448c53712ba255c49785170092010c5d7488faaf24164b53431186221a82176c00105d9221625b924491034b340cf487f818a40a209dc13b27d64c1c08a811b098e4d22438c00d20aa42d2436d14b015611cc23680830c9251aa423c00d282920d60148c969063340c68d86e51a2920160a194a88f9f050cafe47c1828e1ee62a984fa8e870eec96d473380ce01942ed45978d8a18f41dd85b50b2e1f0421f45d783324ac45e54575a67e4c9c21b82610b0a51ea248c23d0125123e1ec83df1f591236015802919b5102630786c509be4e121cfc63d10121f0c22491f087330d943dc436f87f618f421f4353855e0cb408c434f869e3b2c1b78ec0869f0dec42342f9ac7632b426c8ac283a3114c2248aaa8353097413181a903a10a4e0069025241108de357851f2359078600e84092c524b2421a41df8c1210c20e9cf3319f608f477841198d6a49e2026c04d1ea20b2c6e8405f9062417cafd405d8a3a48c202dc2c71b850136162804c80a3135c7ff40378a52427a01ac51f2b9500ce86290592af500c688090ae804f18ec32c400d804e046400681d30d4a00cc01a96bf109a3fec59a80310b5a4c4c48f4031823200340e980330d8200d44268ffb0e360d6c42987f710aa446c01386a52d7e158c018822f0dfa1bccac086e90dce0ca42468493106a0ab4a708399110100ce4588031001a0d340e9832f03a6009c00681192276214c3fb86f30d8200c42b180510ade1a9437e91b90dd654240198835055a00dc1cc86bf1142225c93691f9113500de02e805f068500ce02e8033006e017c247848d06863722028d00f069e0cb41578b82806b0034018861f03a61a94381834703c22d22013c031045e046400681d30d4a1b0402d8033006e017c9038853109a1fdc7fd802725ba43649508b3500a216b437486e706660dbc26b891b006a0aac89740358c4600d401b95d126722282028c035006e4c4c4b7895f0c461632013c119001a074c01886a5240e216439b88530fee1e5c1a6861f0d82009c11b82f9065e0d7ca4e879b151642741bf83e10262082414985c703be1f3c01e805085f300d401b88bf1186188c2c693390b5a28443744237823200340e980310d4a481c4268ffb276622c2030c35f243900c6438800d03a6017401b805f00c244b417c80310c6a18bc48382370bba0e6c90585b112de4c4c1a18575118500c689682f90232003411281d30d4a1b043798031006a017c030826127a60a441a38353046e177489d884d10b23fec39b8a8b11864c4c86c896e86a701740198035006e017c2c692350b5a0d1445283331ba61ba46488f611df60b0c24842f9844a046400681d30c76184417c93d3068e)))) (q (q (ReplayFast.packedGroup 6 0xd62696cd6b02fe34b26d5c0c51d8536a675c8d6702fa38a268fceb902ee38a25c6cb8d1afe3b2c0be8e449a3b347468f4b05817602bc6c94a138ca22c145098adc9a6302fc78a4d21808636aa676c00b01411d66327954c8e9b1d643ae87530e9a33b497d4d1d9a4205e40bb8d1c9a4336a40c18d209a5334ac698818102fe34a278fceb91e660ddc7984eb59d6a3f741eb8fc29d6b0f7c1e98fce99f3085410d82e699db1124a204cd799ae02dc05f8cf899af33b405d8eb499a7335c78f80bb016a334a78fccf1015e355266bc0b7017e02c466b4f1d83760bb2003c3d7000d3c6e73d8d5d0306387278bca851a3d36ee6c9817d1cb936c66dd8d259b623492061c043018601ba78ac0b11b25284e2da8a12960b34f42dd8b049e07085410d82ec9caf0fac72b4ef7833606740374ef39e623ae41b88f349caf033c72b45f38be618142194eefa2761ab49694db5852236d276dce351d0e060c6b84ed79d363b7c0bb8e5c9b6b454c1bc83751d81369e7b6837b1dbd347e68f8db502fa369a76ac22d22ae0a22767c5db15b201ba6fec17d1bf93b36100903a93bb16ec2d789dc9d5320bc9224d35807634d274ec019014139c606c810c9cd339b40be8da49cbf08ec9164e5982fa39a26d8c17d1b61395e00594469ca715b42f8869d24d60bb2637c04118dd39460a3941c970b0f645c2431186220452725ce4b1ca208240fd8f1c9ca3392c78a81ff1e5d392e0fe820b040e3c5a724cf1f03f63cc2723c60b0a1655326fcc4bf17a1000e01d843d07a6000a6a1c20b2b792dee23d8b7a9a7b2bd4229844d161134c66fc8e7102fa350a695cd31030e05ec0c28d2a9a6324fc0bc81771a610c462588310950b38ec54281771a7938ee73c8a851ab538363328633055534367068e3b1a2e104c6864e3b882a105c7de4e119ace39fc0c18e289c1b3ed468884191fb137ae6b3843d1e71378666c843d1a1d2f5e693843d1bc9074e0e9916117ad377e00085690dba4d9a6eec2251baf159c317860a9ba318242ff852f2d1137261a592ec89d7049c25384ea9b87082c015812b2631001e3a287ad000d36fe06a866907e611ba139c1a704e6011c1f78585207a09145ef93fe98e71aa463944aba1f20dfc091813109552a160bc8a849b6f158c0d9951a835706ac0fa4d498206385c0bb817d1a9136be766841919e136b622389be9b1f114c6c74dab818e01ba18ec045008e0c726cac7f90a911ace35986b71485363e22489bc8f1f04643c790089b1b08f42b9899e83a307449498ada83a3074454c844d1525360e73f8e9b0caa3aa26c0ce0102fa352a6beca55055e27e237fc9ff055e296a13ec27d2296182a33dc5e30cf61bfc27f4d739796217c85c95789ab31b04b554d51856a073a69dc7fb2035348e3fb8b669a17397494f8ede99e739ac9678f7a8efb102c3be484f8a96213c3844ce986ba0abc37a847d021620cc3ca929496cf1aa45b34ce3a03a45da23ac06b08e9338610c821f05d9336ead389748b1317242c44a418d661adc520438b87160eaa073c51301ce0402668c21b042e0972665c6252c1d32ee01480b90e81227e05f86eb0dce227c9104cb9808e069c6024ca9a12a322a652cc8b0e3642bc3f7929699470acc1744ca18286507264bc21505d1322e43292a121562aca640cae714124a2c4d24c7d8bde1c9263bc0f506520baa639c4e32b99318e07f82ec98c301f405041eb83d61734b12459b8b36409a62ec6f52d2d315e7898f070b2a3bba629cceb1a2a129c6874c51acc2156a627c46923a531261a5870694bb42b452e4841908242248414c4781ca541a622c47b2b25310e1a589f898834f54165877b18731d74474400d801a30e261fc00d202930ee0068d72856f003415b4c37801a38ea3bec00d0ef921260068848968b00345a24c35801a59ca619c00d2a0930b60069620963b003458e4ba1801a2e82614c00d2b0d308e006904a98430034b014c1f801a560a606c00d2a21302e006902498130034aad4c05801a534a5fec00d22212fee00694c697ef00349dc4bf5801a52025f9c00d28e12fbe00690fe97db00347fb45a1801a16825f5c00d20412f9600690c897c700349624481801a12025f0c00d229d2096006882497bf00348494bdd801a421a425c00d10952f660069036804b0034012406f801a01ba5ebcd0704723bfa5eac089081d2f4e35690968d071be43414bd18d361a5434c868f29a12f3e242847f07992d8e5b186e2975f069c12792bb24d6188ca474b8da2d606240c08e1c96f714f45bd497d8c5225f202ec6b300b9234e02088d28e7b1bd439e4881828a22022e0c02d0b81179630c95b6846b179411a42318d4e08c217ec6c705f92e0e357952e96d71abc8404b558d5e55721b7c44906dd0e362fe838c96a71aa492f47bf8d661efa3e2c6410f89242635389089693000481548e9824223a21dec3d107792a761a68c80951707e4a1e4a818dae35f253ac2bb2ba5298600095f894a300049a84a3980024da2174c00105d10bbe00082ee85d7000417546bf80021afa50fc53316d51a2e345868d0d1e1a241714a11800247024bec649250125ee3168a3892e7189cb3f496f845653fa4b3c4a52629258e000902e92bf1bc4ad7495d8d4e4e724a7c5f5143d252e31192768d031aac340492786a23d72329c6f50ca5) (ReplayFast.packedGroup 6 0x194403d8f630f22091c27885510aa64ff4810407b80f6027c2cf407b848e167c03d82570eb33dfc05042578b3e091c9fe84f10a5e154c2a8949b20421be461887231a861afc12b8721048e053437c87589a8709246eb8fb119e130c680a84f08b3f091c8138c31048e19442cf8d431eca1b5432585690df210dc2c091e51d9d160621b862d0b025764aa6459f8b3e350e2a884f08b3f091c618859f086e13c429785c32a2520e61f684368b3f30c4208824727fa18b42788f631efe14f429785530aa2167c21b843310720fb427b8149171a1c844838cdd0b0e3bb45da811f1a6a334c3288eb5204216fc6aa82ab045e3aac734820b1a8640ec3e58de09d5733d4755903a9ddb20bc0fa4de19bc211526a4ce691dd930c6123865109e214bc2e1940f1862462476790271a913b3e1fa94789a93091c9fe865108ea13c42a98c3102ea0d5c7b18f7f205930c62788553048e14bc2e1940f0ca211d49fe902b0e421c8c7b18f7f2ac2464c1818c3107ea176c76794230b2616ac08f826f19a616fc6aa8da906f63522618c24709e2194423a8f7f23263d8c2a9817527fa30c41a8902d85564082618c4f1048e14bc2e193fd0ca211d48158f7f2326154c391817517aa053437c8359204230c477e502b89e2091c80a90279efe464a812ce2902fe3cd280ac553202a091a810ce431cd236a432a8d54a02b4ff45c647598eb230c66008c3102fa316a803c0b1016e33627bac2f71ca93c7e6c3817d1c9d36ee284954a99ab02ec06080b519a935566dd8ede848f091c27885530aa23554a06814309ee0fb47d684369e37033404f82aa9d3b52a421b4e4ba81a24fa6aac24709e2154c2a88d5525ee3d8c328809f0f2202747d691b5027a50141fa90069c2f19547da4dfda94e10aa6b2c4370c624624219840507553556278855302d9343e81d8d0e9aa7101c29a4d379a6e3d0a6a3cd47052e0dec6818f61170a3a1a6a3ce171e31285e50b816e9a8339b471486551cb934de78c85951e71346e32a8faa942f05b404f8358848f1944123847509e2154c0b781710286503450b4cf1849e359250bc4f707ea4bdc803882f1e8e285a61ed61329363a740804c279aaa309c0bc8dfc984f351c0bb8d36951b284c5464bf186ee3de2584cd931d36060c72e48bf917e3a9250bc5bf1e360ddc2bc489b9b6a3c7a12ace431b0605dc76b8d1f0caa39b2123c65111363d8c80a814309ee3dfc23a84f10a5e154c8eb83f507da193c0b5940d068e1be461382ab049a09541238d6529360d44a83801922a2285c869860b17e230f250bca051a1a335c50b82751b9616fc42a8333102e2c245888b2917262cc266bd01d1cf638740c28eca913740540a19421202a13c4a0685530286194423a8d831c86351480392f71a22335c01480751ec60c6c27b8c27079e0fb46a9817719e209fc7ba8e4b1a821d2c41a94031135344667d8d1b0caa344280ed01d1d2205fc702501d82f64742701ce031b894056328901509e23d8c2a9816d04a61e4280ac65108ea13c42a98f7f1ec619440b692f7200e0fd4767813d1c25401e7218e75200e19548aa4d539aa6390a808c553264111d61f8855108ea13e2701cdf10caa379a6fac1791afd354e6c18df51c0605ec32a8fa09a8b3f6479f86551fd534ce6a98d4502f205dc699500f9e7e371424c8f36a00f45646c14fada5ee384e78d8e131a9a05f47024e8f9f5a05b273ace431b0605e46c94e17807e0c0c67d8f371e6239fc0fe8b849c2705e40bb8d3e9bff229c7734d559c2635540c18e749b4f369c79d4dd39b7a0dec6e94d1f9a3e39fa453c8a71d4935266ae8ec11db2081c00148b19bfe35244588e169c8740b475c4d2f82fe06046974e039c063a3c0bb8e429cb30afc1ac4da19cb236827fbc07b0141077e2fb81de8a2b451c28a4fe18be218042164d5185d63544173459fabee167c8f28dfa97bb1a7434d8bdc9f8b2fcc1754fbb84de0e3269ac03d1a693ec61f6950c9ec701b47b14fada5ee24fa7bfc06700c613da7bace4b1a821cfa7b2c3f50bb63d8e03484f69ebb540ca154dff9a9237fa7a4d4cd0b853bf612a91309c0705ec0bf8e029df3092412b860a9deb4b3451c95209cfb17d49244e338bde3dfa592c5bb0b6a2c922cfd1d70b3d38be1f383ca9c4b0fb41d44e2385921702539c32b14e5167e37c95672bee40e42cf4e1f8c6a10ca50bca3d142d002ea02800b02ad375632782889b8317d4ad24a3d8ca259942dd8a3c9a7b34f456e4d61abe6196a02dc05b1ac237541648efc84a705b4129816e80b7358416382c51b81013670f804d00b63be270fc34b14092ede30893971b952816502951d176d372e35886e29ac33bd46e582cb1e91337e020803f0076358266ec01b1c3d0c0e015802f0052337a0d5c211060606aa66bccd719b934d60208d349beb37d40bd8e249beb39f40bf8df49be71944167844d2c8534a6299815699e337cc091812f1c4619547194cd7817a335a66eccd7018202e46784bb5805600b40148cdc8b870074a9b448f87a6123a2dec5bd0b8616dc5da493f9a5224fa70fc01f02ad37ee2fb96c09be7048c0978e2e97bb03cc5ee42bd8ad60af26a2cd4502fa37ea6a0c03d1c3d34ae98f864f2a8646c249fc93f1a5635040c48df29e5f05dc0bf8e8c9e2b51cc0124e1f808200fc70f4d6b849a)) (q (ReplayFast.packedGroup 6 0x463c6fe8d371dd60c444648fa9232a05ec7534311a31e0d6c13a880b097604f425c831116fe1a8c5ac81e116ad38363288d818baa500486d84fa964712dc7094b0d9b022c8c2268b0c9c0b1014abb45ab84ee09bc2d54dfd9fd23f6c2a18eea9bc31b5c3944d4b82f6352a5cfc651173e09526d3c26b04ee182a6cdcee51cca05f46cd4da190720d626c0c45316452d8e5b18d81030a061c69f4d819a9a06247024b639afe39140c18e9087831eb41e04a85950a360471d4b29a1aa2d8c662425584aa43542b385690ca2331496b92670a4a2812405d6ad1dd5095612a84b7027a202ca498a0e9017095409e93d884ab490412a83f5101637846d086512802524c03481430292176c70a8da702da3dbc32882790df611fc7a291931a7a2e342df833306ce377c6f942559b420954a008dfc901737846d086512312202c12a81611c064624afa8d4509322ca26f0d2410ca237841fa8da12926202c03481430bb61b6c7068e1582c63eb2706d3270be616040b64de19b423784a00843707da13ec0a1816d1bfb464c8104de182c609526ebc8c3086d36be7d38e670312367a6d0c6511c6d0c469a4831096c730fc13c45d786c2175a0f0c63b16c5026604c81e081db1a7c076404f87a6013a4bec01b12f9364605d920c950b05345424d838c2e3bba275c21d1c190f561ea84ea9aef04847384bad880a2eb2438c13921cd0ade50f82b6863b0c7443848dba2e6236a6b5c6492c612fee1a88bfa97db18bc5f64a118d8628422bac62f0ae920d605b8834815b0874056404f8176013a614c6fb1851308637d8c20983f000460f4c338db630ca591cb5908922c8a6a3ceb31c4205f46b14d1b9a363e8269bc537199924fe1b3893e9a4b4844a0f84d499fb034c2394c7d8d1253d2592cdef164a3dea1a7c34f1de52ca67e08e171e6d163e7218d8302f2163a592c2c91e21230e8c483ed1aca57d2403ce6b1d4e060c6d14577900e15da03dcb2500f515e62bc88c2960333f420b84191eb515e62bc8dae90730a7c14e806e88530d7c52a4215842a10a22ded0790cb5118e3078615133d10a66a881d4848f091c7734423a2b63df2123ccf508323b4a03dd1271651013603d804d09e2050c128804d02ca375c03d82470ca24cb40268159028613dc1f694891ec6483c717940d2d6e20bca4d90350d2a143c6868b7f117e2c0428f8b0a848f01ec026814309e209440268165048e20e4026424789e201340a1807b048e0594128424789e201ec026814304a201340a184f707da194403d920f1eca52242788e2f02b2059ca068303048e143c288869522d90c0e38887130d1231f2123c53d241e091c8c5827f1a8a34345518fed1fb6195428f8d37162d091e6a28d111b0601d412342b181a6155c70a404d9d520c0c158804d00f6118c21484230abd10a62318303056219449998f1a8847108c214918b04d60a32231c07b056201346a342b18b7a0fc403d8303009a118c32892f708de0ac42138d248b7b01ec181804d241e19442af933326620954aa181630b79349669281631aee3baa692c8b11e2e335624c8d32809b0c0c328804d013e36447b196b6809b013466a821b19e320bc91e4cd58606032c03d920f0ca201348db932b0aae283e7ed931d1e810136328807b028e0c0c06581692656056c6c8948f0aae483c717932d1ec63d9427b879107da20bca4d8cf1206a2dfc34a850f05ce22fc0268a25141e148450e472386ea3df22ded42b1135118e80f80cf0abd0c0e231813d0e460c0a231c4631bc2194403d920f06063d942788f631efe157c155882f231609ac1378635206a09d41468689084245ccaca8651055608bc1289635241e05d46e78d6b1b423bac78f85bd032e335424c8d2488c7378403d830309e205b42af8463232658d4158913d294137861818dd7828e501c74e4da19b423ba2181c3031bae01ec6a3c65109e2157c66fc3f1166d27764ee899e8607194418183f11efe11ba181cea900f6483c3288f651bae0c0c7bf919304a90c0e6eb807b241e19447178de1027a4fe492294a928160c24181831519be3d947218e030252351c73a4de180f6483c3288f652042375e03d8147280e13dc18d83ed1b22462c13a8d0d1b6b2dfc5494d91a80e194403d920f1eca051c27b83ed04f73514701827b201e126432a8fc09a8720bc94f4d35817202ec79d4cef9b22396c0c18e98809b013489c4cd59ef23c3c6f68f2b0256388a618cf751e49123e308907b0dc50ac61588eb6846f0ff411b42b18562389a13dcde71fb212647da42479612344466a8417011e1d443da848f16fe115203dc24700f6057c13d807b1073050c391c4f7291220e223ac3f1086d09ee123807b02be091c9fe807b02860c6c2788f7f2326194423a815909ee0fb41fa853d1ec640ac32890211aaa0aac117826f04f5167e37c87232a9915e620b841319dd09ee2478d3519a6343413d81950af233646b1903b03fe39a22bcc17d19d6013c72a427b99a633d46ae804f1db109262bc8ec480f7167c97b8651048e01ec1fa90110b3e1be47b18f7f28463d94875864b0daa058c124809f055609ec6da900e84f737f48f2827b0b550926328807b1eca1b5432590eb1ec64a347bf82470b3e1be47fb8c3104923eec6eb4c3180f6508c123859f02c60fd4808889a84af2fcc177407b8b3e) (q (ReplayFast.packedGroup 6 0x19ac66285b307263f8461f890192024b5a62dc9650bf2159c2f885691b1219c42e94c2f985e05f45ff4c0f882632ba603c0e1289d24062b385691d9e2404294851f162925c62d98493197925962d98cbf1989250692986ef009201142b38569128225944b891e9180d2f262d9802f18b6333c63c8bc900f2303c1ed877723e93d9606a83f117dd3d6e97b90fa996f104c65b4c118b6612646084cbf892632fa49cc9390b65305e20996831671303e094812f181d24e62498499182d23fe2d9856711fe0e6c49c4f51a56e4b9c5054f2f8bf217c4b284f2b85ba098278fc6250e1d3c6e2ca893c92b32b744ac85b112b51bbe02c80570ddd3a3626c8447162139be3238f1a9c93197ca4c4b438c46189c2be93430ce5136626c8b429c130c2c1b3431786ce0c5cb1b4df79d1a3922496c92d030205ec6a64db38a6e49cc29c4d339b6605f469347a78f4e06140bf8e6e8f4f38240bd8df688b3537427343bf87a60efc3d38458984f22c46998413184d3aee32f866528e5130e2618eba9e3b56ec3864f1b8ce64cec3384e9dac163a7278bc6df06453ac675883c69e2b1b049bc86ea8cab19547ea4f1183fe31ba783d4fd00da2cda6f1c02b005e378a6cacf7d1be20b247894be3a00e02bc67a46558caa3f9a212c5f722550e26212838884b7092c12d860a94e713340248be29447288c4f58a729ac303644bb4cfd8caa116a240c22709010b3e67e82ce945713c477149ed93da0cbc5154cfd8a7a37cc9384a45948a2bd2511c9eb144529de1f58cfc835318d40d4461b86560ccc53b42438366186c121481f8c86563a3d9c2950c2a207a367c6cf0f65207e6b0854a8ed72d746ca41e383c61dac41e85e3103d3bce2d683b11ddf57dc4d04a7d8d4a4e7a2bbc60f0aed28de19e8efa86430c9c1908a4917b127be53e89ef065e28da5e3c6cf0d8a2f1a219c4610c4e10ca776c33d1eb229f61998a7c9dd30a84324967888e311c48554ee58c9a0a2a53eca37065629f2770c32f14a92e067f48b811bdd200e40195909daf09bc10e956683df08ac0f742ed85660bb2767ca052a3d3ade35286e69d6b1b043658ac2950f1114b1542c18fee1aac30785bb05822a1a1cfc613073d3ace1da90629d5744ec381861f133d3aa6352939f2555278e4f186709d47192415094ea9d3b101c9f04e998bea17f43354d8f8caa3f3a411c3131045346e68d8f3493a7363c4e98ec89687138c5a14e8d83fa081c78c40afa00e02bc6ae4e7b8cce369a73ac0011c4253422f6c4e30bd936ee0788dba9ce3081c1048f509cdb085c0e64e698a462c4626c8b109ccb01ac03184729623138c5884e5b89c613645154e4385c20d126eecddd044a49622e7c5d10b9e01ba70cc3eb2a1901de03a807719b1380606990289b1f274c70c4d3985660baa422cd391089274e4e98f2f1c0124b673d8d5d030e3b2a1b6c92d1e660db479a49d382f605dc72049af935e363c4e94245875e0eb403693ec842b091410a4e3b84164c6271bcfe31cce129c7e54e199cf2061470c4e27880e11aa711c0672d25388600093669a7305fc0c08d389c2f033c7fb4e158d2a0c8a12ac61f04a907be0f782889c0b148c59e4da18d4a4a3a0f2c22b03c936062fb828890b71b0442d86e897871a9c3744897998a32fc2a08c5a88cb225c2324b0f8a46138c5874bbb977632b229fc53f1785334e6698fe89a6f08ac4714bbb9776461a232cd371dc9117e232845f00dd352e03596669a6f3f5c2a28fde977714e4669453f97763b8c29f8ede912f34dc44b8ee09a6f15042a18fd299a73bac2a08fe499572ad42238aa299273fec9af93a698db17d42fe8670979316cc1c98c6d18f2324c88a93e6976b0ad478e49e38c8a2a344f14b1b8a2e148c58d4a478bf217c4523866a974f16cc1c9809f17b521b6064886c973f191ca754b878292433a5b7ce652b5a3a8a5acce551cda16547104b579f9a3fb42ca8f2c962f33742e180e91e292c3632194548cdf0fd41f8866e96070fc4a364a8d87ea0fc433941e583ca0a2223ac3ed08e9284e2d983db07a232aa4f5c32f066627aa40cc3610b0119ee0cc8ee48b573f2c9a58f2a8b3f002c70942a985460a9403742a7854e0aa403744b983320d8425c458190a22e9c42f85e70e3912e629285490e6a19da1abc7090cf61c12188cb1707362e1a13ccbc92bf509b65ae87f884ab185c4cf4007800e18042f88b9f0b660e4c21685670ad2194465b8a1325ad001e00382550ca20d5c6c040c7818e451c13642779c0a10ca0dbc1b70302352a0dbc8191d19001e0db86fb000e09548f08b9f04f212dc2998311232a142c5c6836704ee125c77e835886233b5c7098b0d04ea0d8480e8eca84f32e7c00381b708fe09548f08b9d21ba434c2fa8fb11016011425d84b90efa2dfc13c81631a1a37f4581427984aa478440584b9097623242d5813d008a3f6c12a91e11b420d641fa824d0b1a2a320dbc00704aa06dc25b84b50a6e09e48f0864f0e4e09d45d541b7800e09e47f4400784aa47845cf800708fe58142038b6f245e144c25b8359232a125c1b38b8c800f09548f08b9f068e129418884b7096a12cc29b86f90c9e1c9c13a826f05ca384c6a3816302c25af42e18cd307da544c31685810b3e3ad46a480010b0e07fc1ac84fb176a08bc08f8731036e001c7834311a3c2) (ReplayFast.packedGroup 6 0x15ce2b98a62983b0ccc78a495d8726257260dc34d240e0a548534c198d4a4e82609c6af154245ec5614c11884a0a22607d3f910153006523867097ff04ec5c64bf991c24e641754bf586ba296a5f6c6230b9e19aa343c6872531119e311846697d30d344cd4be7869a2daa5eec8ff229643f2398c7312bc12f6e1a58a0689bb214441e4331a7be568209ac81b0fde21945e540f781ee0cc40ca810709ba04d25e6c2af1b6d2f26573832f14bd2f165508baf89b62a523d5c6b90f552ea688d83c88f571b744a544678442182a088c47f08ce1b7c9ca84cf078e04443d54ba7a8fe202a32ec28304f90016002865c970b00147244b7d800a3aea12dc00504b52d160028e7a96530014a084b1b800a39d258bc0051a6d238e00288e2962b001477c4b03800a388210ac00504292a0e0028b16948f00146d34a39800a504a509c0051df927b60028ef492e300147234965800a3b5213ec00504f909ce002827292c300146304959800a311a09dc005027510ae002842a863b001418e486d800a21b2341c0050d05125e0028496928f00145a24439800a10e24a0c0052a9924e60028d6a925b0014b0d490b800a51ca481c00515052406002903091ff0014b034281800a0a0203ec00500f9236e00293088603001418042e3800a0b8a44fc00528a119860028660898300142604897800a4d22425c0052649200e0028a3881cb001407247c9800a415225ec00509791eb600290448c17001430546a1800a1a823d5c1eb17f91cc696f95a088e311c48a6472f95e612b2387c11314e51bbe41d889e8dd317dc2ff866a8d3b047408d801900c602aa34dcbc507762df2349c6492ca91a3600e80230816212a30dc0e923964e5408b4601830238b22fcd0a317190bfe362832f02163ecc17f42fd86ba0bf22f8c8030d8617c2063c005018d17c631c936e8b674c4c4d04573865e2bd22b6c5fd081a2fd42d2456b862a58da2b4ce1304ea335a2b3c6af03c1150636086e88a1b1b046ab41b78a1a06dc73c81871ab514360db8ec889f754ac5e644f3800a50441b3407987b201e2210c35b1259105630d89ec87b70f7c67e43c18df62fb2057c08b015d03b634a80ec871301fc1c441ef8c9a07ba1dec5511605047e2108e18800702d400140d980562e12017c6d319d100361f888da800b003402c8055000a13ec4b24005801a1bbc0248043000a17e4300869b0ace17c42b4802f01b2154c2ab8cc50a1a250486a866b18023b3c58a8cb30a42245a06cc00d120215aa006c0050b660e4c30085f10d1a003466283c1077a1c3c80c8167086a036408f43bd800a0ef40a3800d27b2316a1e0c005077a051c0069492877b331449c8c3f198a003400285b307262ea20fac13926a5003600285b30bf217c40178cc5001a33140178c3f000a16cc2f8868d03ea124c49c8be702ce10643878aa30a3e2a5a0fac00502ca24e203cc4150176506c3e4845a805f00142d9839321163f82006c557001a19ac65b8c82801b15a42b385d3000a155c1fa8a46800b16cc1c985670ad215b4006807900ae011c02486ef000a31548cc8c5912b6258462681cf245625e42938ba71209001603c86ef00aa015c02c800d0b660e4c2b385f10ad215b40178959000a15040fa8ba724d613ec3778049008e16cc2b3856918ca4b44188c57312c107d600280790ad200342b3802f12b2148c47f400580f200344858005094a13ca017c0790dde01140218c2e800b1bbc0248a13008a001402380390b6600bc6158c75194e330c09181ff070a16541e0873080f300342d983930d3a1a4c7f083f1220a1a4c2d983930e5e2e9c34e8fe107e22f6c03c800d0be21a340fa925109f616b40a4813d1ca62f740b1870f1ea230420fac5b324a2431c08fc499183503661888cac80f3315403c869d001a16cc1c984f12802494425290c7195a0364037884907e2329c6588cc100820e148608c2b024607d47f0811e83eb01042d98cc307b600bc1c98447082a0ef45f487ad0e6208241028c6b18fe2ebc634411f8b66330c62a8079072617c42b68b15023e3cbc935411f8b660f6c0178393193e31a41ce82050f5503662d990c719860f6c01785690ada047c0a18149027a30646478c2b01b2082c4bb82f305ee07d463a43118a4616cc2b385690a2e225c61f8310912f30fc58d469d801a225c656469396520036349869b001a1a744808551120525063778cc8920316cc2b3868d1216250423089010a520e6c273896c9283242c3778049008e16cc34985f9128225c4625849325a2336a485d2530dde012402380450ad2330c63a8ca7184a3c6a34ec00d0dde17e42f8866b0d39240e4a38a8e91ff159c2b4890b120a16c4481456b8b660e4c7f08049008a494c47f8c250ad6240602486ef24a623fc02385691216241426d92d08d3b00342d983931fc201140218cc50d3a2c542098bf88d3b010c02485b307263f843778cb517fe104c60988fc801b4354006456b8926303a006cc7918b62594662800d0be217e43368f6507e20aa4349869d028604f47cc8b7523d62f22006c6010be215a42b589011d6224042a886930b660e4c34d8499183a050ca4484d50e5e0032480c5510c021a6c286890099072c5496b4c798ad2159c2e989651b12320a58ac5690ace01ec59391e9165d0c4618885b11629316e62d85f90be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c02b82e50ade49d42c28da503fe16541eb8cbb0b8e00fc05ec6512d6d025611e8c4081030d1c0c980950102543c0ba4081812a02046af8057002a07341278379007d020604a80451a7e048c0248d8b008e358c02a8057005a07e405e8d8701be543c6938c41010208bc3ae8e5711a6364a06fc0471ac602540228d3f19b208f4620849a817b04a4693950f012b011c6b180451a7e015402b80951a4e037c80380bd1a6200fc0dc8d5f188208bc0d041b980aa015c12781a19cae04c206fc2bf008a34fc04a8d2711d21d7401581230092362c0238d63002e3c446d280df1abe4c0c098c1291b0d037e15f80451a7e025469388e90eba1dec01581230092362c0238d6300aa015c17281f9034247cc0dc88d30e8233642b78d9307a251d46c34095857e011469f8123015e35c40248d8b008e358c00b805905c2357c09880df19b208f48f985c10ef20f443a58d872862025206fc0450326037a098c193008a401c06fc15f1c2502be02380451a7e32bc2628259015e0c1469340af858a336401484c50092362c00b85c51aba02bc06f83d707a236946c39303284e357c2b781dc81bf131402380451ac634fc092813101be0ddc6a681611af1171666c84c5008e01146578d6303fa34fc092805505ca059c0ac8d791a9a037c6d1810d0ec60dd401f90e70aaa154c6c98d9907ba4d02162c16502d617146ae4259802a015c15f82c51abe07343aa8259049e35e43b0c375007d1d5602b82bf002a0b146af81cd098a011c0228caf1ac607f469f81250092362c1728cd900521d546938d77058e1da46bc824d007e02e465d8c6f07a23694a3e8d868eab0afca8745c586ee35e2162c04505920b146938d7902ce161e0b08e12898b011469f80491b16129c6cc84a5151d126ea878d2683bb011c6b181a1008a34fc657849b1a4e543c15f93e70eea1d140ee449b85920c163b28d76826307f417b8976825312646cf4081859623a201fc305010200fc75c81310252384422ac0c507ab04fc0cf41319b8a00fc75c8129060a38440628081265604c2182cf3f007e3ae40ac8dc5010212549208f3c85b7032c995425d85b61a82097c58707ed04a609c80811b563b0c03393531e7604a46b380cb19f64bec0408ec3019633ec09c93531e7636ac6b387550e920c12094cdeb1e82513c2629448811f09747198e7d1bb902060408767011e38a40978dc5281a04bc0948dc4811f020424d879d1b8a023c69a8884811f14f424d87b11e7e1d8479e879d1b8a124c79b8f3b07ba04fc73f84551e72230c0b28cfb005201d4027808f1ace1d2c3a88043018a1f94a4287b507aa07dc22d85c5219a3d0a461c4171109115679f87611e7a1e746e284931e6e11548f2488582ca33ea3d8c1591b8a1e7679f84950ecf3cf43b0c5531e81126e2aa8f4088ab3cf4094cc85007e3ae409f81291c520384470904d20ae2c0c25f8f40839307246514129807e3ae40ac8e7f1e7e12940818127030a037c7088f411e6a14c4094942525ee3cec0388cfb1a6a105c04783670e960bcc3b341298aaa020675c803f918633ec4428193007e347c6d48e291e8251fc79d8ccf0102480c01e90250252115407181611e7e105c3b080e3267a126a3b0d03b267a074a22acf3f032600fc68f8da908aa01948c9449b9de207e413f8f1888ab00fc7148dc50332230c67d88850652064c6d48f411a3e51fc79d8ccf0102480c0bf8177082e05d41a3837d0f421fa485c849509363cf422a88e9057e417222ac75d0ec21ec43ce845508b6548c371852a918700fc0c992f71b5122160c9803f1a3e226c442816319f5221601f8e291e82064c6d48d1f19b6226c81281611b8a3cfca3f8f3b199e0204901803d0252022c20b8885025e1d0481d8f3d0eba403c11788e91186396266dc02b005237140af8cfa999f0f741e983d91e7a3ce479b868b8966479201fcf41007e1a2c26384bf190a04c46e288e11606415a442c27f1bed1a2e01f8f3d281a04bc6e24305a88a3cfa098cf3d025f125479f403f825204bc0988f411e6a4ff48da84b7110a39fc0108019062a05e478c8df71ace00fc97b80ab281e33ec0648f391e760f4c41a84171e7d04c60978f35259e12dc7a0412f82f639fc9fe8f4082533214098812f024604a479e8f311c52371447080e1281a0c3c182868b09621a82664c417009d15162a28f7093e7064c6aa854513e533160c985bf06ee09224fbc4951a29122e24589f699875a0478f4be78c3e2f9a660c64917fa0aa4338495192861f144a84cbf8a52426265ec46927811a1e3698686996f14a48724cb5a0ae2a0c0b64cb3808a384a658c7c51181277614a89dc995f358c17b8d3e994f1f7c9274c9f912e4192647c52f0b8614c41e24c838b6a16bc57345b9940627fc02e89f8876b0ed42dc92c29897542495f935e847f187c62594b1047d29f653e8a9c98ff01148a145e5a0be179263cc5c922424ef4a254c75a0464a444cf4c6b852a2652634d2a12b3a2182632ca950d962a849af88610fee3194b0989f898cb2a845e28ffe98c31a94360961698b73fec9444bf9823a03ac5fc479f97961e7c62c476b88f61daa62cc1992aa1315636092a1257e43ca626c0e501e5312e30f8702988f16b42d98a62987f2b9c5758a030d560d8431d8c1c985f49549af4c2b805e2b02612c3010679) (ReplayFast.packedGroup 6 0x19cc2d38291070626840be8b58876b0124023896d178646e42d685a712f104361ad90ab10c6205c086897f0bae1aa41da45d7a6fe25e43118047008a0ca41978333118e22ac1598f170bae1ebc4a2410da6fe0d6c855885f217204344ba86a5076a0ca41978a9d0666230444195c311450ed6311864310b60e762d686490cd50436086813386b642ac42f90b91d46221c1a69084821b188c1ad90ab10be42e443087f710c6205c352810d0c86216c2d685d6821b46741ad83b50d92188c9bf856f008601dc02285d70b5a21049618eb70fb210f41dc81331cba5aac17b86591e1250b47da810d0f522e8c1ce410d8ec61d14997810c8cb34f9c97f8a8a8baf0124023867318f63a6452345c59eda10f47b345c186b624a449592a110be42e454e8ea310ed16a61d588ce8b2f17bc6c044d3930624d44ab44c591aa31fa24dc049008e1914a4a44818c7a592a1e8c1712c5e05d21ccc0cf01410de6392868922e50c4e9768cac853f00045f986a0845318d43058229090107e6024868d079906a629785110a1e17f434a9374834f193c29786fb26ea1cac34486950db230945278f7a81f7191c480409b811e3d441a38ab5013652e40cc81a701f65a743218361256606a42918aa2835323cc49681a881f73d44047809b2972069c0cc8a0b01f607e423f853324260a7c861846a853f14cc5058edd2886235c533832b1ed6051419d41f98626023c562829f1546282c04d94b91ea2069c55a81f915ee01342f68fd48627023c562829f1546282c04d94b91ea22ad423581f9a23e1ffc3fe87c30f2e20dc94c89a10732299a0d3c445245e32aa07dc6d70db22b145338afb20021e4c94c409b811e026c47981f91ea2240c55a8aa307f62bdc224852f1e8a483c56289a10b2e2bea04dc08f1416026c07d408f8626432c1a58f51068e069c1e889f906f248bc2608445011e52e429285d6834f0c4c86583610696069ca5c85270cee1cd480d89fa834f0c4c865834b034e27f45ca90ba834f0c4c04783670696432c4498f51068e14b487886df13f630142fe9237034e536c4318379035e070488d839f22162c1ca6a43139e8a0c4a228c52720360c5e5c887fa86270d2c14f8c4313fa27ec4498313297230dc297801f2a86282419e89e9023a0cbcaaf43138696149c22381990a961fec85c924d14110a7e4818f5083f33d441a381a7186d071e31e83fb08921102094c5272302215442688570f863fec39a9140811f03ec865834b1ea20d1c112808f13f643f4321923706f2218c3088809025e07e4094829113fa0a14189825f0a5a32e2097d22f214255ba094c34b13f6310c0fc844916a20a4477289a081f72bfc1b08f5111e6282c14f8c05044e006ca668347156a25f4047812915ee07b4a6d8ad7098a0a140e085ef0bfa2a8ca47845081375a741a58ab5068e3d442608aa3044a0d9c1b088f30df6131457b862911fe0a840c68649034e126c12f840d0816142c283894f01364bdc18b9637208e14b417881c7163a52dc1e6816f01f6501435085cf17fa19bc09744c59796218c3e188090c260dbcaba83b11fea26842da8afa89831bec2038635148e55ba14fc34b156a14bcb4e83610a5a2b1495a8863101204a47a8834709822bdc14f8ab50a5a2b14112808f098a2a8ca93940d17191316321861308920fec8708b32853f0d2c55a8555245e2bdc8218aa2811f1bec97b808f053e434c8ca91470f8e05c409f80e689833d441a384bb844a0a847ad818c893723cc60281a7844e063432492f7034d04a61b0871506ce299c195926510c21e5c94c8ac50a5a04a2248ce4b02dd069e31482a12c6e069c12f43d19ea20d1c1e8948d14310f467a88347291a310a1e1c9bb1f490de65ed8a4a860b113431e87b285af11ec1fe91da835348bca6583eb013e4c6c49b897b03510b167688d8502fa393212cc361154908f6103820b0cb108de9c189a083f327ec85b89f883bb114c2eb41cd9d9637d474841b98196067a0d0cc9f09764912098c533009904a619e8f5681bf1b7c87081f31fea19349b1822d078630cc58e8113253902be30e8236812b03a491240938982134a040c5610abe1eb4a11407780ee35e404081671a4e367c6d188a10aa612546cc4081808a02bc6b8805500a6015c02c8e1310162e340058509068602bc6b8805500ae300c1858b03068901de04a80930102357403b81651a4e011c6b180451a7e0d346208d5f01be072c04f88df0dda232a06fc095069a21d204ac0932c2623ca049c0811aba01dc0b28d27008e358c0228d3f002a015c0498c411abe0734a4d88f30102357403b81651b3e349c0238d63008a34fc0498c411abe015c00a81cd2936027c1a588ab0a522252049c0811aba01dc0b28d27068e02bc6b8805500a6005402b8059045e39b46768d5f20fe0b2c1a688aa80ef0254a878cd90102357404a8d9f0126361c20c81591a9a01dc0578d71008e358c15f82e10922357a049c0811aba02540ac8d4d00ee33640578d71008e358c00b805901be0afc1708d5f074e08f4208809281bf543c04accd9068e02bc6b880491b16011c6b180451a7e015400a8d27012a357c09880df1cee51f48118da50b2a3fbc2d488a3069625e206fc01700b20eac69380451a7e0afc474875d0f9a011c6b180951abe02bc6b882d7024202046ae83470092)) (q (ReplayFast.packedGroup 6 0x540058049008a1c3402884d080ef0054008800b008601140538076814b005400880a5001500560088043008a228470940118212004400a9613033d00564498011002a233447586c1166a0ccc0eccd2310c1067e5a388f280a7014c02c863108dd0046008819f0016010c02288d118fe155c40541cb898a2a520cfc01100ef005438a804911aa23341b0807706ce3fd485e89a080ef01240228f9d1c82129c7d14011802214b400585510aaa005438a8049008601144688b8d00ee470c1b3817d1fea395457988cc824b24c428f8944821b293c28f89ee82133fa4005805500a650dc02180451755005600a88fb105e2b64024804529be268445988d1021639541dd88cc820b3d44b084011802600440ab40a58aaa0292053c5551c2502960218cb280a3015402c85510249011e1a285a88073186416b401591f6005456c804300ee01540298049008e00e40228cad00a224ac4358979014a029c417819f118e06646a38e1d1db2076c0ec810502123aca028c00b00a60164239864708da2b6437c80572312116427383790bb22244b488d5316890056021805500a6011402b8059002a287c0cf859e802b2b6400a895b00920114499891907763954085882f1179005629280430016015402293531755002e0058051021a002c0e581e111ce0bec48882850092010c4978b7f05ee11242968fc3002a252217dc1cb1196043400581cb11ce07841b08b9517950a16488923312ad07860f088e7008601dc024804705f6526c487861306820a44757828512f224ac1ad87190892218c7e188090b2a55d21a0c63b009224ac85b88271ff61c7c86c88c71fea25e20f0c8e700a6004400b805700b20aac050803f052a31ac4449189075234320e5c10d11ce014c00b805700b2072c1a082ab007e0a540f095ff11110d06086800b11ce072c17d804300ee526c917895312560bdc91b81832c390bee17d949b1305072e086800b11ce1bf40e5892f05f648bc26942fb80a6015c155888d052a00fa0e5c10d002e01640e583ab03c3014c02b84371bf6545c04f82fa8397043447381cb00a6015c91782ab007e0a5443a41cb821a239c021807706821abc48b82f706c205f40f08c1b068e0d2c43e9557039622721a0c6af0c761844188c51f23d9005618884a70aa63f52005c10d0016005402a8053002600440218045033e24944058e131a52013429f8918802b002c0098011002a005c4918341076b537c026434195b2248400b80150022004c49189290b6a015c02c85db0092011c1a089150a622d5a1a0c049008e01147e78f29094e2d62086c10d11990bde02180770092011417b410d821a0124021804500ee08cc0c482f7ad623952119cfa1087a3e7a099c5291ccd049653784f6821b015c02c810d0266049456c82331256332c8c485d88467043409981250017010c024800b16fd04964c18125125d002e021807700aa014c024804500ae0164188819f0a5e002c584843d1caa060c74b4133821a04cc497898100860d6c0238311032619247518c11111a0a4454e834d214d04ce0998a1f00ae016456c8e6f05ee245449480550092010c0228233116e1b647a690e709f224644f991c285ef0154024804316fe14bc87383108267015c02c8ad91cde0154099965921ce0bdc188c0430092473c03b80451aaa05f421e8e5485ef24a448b9133123104ce17b8133125208cc41788b684670154022805705e60cbc08583431c6904ce17b81330a0216b456c823312a225d2119cad90b5a08cc4178cb1117508ce021807700aa012402b82f3068608ca17bc04300ee01540248057128624544178343117208ce19785c48267015c02c8ad91cde1be4378804300ee01240238011002e011420781331286245454a8931127a1a941fd861d0a42208442a884d0aca42c41108503170a060c5ac413395b20124022813311fa24141dd8e55021620bc45a41338022005c2078ad9009201140998917129a0eec72a810b105e22ea099c64715b21be48be917b22e224a44ba86790d5a1fb4320895f08ce25aa086c10d119a0496312930d2312016400b83ab00260154080804300ee0124092843d17ae3ebc24c8fca824b04cc00b8059075639dc7da81251e1104ce021807700aa012402b805909361914452834109ee17142c98fd4824b01247e1804300ee011c02b80590bb23f742ca8310821b010c03b835b008e011402b80590b8242ac431886110be205c3fb810d076a04cc092896d046610f472e8f2705ee231c24d85d90cb225e2119c049008e0114618882d118e126c4bc41258d8242e4021807706b60124023804500ae0164119843b0b5a176475b849b0c8a22942c9843d07ba3c9461881fd10d204922c9c049008e01147e18e5d1e4e129c96a443b8092011c2d389a0824b010c03b8049008e00e402280b5087a39547928c31024a4102119c6a5102e1bcc02180770092011c02b80590b26176432c85d70b2a3f0c21d8ea31d560124023801500ae09540e7899f0aca08cc62b4595887a165479345d78bae4b0a32cc5b1105a175e21e8fdc826704cc4bf43b586b642ac433873710c21fdc321804300ee015402480570b8a0ed42eb897509360d0a2ebc04300ee0d6c0248047008a015c02c85930bb219cc5ac82912a690ed6021807706b6012402380450d820ed4352885b0b5a) (q (ReplayFast.packedGroup 6 0x6c411a81a30d6a0b0c3ea8853065a526c6248b40865b185c10242c38d6a526c5a08617058615ec3fa885318910b0ea4d8b410c2e11ec35a84a3093a158c16582c30e0e214c39e86e1167d0816a4d8b4083632a940d189a903664dda057c51d073618641fe86b506961c1c057885510a6446c3dd87d5254a107ca348205036201d41ef80bb222508d64068aa48347068c50d420588f614741cd87bf025a12720d1c6190a3a0e6c1fe88ad115e158c40d880d22324ddc3f687eb0fde16b410283e10f761f5442b841b25461efc22280bb025a1cec3bb81a318ba194c31b8a4d036a477452941b58c4a19aa0d1c1a3046a06d201cc51d0aba157c26b844500710c163408af8835b079c0d64289a9b607b48b3828885ff114c67142fd88fe2e7400542af86ba042c17e868505fd07e606894fd0ac104ce3de88db02dd017e0fc813300be1294417864f055e0c14533810b06622bdc0268363065a2b7c297855c86c7299c197810b094a4a7c1b18e35034e4dd434b836e866320bc533832f02161294198929f06c614bc0d38f4d0d2e38c41b7d23d042e2d240d4436394ce0cbc2528adf288648fc26f923d1ee50cc6533810b094a0cb456f852f0aba483c92289a1156a38bc1b1432d894a137c0cc8ee3248a387213ec62504ea09f433842af83f2017c25282af2d1a13c465684df0a463f8a157d613105e526c0fc805f231210441b783cb2ca60d1c2dc84db06620cb4157843f2c3e2b2a21fd1d907361e3c4cd43cb959e4764572436f894a013426d833d12260cc652d911914bd07e6559833103f22b740998afb00be1f4c8c48ff915cd0cc60fc8add105e299402f87dd249d07e602f882f14ca1b4c0998afb2d1a2b4408581f9134243ac1ad83310f2a4a54b098a0886635a348d18ad083f311f41fd87c5077619042d684ad0fc21f0c21f836f088a332c57a41338266017c37e8305066220bc53284a50c9e4dd429786d502164a0c7358fcd214607e2198c13300be2acc4178a65094a104456e8447021606646858d4b26a6046c70e41338dfa0f2c182805f094a20bc24f83310352428c099449f995a19e402f43cb860a017c24f8cad094a20bc32793750a5e1b544d083bb1f9a0f2c7179329258241a224fc6a509be478a198c10b14ad0c161828ad100be2bec252841118250c1602f882f060a0cc4b0f8a6686630c148be805e860b017c4178a5b06622b4a02fc6ad1e8a1a3424f882f08220c1436486d120461af465681d100be138c6718a5b159e2b2c36395ce8da3104457d8ad315be32ac67146c9860a1ab47a2868d093e20bc3688afb0d922b7a368d023195a1b2402fcad11566017c57343058d5a1b5c7a2868d093e20bc65686ed14ca2bec5688ab329360d540cc86f50a322694504830515ea57ec23d805f0d6e1fac57386d10d7231e44d046ed8d5a3d14346849f105e138c364835515a61f9c55a46c989c60cf437692410d9229aa376c33d09c63dcc364c9eb0fce27ba356c68d093e20bc5628ac314b22aec27884e30d5a0d54b3889fc8d5b408c55e91832ca62b02346c49f29be2b1456194df105e296436386a92d1a2ae423d86f52c264624a4d89fd157a2f344cc449f974620bc34694df14b20d74561832f0d4a1be4429884d10b21fdc85887370f36135c356920f0aba26840c991b92b22127c1bf8abd158227f487792d88d5b14bc40d8ab88d1b1a3456e8ac30a4e3d145688ab316be34ea346c82f0c9e1a3436b872706b607a492688590e6e215c39a88530fee149c35284112036066452b854b065e527422281d129ae0e0a346c82f14b22aecac6924c8cf3493442b87350a4e137c8b4466f89be12e21abc51b06ad0e960ed95332bb20e9404e80448cb32f447094227844e54a2322ca3d141117c6aa281708aef18f422685768bb757ec9eb84808baf352c9a9430f85660004a068a39061e0baa021c0431d7d173eb1d8afc838b0cdc0e28ca28b8b14f4b1d911883b31b040ec92a08b831b7c58145bd8a7a0be2072c0e5020116a6b308560839708940e545a78c221a94b1e83bb102641ac2f890b910561b8c1ba94f28b43011c42541e38a361a940f1429f93e21ff2005c00b053d08a6005822881bf002c06f459f801632d22cac00b1981164e0058bec8223002c08845658016173a22fc00b08bd151e0058a828553002c15442a780160a9a2a2c00b1071140e00594f889f3002c7e242578016095a269c00b1ded13460058c5e8527002c14944c5801623ba24dc00b108d02b600580ac88e7002c61d4467801630da21dc00b0ef90e560058394881f002c4a343c1801630d21bcc00b2ced0d060058c2c85f7002c58e42f780163e0216bc00b17410a160058c2884db002c6114267801630820f0c00b183d076e0058c0a8397002c604419f8016247a092c00b180904260058bfc814f002c5fd40a580162fda03bc00b17e501be0058bee80b3002c1e040578016099a02ac00b0b41014e0058bea80a3002c5f2404980162092023c00b17bd00960058024808b002c03740438a8a3daa00bc44d109d0056323860a802718ec2de401184da151a005c0770022010c02280130016251405288bf024a14a49db81ca80170054008800b0086011405384c48027012403b805900aa13dc4a18013002e015cb0991890202011c44c40498016012431280528093) (ReplayFast.packedGroup 6 0x38fa119c2331afd0b66ab083a707d61562153c2a72bad0b0600c801f0dbe1c3a139c30f17f109c6b1d8b7084bf0d14867821704bd092e9af8b4c84930d647a8803c84532e7c29d4205a6e24f6c33941fd80020c0469c41f7890a0e420d3c0cf093505ee37d82fc826f18b41d2412b84d20812093d68d034d048e2fb824a811f1bf404741158d3208a2075c6a9148103863fa82c081b33a74aed40d38272227a061cded058e3de2029c4c500a6156205fcf591f4a1b947d540b1822a046c24180eb0d0501068868afe807b00b47c88081026d00b606980d91d8a02c429e80411c7a02046ec8121005600f4124817702fe3a2c7c28f95017e09d47c7803f1f260384091837b0e7e1d047a987cb0eba12640a488e91f120afc1f6802d28523bfc7cb821707b6030c20b8d068247036476280411c7a05dc74580bf1f1e3e541e983d91f161a2c7c440e183f609ca06cc17b01a7034c86b8ec481a702046ec8f9309323e241f693f6817f0104a3f82488103020405f8f8f01a604fca1b8f94817f02040208e3d02463a2c05f80c5030635e205fc0bf1af2048c7458041030638f205fc0bf02463a2c22280e101023e542a981651942341c7c484371a1a01d405d83d928362a543a480810aa605946838029027e010471e803d020e1cec0fb90e710fe011401f83f51ce102fe06c8f9107ba341c05d8f93082e048c7459417008238f401e8029024e1d2c39f8e8b008238f40c18d79008238f474580bf030a3e1205fc27504fe02fc01f40e181c23e240958f9109263e4a095c12b09da019c1ea8080825702043e08f9481c30204070812b02f7154c7ca412b8f9e03860708f948247056404040e18102056474580d91a0e00a40208e3d1f22049c01e8183030a35e47c28123025615540708f8f04ea1d2c05d827f007e02fc39f412b88aa0202091cc99079e0f741b78f8e81c301d42aa8f8f28323e4a06cc1650103010471e8ec501b202047c880411c7a3b14091803d01c63e4c0af8d07016e05fc1248f8528fe09d47c7803f07ba105c1bd8f53267a3bfc0e98ecc81033b140208e3d01b202047c483ed0256050c27b8f9501c6010429696b30491020676280411c7a03847ca812b0aa23e3c7c9841307b23b1405880411c7a048c01e8c991a0e05c41e880e3000205fc1248f8504ea00fc1bd8f5305b2020499e8f9703a6082481d412b995a050c7628f930a864f647c740e182be03660bb8e8a817f07ec79040419f2a03840bd8f53077a3a2c20d8553096e496c8da8dd9025645747c5804127f63e3c05f80d905b6341a05fcf5303fa081c10580bf1e423ccc7cb82711f11036606c8e511f110c963e39424830f503419288e082f703840c3817b1f09061e96592cf0612510c298836682f705ec6bc83bd030e3a2a1dec0e127fa05641de417b81c2517464c813b0d1204e49f592f7284a05cc00c82e281c33b1420d93fd1d1603847a9817902f635e47c2827504070dec01f40e188364ff47458ec501c2080a20dc0e1281a0ef2101c17b259e3e1205fcf53040602fa09bc1371bb102fe05f8efe81c3038425b83bd9bb23e4409bc4951f2502c605b80b11a0e4bdc6bc40e1826e038425f8c99022a0c962e0905684e709fc79040bf9ea632640fe820704163c8479982731f2d00b61f680bf077a00b205fd1bb0aa23e3c1ef83d31f2e3e2c2599422805b38f419284a50292376401683ed0836107c76280bf087e07dc10080451e6603340ba443f9c7a04846b082f3049254848c9441f82921ee220dc14907da1ee40b743bd87da4ff425b901102de12dc402432587da0c940a184f6864b0fb48088ec5017e46cc6ec81af1ea644e41928c38817f02fc05b80b11f1e341c6bc842707790ff62bf86ba84e30ff407080e304e209bc5b143fd898a0e4cb0843cb825a00ac1ee91fa86f3194498d421984321614a379302849717fc125896084e74c0c010827286df15544364091a5fa02421b1c6dd05761a82198c51d0bca4532196c70d231218cc4cf42f186c21e7a161c639270d08d66758cd902fa33d2110c487004906c61a596ab237e400a0d1ca432312294a079caeb23122bfa045c2c3015e06c40d184fd05e2022c2b784610c4e10b4a8b80f318da3a6410e83c106b2088458f816521225842110c627034b54540d2859481e71014313809908c245cc83f81b518da1a3c348816902d6058c10e93730ac254549e382a92a9e04f40798024811715bc0d881a3015e0b0c178809d072622a4828823508c241fc0b485612a2a022c11082430915088683f83470c4e08844d442438c923fd49d5909b2cf1088637b9009101e1e1412182210c92182a11ac2350a3e2bfa11ac23514a6289c5f3898e846b118423d856f0d6608d424e84d7163e066c324837885e302bc0d881a30ade25ca161c0af034615bc93d81b0840b027cb1f82f1040908d63eb87d52236214c804969d17a6279a102c2a1044a39ca0d8cab7046a08140d8914c846b32b4a4d820509fa14dc11a867b0ade510c92081d51fbe3c34b1d81b3141108d64e194b513c9081628b8cac83631fbc42b969d17a62bfa0d1c1a3141a2be4a4d89a90d022bf20d1caf90c1e2bfcb4e8b6b156d02be10281a30362526c57f823511ea08bc47c80ae840b06c411a81a3040a0b0c2b882050d6a526c5a091792b92081628f82048587)))) (q (q (ReplayFast.packedGroup 6 0x584c8c4846100b6157426b949b152e030e5688ad513fe1b047ff8acb13362ea4421405ba312584ca4d805b0c4a139c08b9191299a53942fe85e502fa51fc061855d181e06b620686090d22095c277810903d6529463e8113035a00920bec55f0ab231b474c814700a5045e296805b2ca6189418286f32936127cb0991890dee319408b93db08d21554128824705120584285919307920a2c20c8d87030205f47cd8e4f148e1e24894803e851708d43c4869f1a0601a40ea828a87932eac3c483611ef23e9c1bd8b45007d0a262aa86252ca60944b098f1d02da452c82b8e1284a3058c3a78f1c801f26940078ae6822f14b424f8c650c4a526c8c486f7022e1584afa8f7f0c9225846864117aca618940ae81690e1e3c7202dc305022e030c296855500b5030e8c8815d107d016e24f8c652312526c379961304a205740ac815b107e154c686803d075e4dc4122806d1492016cb5b80c3082e122a128c49f18ca4624340816904a21c342fa851316263432128c68f0e1e144a08bc3052312127ca4d871904a24e440b68c6525ee045c2b095f5184e540400c8758822f1c640b692f72722127ca4d83992cc2006408b8e1284a34624182849f29361c64128852d18ca0a248c48305093e526c37982510a5a0f2478396130e0e00fa39ec06d00ca11ba1e4cc6513462b945608ab107921b2c52e428985121582391cb011a023d7a144d5f51efe2f840b18d0c84a31c648c4949b0de6584c2ae825100d205240ea8b2484a3157c09291892936584c12890f104ae18242fe914b05111c6638c919102c220fa38cd61320ae462424f852d18ca16a4ab1868101ce05ac387914b1c251c3e7a58d0c8b53050c2d446f3ac2628248c49613093e526c38786f309ce1a4434489f906c2280c55f89a118d227f44b7852d02491c3e1b086b3269e280a379d613140d127e24f949b0c6259ec2038f1d292e41fc9c784112c26462437b81632bb21554379803f0baa291ca2d8b8c8de71bcc5048a070d670a5435946f38de61c1e14a86b313491bce57a8333189656a2340c7112b6a1c4a182c3052936584c8c4969f073610444d48afd141a1a040d98af90c4a19242f293811e090c168c48aeb2c2646241828a1b20fe18c49c78407141228bc78e86c509b6058c4b9843512ba2932182c6ef154a462483f8631080e3c740b18973060a2bf2377d49b13511bb64ff8acb159e1a04a4d899a88734e041d7948304090b0e2da82c285af4e4429682d708711b8636580128da72824a5d8a650c761c74431911b0b2a3202368c36102691b26a4d89848d77526c4d146b3933e0d84484833313091a9e35386ab147d0d4e1a38a0706a607ce62d878a81db16b42da85b281270acc6ef8ff503e6024c07646ad8d52185414a863b0d820ccc2ca93868d43471c4d0469fa53650340b6468d869227fa22ac21f2855109603a8078864f31b4212862500290a06a788281063a0bec09d93e5253a4014193431d88aa1f2418e822d00491a2e296847f21e204945ce8b208d0b125c12b457b8d1614bc2bd458b8d2a59ba017c02f15290b5e34f82b901de0b5a12bc2570a5a43c42c5939122961a14346855706ce232212bc52d04ae1a842ad93e9209d1a862968095209d095e12b8f4506cd1456062945d0a29095e12b83610a5a37841ae8a688d332794197899284af1a6429690f127225334044815904ae1a840ae852d0bea13e47c186ad2bda026a356c4ed09a51a869c8852d02b243c42fa812502ba2ed47c187130135095e91e833d042e057412b46998a5a157a345c52d0d32157c296868b21e217d4a66939102aa05640ae868d005a1c4c04d80770b311a6634586510a5a4e3c34c819d0aae41242664699a1e2452c296868b10151a3629694cd08fe589c26694650ab10d7e1af832f1e291a2e328852d271e4e4404a93e918a2445a342c09527d2157221cc6df08711a0e2d685bb071e297a33dc63d20e10f5604f833d06a2373c1ea417b8dae53340bd467986a20714329cdcf0c6a027c0ed82270a05191664791d48923554c24846418f4e3a0ca928ebc8c0334b40be8600871335bc0bc8ebe84b70e2412d460f87ba5212131c5ff0bde3cac13145c18c4e031a258c4b10b810976000825c85ab000416a86a08bef10bca0f44818902491c76345e5a6e6459c33645b9933e022c4e842e381c60b8a187c497061d16562d68c830b6516160458bc0815f02bc5e0457f88a636b2015c02b1ac1128e77d8f0b0dca3c4a1b8d1af05d90046360853d08f62bc4b1d8b7b0d522d743b5801106e2128a2bdc04d0ab915c6904809f1b8115be2b0853f195902ce0598e5e85d305645a4821705d50836108820d05d1150e10d8c96897f0cdc19c8044895b16b448d4421871e134491a42cb9bb60b2c78041cd88420732251cca90ddd127e31884072ca657740b18f1c89371f443ea8ffb10a647f2245c555106219cc6888af485931944732428b99ca0b2467b4281845a2594140828a88ab0ae4644443f972e022c5de441f8666289a20dd1631fd2305c7df43db8c8a29121ecc723007d0f56668834287a70504ab143d19cce3b9c5d5817f04ea3e9a1e7c2e705de0acca1543bd9c16339c7078e1b1b1a381a00ac6f900290bf617e8f54874b4d7c5504391815e2cb2132c62904c90dbe1bb803c85fb1254b3442db9af6) (ReplayFast.packedGroup 6 0x868c496132936022c067819b0aaa02bc0b38165020241fc01083ad1a1a013c635803e809f033c057816720fe01a404585550072584c0b291890336040401083ad1a1a2a540ce805b003202ac0ac94b30e26526c6a186510a7a0aac275806d1dae0f1403d8c5319de3f3c0278da4815f022c0678555033a02bc344805b007219448c4949b0dee0384155864f177201b413582fd075e10ac6b240e180b60bf401c803f2312016c067808b0aaa194445480e11a8a380c072c4950ca903861f79478819f00e403486512936039406785d5023d033e01c805b00d2158407280cf2c26415c8c4968d007e03843188099034605b407481568347109c17e411f905e046a067c063019e1a7a072c05b0072158404586512312526c072806701aa0324711803f1c26352432289dc81cb016c01c8561015e1a24328949b0dee039401f8f070c6241fc5dc8a47023e0bf40b0856881cb016c01c8561011619448c4949b2d1a038483f845d01ca05842e18c8f0c8a0eaca3c89dd1fd63f0424c8df081c3016c2b086512c26598439e846f068a0382072c05b0ac246243188099285e384a070c05b007215848c4949b07ca0fccafb80e4815f00e402d91892c261bdc8b98711015e0382072c9dd0845038632880e105fa2c4c1d6882f057903860b385a901c902be8b980390116584cb4686d90e4202bc4ff8bf51dd902be01c96130db20cf48c486510daa174c034805b015e105451180e11fd63f9c3e2851d09b62cc2070d189293601ec4ee95e2815f19442e98f7d1ef2147403d408b80b600e4181855d0ab2059c1ce80390d12193c3924069a9be00e202dc3b5007100362a8803929123dfcb309681001900e602d806920fe00e423d808b2312584cb2986f515362a7cb50886115421b0407089f8814331ac4d9403980d24624b099653007a1c4434487130bea17bc83f949b0072028468685f72bea0ebc9b882450b4615840368a492d6e074c01f83d9133e47a44ee89da814301a48c4907f293600e40578165033a028400e83ad018603ce2a982fc81873fa47ed84131f7d02be03480392c26158405792cd019a226a057d07f293609445f0406980d200e4057856109ae022cb09805b01861b04900836110c21fdc7ff961513f1030e01c80af0ac2462403495f50346584c01c80af0ac2030c82e8069293646240b192e501e64a3457a87910b1d03ce37b8625051254b4324807c818700e40578561231201a4afa80c302c603cc0d1cd0d154103ce0618163007202bc2b0918900d257d426b961301d6022c686836113f22a4c3218c1c818700e4057855f0ac23d8c25b80650dee030c3858e1319ae15a4055828304fe2592061c039015e15842af84b7096a01a4a4d96130dee25640b692e51c2501a601c80af0abe1584a4d808b2c2646243189173013203cc6eb8163013a068c7b180ab096e157c2b08f63096601a403686910d12069410783670486030a107c34f06420cf20d2cb87041e3c5c49f41a3807202bc2b08dd7013a18c42af949b00b613f40d181a50555068e05780f300721584a4d808b2c26462414480c281e746243188099007202bc2af856100b613f407981a312e503ce8c48631013200e4057855f0ac2016c27e80f3072610dc0d1c163013a14ec0558b2281e700e4057856109ae022cb09918901e61e0461f40f381161b0401c80af0ac2135cb098361254221843fb8fff140d02bea4d808b0072584c02d918902d202bc4b984371aca0e4c03696b7007e030c35981a28187091c57a40af83260d1c0459613015e2a84b5d89f8815f05a4a4d808b0072016c8c480af0c4a10e468640af8da2485c57a408b80b6584c8c480c28073526cb09805b0dfa00e404580f2807302bc230844500b6462419680391536207c5564039a312016c2228039015e118419686c12c264f6c35186f50ac60a2c4fc899508f60ccc9ad867526ae16b42d98a54865b2a84573833115650a2e28e90e4815f584c8c4805b015e41fc27e828b087e2bd43608a0715ca1aec199935b06a64d5c623428b80b6584c8c4844508c6030c12386c10516267c14a801285171b0423d86f50b76592441588290fea1fdc07087e927de45344fd42478da626920d1c4fd087e2bd45038ae50d762ac480490ad166902be9ed81a30a3a02bc7de41a385162a7a057c39b15ca267c14a8f07007d00e6b09805b231245cc273871127b600e482b816102ce05ac05781a305161474453824685170e441e48a9a83472b941cd8a9e815f393c1458ed28073462402d84fd2c26139c386863322e61bf401c808b072210fc2dc80af0346147414a8333007e43447bc4039a312016cb09917309ce0e742ab855101d60cb45728039153d0cb68c49613073a155c2a884d701d645ccb09805b23120cb401c83c993f22bb4550432d8c762b9c501832d06be1ab452f439da31245cc182d3db05fb0bf449d40c381162baa02dd6132936030c02d9189159607ac3128ad515a2266c4ff86c1073a4d6a144c62513c5045e3248c008187526c06184610511030e8c4805b0512584cb298a970186139c347811727b615542a886f715960e6c76982fd030e0584727828b82ee3a52144d61300b646240f54251828630f208bd18900b6584c08b81eb8dda2b4208bd18908c24f6c02d9653022e155cb09949b02ce2a5c17e80c2822f)) (q (ReplayFast.packedGroup 6 0x273201cc6510026526c00789ad0142176c4d54021801a32b401080390026526c1b08c8b0fde1cd4afd89c1001a5b0a01cc0210026526c007800d1392273406a86c1131640fc06789ac80431bbc009c021001a32b40098039034640fc50486b70692462457381b3156657ec3f5882f0f1a4bbc53241a38042004c81f80392312003465685850a2e068c0e98ca48347217c3f495fb156500e6009800d195a008401c800d296900e681f80388043004c0da80d5207e068a009c0132c26008208fc63f16950086007802113fd004e0f58243023e004c0e98ca88027047c1218012823f083c0f580e1048611ec11c811f13422bf417f85c515f21eac575423984721fac8c642398fee1f5408f80010a3a11ec11c8af90c4a2bf42e286c318e62baa11cc2950471047e000847b0dee32a48c6835b0fde024c08f424380be07aa11cc4530c4218e432d88290fd257ec55b420f83d60384107805f15fa0034b1d87e7156d083e38a81d5195107ae0f589f915420d54000800d195a3c7c54f8f77152507ae06a8aa0804307ac01041f7a07e28220f5c1b501aa18ac007930d13fd06d60078ad08347003c4ff408b8f4a1c6a010c2bf001e008201cc9fb01aa2aca009ca0d01aa2bf2007c00d195a003c00996052c26066401c8e5b2c0a101c318800d09e241fcb118f1c8073003c009949b2c2600e406a89a501aa06641a48ab303462bd4226808a83470354b0284070c62526c00686470b7a13c483f91891e3a17940ae8ae703663ab2045c63d20e21e8c62c4013ac26068c04580132c26046606a86c8802707ac9af88610fee1b040cc80d5001e0034b0c84070c62584c01c8013162e049402a85390a1206d462a964f175a27a408c8a0283d70354b098a0c8117022c57e41b5870e12cc21a815b02be41ba045cab3001a2b740cc96131412003cb0c84070c62526c01c90ab10c6219c88d8737134a0d2462c8af5162e049402a8539011610d40fb815b02be12cc837408b87260e8c8048ae6801f584c04581b5001e003406a8add1542148c0f587f920362aca0f5cc9315f9003e00680d50c4a526c3239189087217945508add0a46003a0dac08b0c4a526cb09800d036a236465691892ca610e42788e5b0332016c51541b5ac2628240d18a0d13f62c3c4fc40cfac76148c913408b8072584ca4d81b50116003423581a323123e840cc83671dbe510c06796b70bba00fc7ee931307b6277406a8af48117584c0d181eb0116017c4fc41eb80be2a820dad613001a0b3c06a8d3c834b26bc2bf89ab089a26ca01cc03903d6074a01cc1a506b6526c1aa8459007200341ad86f706ba017c327820f01aa2b7457a8a65154206d436c86310d720a04a7890d10639083e41789e8834b584c0d241f386ba017c52a41eb8072003429c849703a906960068cad06b6526c81181d3297e069406a8af506ba06d65328ae7156626942ca86b5036615da0d2d02300720d6c0068a03140206d44fd8533297e27f45038409141100e60d281eb19860d6c09281d50036192401c41eb834a0d6c0f581d5024a1c4c00d81ed045617bc14741eb834a00341ad8cad290e11aca4d90df271213c4232944328ba5adc69541a583d606941ad81d50c9e1cb20f5c5fd034a0d6c39581d4834b550c0d28355036907561ae836114d1004e0068a01141a281c14a861505e2004c1a3907f1be5074e0d281b586c228320d2c0d502ed068e0068add01aa28020bdc53302f505de1b08afc815f114c0cc80ae823f21945b241198b5a16c42d940e1801a32b206ac00d011632b2067c00d152102be28c90e92319022e006963b01160afc00688812bd24cd2045c1990666003476092412c763dca03dc6c3058500e61158ad680432b44565802115aa003419981eb29361894323899b0bca06cc77d963b2bd23c2a010c3330d82526c4cd868d26ae4d6c4d085ad26261bfc52d81f30231003601c882f0072193c01c9613067a0034010918929365a34b4285731922325457a8a630d8e1a9c9258acf140e11ec4d186750d0e2af2027cc910d0d00be0a19488801b013c01780392312584ca4d968d0dee1894b2996590c8e139c22c846108d20814344800d12c2430c2aa827d0b3e161c17e40699c6a3b040bb8e86809f00bc01c961329365a3437b80d5009e189432384e708b211843448961218615542cf8a472bce15a2027c0390042584ca4d90d10baa20bca6f8a630ae6046c71a810b158100be0109613005e013c503402f805e00e48c486f70c4a594cb2c864709ce11640da8689043a01a4137838d180101a62ec93c707de158402dc16705f9013e017802100724624b09949b2d1a434441794df0ae632445318af50d4e30ac567402f804200e48c4961329360c9c01f8af5005e41fc0278d65086e375c0368a4907de0f8c2b081d51062128cafb8a0702ce08e44ec8d94809f2bd40b481630abe15842988f6325ee417450383331d0e35c40bc8ec0805f00e4193804f005e008401c91892c26526cb468069146a28fc28e882f073615cc02d406995ea0ccc0348b890a3a5462034caf50c320e6c60a805b0a3a2e2c4e5864b0daa0bd441781b3146d016e7bc8fbd14924b34a48404f80720c9c01780212c2620bc57a833d2b3e3de47b684171a0500be01096130072462457a86a72d1a2c9c58c8a150ac620bca6f802f14c5) (q (ReplayFast.packedGroup 6 0x2a54106804f153e072c0f18a930c96169c4d041e3841a013c54f861126ea2a4c5c18a968397041c0278a9f1542083454a86d5027726842d38a92809f2a840838a950c8e013c34486d914aa3b840f9810b02761c84679413b8df21cac7ac813b1c89013e0f18a9b0c8e2a841068107152a3d345498a9708fa07dc54e8995154208343528107152a1be4378882f0396295477089f9067a35f402741f7820e2a5423e864715421b1442987970fbe20bc52a810b055e1cba0f1c20d03c62a4c7a691e7152d078e5508107152a1b5436c89a11dc246e4421881709d22a4a083caa1020e2a5c0f18a9f2cb22a64899820c83c7041c54b820d0c222e0c549410783c62a7c083945883c71b5c7a68a990332191c5b9835b154211fc37c820d03c6295458189f901360ccc1bf87a1217237220f1c6d71e9a2a8454c8199041a1494b1d923b2c9d078628d847d224a1fac3ef81e325b61d0c779413f880e1a1462140df9796420c1ad84290d162a52030c63d0c2255ec0308855109a29544048ffb1796420c86c835b152a037c4d04107820e1944713840703a217f4a5e804d195a3f547348fd8820f101c2fe852f217e483c4d0805f15262a848e38a9481770b5c12b40a7ac520d02040c081033a407a040c16502ce4cac0538553100a155c21b813f09ee0c6c0408d0d105e02ec9608f7a8177155c2a98375007e4cb46da40a78756201499585570aa604fc0b3815909ee0c6c1fa940d01fa10dc0408d0d152a2a94053832918962a82053c0a703ee3f6c68c8ea71cd63fb47e680bb282e0bd462581071c761d2a053c34d202e265454b81e1014d0eae0b3932b0aae020440284371a1a0e7e621820c80972b1c14086a507562b540258aa5174614a442a8b9b13421b6c326839f156d0eae14086a50a3e56ccabd404b85024e3c570804b156d0e761fa81490089088616e9632837f04949a381bf26220bbc493851080171bec110800a87374b6416143918d5e3aaa1c6c507087504364ce834d05050036006810c870f003420d4385801a5a7204dc00d01350d66006869a86ab003427d4353801a17b21a4c00d1c090b4600682d0866300347a8432d801a285a193c00d14090c8e0068b2a864300344e7431d801a299a18bc00d14fd0c0e0068a7885ff003455a42fb801a289217ac00d16790b8e0068b68859f003457d42c3801a2b1215ec00d14150ae600688f0854f003447642a5801a2e62147c00d15a50a2e0068b6c851300345c74283801a2b7a140c00d15fd09f60068af684df00345a74251801a0d62124c00d13e9091e0068a2c848b00345854243801a2ce211cc00d14d9083e0068a18841b003455141f7801a24320f5c00d134d07960068ae883af003435f41d38172444a0e4c2b90249069e0c68969034e3a8a0d9c00d258d069639587290bfa5a1a0d1c00d034a282450589e913fa06cc50381a303d255e465388528347003450581b3140e184450481a3141a069402689fd09b627a44b3857b036b27ec5c189fe836728240d98a0113d206944fe810b24c21f7400690b9034628345058851174627fc08289f8836700344f481a513fa042c50486c71416149427a41a5801a282435481a5195a58ec505852523be27a20d2c1a32cea28320d1ca0913d2068c3ad89fc834700345048a0b0d8247e44ff8257195a58ec25c40138566125c19b820d1a72503419186950a8608340328187002618242fe9530830f150c44d413794c20004316813727ca072208cc4610c8e59e410e850082231b647a641059ba203ea070c17102ea36ec17140afa8fe51742b04041801a0102016c6490c4e3ba423096792d5e10b4b1482a307821814202802d015e0bec05a80010f5a1584067c16505f902d60068248815f1924b3c82a50c4e1184216802d228e596420293ab0b5a37ecb1496c71dd214f432881d506ce035414781d7266e3e847cf82331f3635fc3ec8385016a0efa016c00d2d8e189c230842d019e10143249679054658a4b578ee9005a15840b48165247a13e4082402d8c9259e4152862708c210b405791472d8e033c15183c11bf658a49d596af1dd2015c0708721248a003421686051bf604440008359005904464b88e1281c3192489190eb051e1a242cd8591278d02beb638649015d035600689a9156e2bfc5f38ad4805b3d4401640cf8c9259e415183c1105e14ea057d679054614ec1e0405d8a4e066418b854a8073192415481e48043003412b852d209e1a1404d94cd08fe1b7c9c786fb0072008426584cf0222507c0c3855b02ba5842010c00d09da13bc87885fd0d0a026c2968021007a0a9c1ac4039801a095c9c786850a5a413c04d90f105ae049435f803d06b205740b181c10aba157c66f8dc08043003412b90f1299a0b5c0be86bf0b0606b4088401382b2144a007c8972a0100360068013293640fc08c89a4801b00e4009949b001a26d44d980d50d7a261a006c0210026526c007800d195a02bc35e80cf139a01748c4899e819f148ca4d800f001a0354b1d95ef131502be01c80132936003c00689cb15ea0694671403980720354009949b001e03844e689c10143145c2268738807300e4009949b001e00344c5898d08f6028405789868143526c0098039001a2634007898b03ee3ddc4c440398002004ca4d800f207e0d549868c750c1a038401c9183102a) (ReplayFast.packedGroup 6 0xd344d4808f068e405c4cd8105133a036c29489a5009e5b1c1c990bb0eb621844c887d50fee0acc0f940db869a01744d49017133604144ce86cb0d5e023c00089a501b6013cb63839309362d4a06dcba32452214c06d899e820b01741a689a90cde52b202ec34d027e0c6c02e8627069a041409f899d0332023c00083470d5e14940bd899921c64a9c4cd87fd0ff6101c3ea87df21721edc92787010726264412a93ad2776298422f417b869a041409f899d0332023c4d293b102f6266a09fc13f0231074615981de827f0d1ca46805d820a04fc047834d13462b6c0cc81d105ee017402780a515ca1494a2942f795b62b0422282f7009e149c5d88ba285ef2b0491790e3159d074609f810515b60d344d1808f05ee07445678341014a568c5724341a466013a0e8c445245e074217bc2f702f62b3a17bc1990a36152c42887fa822b120c0238114820b041408cc05f009d0416082813f011e0d1c0528635013e089c233948d15622b948f38ace820b003409f834d1346191cb2c899900be013c08c8105275659e44d2899b0b5a0f04390899707fe1f148e289a0827f0d3409f82f70637017c4ca42f7869a04fc18d899d05ee1114308899706822e0c4cd4341ac0a14bc026855886370c6c09fc08f068e017c0278635013e089c17b84450df2000409f800d033e5a14281804d01fa15640b9872111b504fe02f804f011e1abc17b8445068e0d042269579109a42c4292922f013e18d40528aad155204fc7fe829107f2179c218907d115216b42d78eee868348bc3088ac917062aaa17bc3410d5e0bda1a0c08f069a0d1c327831b133a0034b42836513322fe44c8810b1cd6399c297851f13350c6e02f804f0c220d344cb8b5511ee2fa4b0292d885ef017c027808f068e18d404f82270c221be448182252ade193c2d0860b053a29441fc82f713aa55ecb00800d1b9e0d941a142f78522184442a884d101242c432d863d1ffa2aa2047c2f706962f6c4fd86111706023a17bc34b14120bdc1c2834b242a023a17bc34b011e0cc41a3831b140259644fe82f7291a45ec027431b8696023c0cc93b114110bde3528a0885af19cc1fe8670855f184c1cb429fad6a02aa118c16502d234e2106c51f250907ce26d950908f231dc25041dfaaca31dca8441a58c22005a09fc09f2166153c0ef81af0726327208ec7e921720d5a006c13f105e2ee432786f9001a04742e09678823b047441781f2823b04fc5dc882f23162a040d28c4f001a02ac8c98019041a04742aa8cd6841b20bc09f8bb9034a313c327800d0156007497b8fa51f4e15840cd859312e6124c1d68f9a834b20bc8c58a810aa649147bf81a52326335a0d2cbb9105e003209fd18b0a5e43ac540813f034a0b0c4d082cf238e0bfa0d2c1a515722aa44d091c715a1069630881a503972e0c55941a5934218442da91f717062a9a09fcaf504fa2b3c4d08ab110022b02006ca81027e428c6d781e1034a1a5c0ae81590b32003419e81ca834b14bc0d241f79dce47fc7d341e3a8ba46541a741e18bf207320e5cf591ae2062471a413f839a4a7c5b1410793da226a047c08f13fd037e1998f7a80c320243c182950bd6179c1ff8403048241c4956908c809f2a841068015154a01840198a550276125c54a90bb10be42e443082b3009e2a7c06f8a9b22760d1c508927f1341037e083820d002a2a94030803314aa04ec24b8a952176217c85c9207132a013c54f80df071d04ee00a8aa500c227e409d8021152a2a841998c4a82772a6400a8aa5074a0834621810710be42e497541078d5e083206fc5ad0b92268400a8aa521b258244304061952e083400a88191549013e1068015154a013c54a8a93202e2a5c0198a5500c2121406f94b71341037e54a8015154a420c43087df178a1b3a030ca93041a0054552804f152a405c54b86fb006629540308ddf0d422a82030c20d0d5e0054552804f152a1b2c31d8611020d013e00a8aa5041a00cc52a804f0a4a147c54c8a9721e2125c54989f901be217c85c813f1b95013e549820d0d5e00540308aa48067005455286cd05e600cc4d0804f21b221843fb8aa11dc22d9a083cc43248500ce5498033041a041c4fc86b102762a7c1798d7d002a2a9432186cd0de2072c54a90832486217c2f084791065072e10686b1002a2a9432186cd15121c5c2f186170c3e218c54d89950f861724af28a870d2504ee00a8aa505e60834214949e820f00cc00a8aa51526190c366820d020e2a7c30886af2485041e0198015154a2a4c321820d0e3e217c85c913b15365a648428994806700545528a930c8608341a38033153e0e7c38f834d10c6265488d9699174a2a6a019c015154a083454986430d9a47e40198a99152e0bcc12b820d0d5e00545528bc506be2a82019c6af0a4a00ca027c015154a2a4c321820d15421a941af8015154a1b34179820d178a095c8fc8a96802b083455086a5020e2a540278a99002a1b6452a810b2d2a20ec3ed9260802b2a4c1068107152a2a840278a99033204ec00a8525053e4a9a00ac20d009e2a640838a951542078454b84df0df226842d38231153e2a6c31181cb1dc20ccc4fc8b03090e12141ca82f7045a00520e5c107152a2a840278a9909be08341dd86c50d4a1bac41d87db20c104ee5508107152a0834323864b02762a7a027caa1020e))))) (q (q (q (ReplayFast.packedGroup 6 0x444eb803d012e1a141284097802200ec025803313ae00f444588530fbe215440489c71386025c06084450aa215540978529136e11844f086110c7a196c32b82090532040c09b82fd02c204a47314137a3ca109c8e18c53032a40ec1f083d71f8d040e4e3810324c22792097c9d70aa2271c7f1812989b62792060c097009600cc01d89c7138611e4008803d10a61f7c3ea8855102e1abc060856109ae1b3c4ef81291fb212741c9812f136e112465b89e126fe267a094c04b006600ec42987df138e270c42a8817002200f404b80c10ac2135c36789df0d5e14a44db8129025f10dc0b192f72026536432c41298fbe271c4e184d70d9e277c3fb91e513ca1e6c7fa89908183270c4e3819d0336059c0ae81690aa60bf48f280c10a5226dc80995d92bba4c9c34a862d13c2267c4728b930b46277a060cfd91c6e3f2c14f843d1b3d025e02580330076004401e86fb1fd214a44db9213276e1a3c34a815d0abe1574775947f001e5ab201dc84d1ff6012c1b090ab217600ec4de8021137100ee1b088590e6e215c39a884d0ede3fec42987d50d5e00440cc852509725a8404b837f07021394270871b0182081c33f829b2b261e1c01d877e812f0664292854a8097012c4cd409588c206740cd8169264e164a025c04b10320044106884d216244dc4e140938096024c4eb88191391024e025819900220c84049887b10f22b541b08d730cee12e497684e509c21cd442c854b0e6e0dfc1c082070425024e008811d10be066497693b1109a42c47fe85e70e3a2792025c093009501ee060811d0ff6152c1ee807b0ee61abc976923304f2214c22b87d50f96311439f803ba90a00ec0c7404b809632b40cc80952762270204ac01104f2012a049c04b012600444d1861116d6265a049d6590096004404989b90d5e147c92e89ab08c214044e085ad09b61b1475440938096004428f91370fde215c95589a4811f0d844d4407b8fe221641ab4037802200dc92b404b933600ce02588d7006501764c28333134900ce019819900b9012e019804b223a012c019853d00f611fc36b8b9d0a2a413c0a980951e92009497184d507ce47840f783c680f7064c019805d8022488c4cc404b8096064c0198011244614cc4cc404b806606642928ee6806f216439b87568067193c656852f0352550c3b689912426017c0194011809600442c0807a80230044656805d006e2b5457e88512c761fec90d407b802232b4025803715a207641bb90328023012c01b801100ba023c1a3809300f6025c1ea8128812f0d1c047805d002200dc025809300f6025c09781298252013a097c1c514c2027c0ed82212aad04a6357861d0252565c56841298c3a36849198ad4812f07147d392cb060e382404b853b1fd1025ea648a61033a10840e284d30566000404b81a7198e53bc25e89a10ba616aa04bc4ed038a0b0453984cd0ca6025c45483e501a73434027407b800201ec04f8dcf07aa334433c829301fa18140b988db06161b7c29d8fa8812700dc008808f068e034c049810500f62fc47734105814a18d404f80990be1034e0088347007e0dd47bc956f00f5024e02e808f068e294402580110002024c03d8fa7198e0d9c13a82b31a7205647f480d3117d024e1a38a51053a194a03dc529009d012e357836906d6004402e808f068e07545308177007e0d740ea82a10a8a012c30880ed00f625542d983e928c5012e1b08af8806f00dc357836906d60d6c37d801100ba023c000834703aa024c4d084bb06c205dc57c861100f500de02e803715fa00dc0258011011e0414aef8685009e2e8c4268ffb21762b0a082c6af006e00440258347291a013c56e8129156500de0258011006e14942948cad2bbe013a01bc05d006e012c008808f068e0414575921910a61f543fb813703d25ae453482b3092e077c5634105871e02942d685c9009e268430e86030d86306456386852c7500de352804b0022023c082838f014a172402789a10c3a00da082c04b020a1a94008808f025e577c342804f157a14a4a558aac825f1b04352808f195a14943378c67157a2d9c24b8bc8820b004430b8105195a14946d041058c2e577c02785291b41012e008805d011e0d1c082804b15f24a8442f90b91746013c0528635013e48bc57282272646049456d85512b5213045d9404b8c220414352805d011e0d1c097870110a621343ea87f71ff6132409b81e92c76593c02581d114d104de3428fa7158e07441b3412f8df6004404785250a5232b4027819f080e212a082c05d0022023c1a38afd15ea1abc308863b020a32b43428eb520ea218c93788090a5204bc02741058a4a223c90e8ac3092e299206dc6fb14c20c3a008c05d011e0d341a389a90022268c30886af01b62674082868513321b2c1b090bb24de218429487df009e04dc4c892a9295904de09b899f155e2692082c34d0022268c357805d135218ec308831117d1036e1a68011134601744d49579109a3fecb50401180ba0d344d4808f01b64b64008899d0d0a269490a8be8802301741a689a9002226543578129132d00461a680db020a4b6402e89a9011e04fc4ce8011092e0d841b38fa680230d3406d81050ca221cc02e89a910de2fa400894ac827f0d3406d810500ba26a4b2d8be9067e2692082c5250a3e14a44ce899b2cb6013a06dc6af00ba) (ReplayFast.packedGroup 6 0x7ee313801483f3188c00a41f38ca217520f8c2a1002907be230801483d319442e941df854600520ecc671002907463368014837f19ac00a41ab8ce600520d3cd8f1f85005e308851b002d048635890a48057048401540c5845603120cfc011091d00e60368038831f0574174417b8a162f52091c6070245054e3658bc6828f00449fa4145843e0e720a0c56b06cd03a60fc82aa818b006c56b40a78c5a070c053401584fa005429286af00221c1442b87350332152400a84e315e901ee29286af00221c1442b873503321524272854b10b21cdc1c0837f040e01ea00ac0c5159e005413e8af9202e03a2062c01515f2031456086cb04fa1abc1b0871b0022217c85c920717461c0c4d18a9f0bc648bcb238ab1088a2cca068c14d092100560628cad04fa03440748acf08ce14bc011920f2d1637441e689a115620eec7e48529002a101c14640e9818a2b02068c27d0a3e0044558914d0fde215c94240c5818a2be413e8cad0042206456740c5a9be32b2060c6351c3e29dc21a40b9809200f205bcd331b7902368d08f9e80930d1c02480b91d960ddc7ac808d02be02dc3de80e9018102de0a980b701834bdc5c6408d81720d1c0468174816f036c8de408d81723b2c68480b706ee3d640248001057e00a407e82e11e0253a40608067232635fc039808d0e961de48f98f23061a2e32060c1410436326c6908bff1f5102e601481591bb63e9c068849507863ea2059c4951f4901260598159009102ce76583771eb20f4c024cddb005202cc1638f590172292402440b9868e00a419880b30182093c0ba40b380220af2014c03f02f6342411d8147068e0db47658029033a3ea429e803f0172000c7d281450aaa3e9c7d084171b220f743a887b508b6346c24984d11f3500a601f817b1a1202e40148147068e0db476580031f4a05148148e01018a3e841728d7f01661d2c3a387490ea63ea497d8233031e0f2c3078ddb180e39120c7cc9b040208240fd8f011f563c8c46e859d265206ac25e417b828e0d1c1b68ecb00063e940b28ddb092a3e9a0a3c7611eb104ee00892aa826f114c226824481d72e349fe81cc80df10aca9640659ee637a47e38dc31fcd015e75381851cd501467d48da3031239aa001d241033a154c001806f09da0fb40408b808007000c9208051026e051c0328a4900ad01969208557026e55fc0a3819d0842000c028855303263a8c985805700da0fb40df818e80af06742698bd9274a3342001d24100a204dc2ab8ea3044a015c03293612616000a032c13700a249040cf80572ade08941b3830b06120c1c2a98557028e04ec03284ed1a4a097c68685ef1475019606183ed2365000e0289241033e0d9c1848307033a0cdc25f84ed07da02046f183250102051c0ce88490aa6155c0014057a482067c1b38309060e06742a98557098a01bc13a84ed07da0f9c0408de30005014609b814700a20d448674051826e051c0d3813706a204dc1128137042e49040cf8057042205a40b385570ae20744032806d02f60d1c028860d0c5e58dc143835b01d60074a1240eb8aae0ea4686867304f603ac59d8243213a2cba0e8c06500da074409b417b80ae04dc0bd806d00ca08441a8833d0dba16940e8c5ef0bfe05a402841a786a20d1202bc1372482155c1fa84c5043e50a422a8057073a0b746e082632782387c39985dd0dba18bc13086072a7d067e0cf9241001a537c04086f9026e154c678821b042e51dc39286890d2e1a541778c24833f05ec920806d29be051c27b417ba48204dc2698351149104de920817b042e051c09b84d307da069a0bdd241033e13b40bd819d097e02d20bdd24109da01242ab825708aa05ec0e894df06cd074600681d51a363e9c13e851f159d067e0cf80d100de0fb49208081034f154c5c0419f833e069c19b80b4834f49040d38a8d09a5069e920819f0102051c1a283cf0aa6155c0c981a707ea0fb40b4847529b604940c741a789a649020cfc1471eb9063e507838682f7115433941779d1238e40c18d7480073cb46d18e6b1bde3fb45ab8fdb1f9a07fc090800282e7004418e413f806607aa09bc2171c8504be1a98cac82531824adc410382ba00f207cca9d00650376008803c81830b2c01e409782b22eea04ac58b26e9002e115822d0015023e2238fd480bb414c7d8861a8097182400f8023299e160c2b6403b8bfa182436f84d5099e13b48a481f1103900ce02580330df60044357803b25da32fc1c886e3011e01744eb89b713c2577401e92f702c602548098b1f1c261a3c34a800e80bb0044025803b25da32fc357808f0dc601744d98a950d9642ec23c89b510c21d6c26d87df132212a493f89b1077626aa02ec01100760d8402592ed0d5e1c0c0478097201a21843fb87d510be178437186f1018226644d186cb08f25774b638833134a058c1c982ad189607cc02e40c1802200ec02592ed0d5e023c37180c104da2712060c04b202611dc347801100760d841c886af0e06177c80688670e6e21843ef885f0bc21834371913b0de21b2c255883304da1fdc3ef8361137e2bd462584db19fe0cd493e91c9183a1b3c06e80f907661d7c2e34097802200ec189408f804232b201dc04b0066215c42c87350e6e00ec04b81990a4a4a9c4e38199009600cc008803d011e09441bf84970d31025e01d804b0066)) (q (ReplayFast.packedGroup 6 0x50347098005802a002c002815f0086158437c82c10b8605ec00681610be2021c12a82a10e421be4070889a800b005400585c30542010c2b08005058205ec006872104021be40448001128204cc10b83431b760b54047d06f04063732044c3cb05c20c4c1288174800b005437c800b0086158416085c302f60014043808904c60e62044c00d002a1c8437c800b0402010c2b0821112820b042e1817b000a021c0ab80e3000205d42e1817b04c60942021c00b001a005439082010df215440218089012a343404740958b864be41278940811f010c1b6804e81130054021800b0b861544100825f037e07e4712820104be034a021c043002a0034390800b0df2058c3de813301de03c400092f7001a058c2a882a127f21c840448b8716ea0b5c261834b066102260058163054208041638229020e3fda021c015001633740af800d02c217c404483450b861be4100890b03f238940ff855101c65acc15093f902861c84021833f1ed204046dd80e11006023c2bc836f0e45023e54a8cc5077a042c0b9803c808700542a881ab01ae051444d40158542002c18c855d248a005402180e32d66202a021c3190aba00541509245001a2a140a18275005f0c4427b401585420c642ae92450536003437c8015150a09d41e382632ad9005618c82a10aba49145d3855e801708040058095054214bc08880150aba3dfc0d49245299a0b642af9193005e36c416284991b350056100800b26ea1a5434b8689022206a40ac815d0b3214bc00686f905ae026c6128f4e801704bc047815d02b20804005882f0e4e1a5c121400b825e010c00592e9011e05740ac850b0782080437c82e7042a07e4523400b825e023c021815d02aa510c0ac85090a6608040c6810305d613e41738697056a060c6a8800b002a4e6c5d685d68207026c0478103025d06364f690288017002c6a84183825e023c0ae815b031904be021808f0a660f34100856f28fe04bc9a681e0825f0f34021808f0ade04bc299850904021be439081832536428c58d8b291a96094402c81d68307023c1e6856f28fe04bc0b080b7975602dc24a8a30825f0f340218533011e14241e0880317f215bca3f82f9146103ee1a984d908a22c42047c0430a66080437c808f0e4e4d3434a80fb253e2d8c146851281f732b4100934d008614cc0c1869d19ad023e0db80430a6632b404785250332004494288570e6a152c7468548811f08ac0218721079a010c299812f01f63dcc65686f90a263f8c1c6828d0692060c19985d705f6023c107422b808614cc1e682010a0e20bc14281f9162608ac2eb8267025e0b0c7dc8fe31faa259c209823884cf32b417c90f68457010c4178df9079a32b42998e631cd237fa0dbc201036d03ee417826701f65934a9093010455099e1e68cad2a424b04814846d0a7d08ae65681838306384a0dbc1fb04cd060e0c180430a6620bc1368d4b0235060e1e6853e8087550c100822b030606dc65683cd0df20f3c15b885d05ae0cf42fa8e85008619741c443cf8456060c9db8cad079a0f3c542811b1a9611921e7c22b030632b41e68511229611920dbcb731fe2274c34e81b6830708ac1e6850f0a224edc8278487081a4ea4656942516de39a474f8e610306365a121c599078108ae1158242860f0044161422b824a08ac1e7944307aa4ba491e887f060e37521eac3cf02aa05740ac94cd07a713e41e043cf995a334c1e6c201297a13c21e5c3cb04a230321e5ca13162a05d21e4c25117c10c860b682532a590a362fa80c7078d002e00082f7051a0c841d1800a8787214c976405780ae3ea218cc6d90475068609e80010786068418c8a38878f452c18d42db908a0b6a1e2d5330a750f0e00084b103410f0604d803c877f17ec6978d4f1c150b8617081ab0626385a1dac2110cb90ece7158e81030635a21d5c03b03ad0ea62858262874b08bc05a439fa11e42ba1cec05f1206013a1cbc67906a2294216bd5eb14120cac1998a6481831944060401585ae005201cc039002904460888014805b00b400a43958d2600520bec17d002906b60d6801481f703ec00a426584ca0052102c20500290e463748014845308a400a4387abba00521b6d6af002903a632880e8825704ac00a436babbe00521b4d27f00290d9665e801486bf1944b304117822e00521abc59300290d365ee801486973a8c00a4345886600521a1cb43002900160028014867f2df400a40d981b2005219bce9900290cd64118014864b159400a432191c6005218dcc6d00290b4632882d08627575c00a42a985520052188ca8d00290c3ea75801485631944158430d8ca22cda185c651126d0c26627801485ef162400a42ef8aea0052174c47300290b96328904885c35a4400a42dd92d200520c6c18d00290b2eb638014858f59e400a42c1963e0052156c97d00290aae49c8014854759f400a42a1acb2005214fd64100290a764b98014853758b400a426d84da0052146c94b00290a1eae3801484fb523400a426984d2005213dc6512ad5098e47f801484bf4eac00a41098212005212ac6610029093e2be8014848b43f400a4243a152005211dd0c3002908ce2e48014845b174400a42218b9a005210fc5cb0029086e3348014842f199c00a42138cca0052108c6630029082632f8014840f192400a42018c8e00520ffc6290029) (q (ReplayFast.packedGroup 6 0x4ea49f5945b02360d8c7f940398046000c2a9852d0072503417e40398006154c011803b14923b6c01c82d6807701ac033914701ce0bf201cc0030aaa154c01183f70a5a00e428994d9179d00e6a6c8ff28047000c01183a107de14b48f2806d00d6006c2a985550df614f401c803d013609cca9d80e9007e350432a81a7094e0e6a01cc06d00ce059c0b48039190e08bc1a8862f049a2924063803b1bda3f647528d171b3e3de4787874d27e500ee01d804b93ee339201dcb0500964f4401d80650e95012e74b8d4d19923a6a01dcb0500ea4f443a38753092a349c6f28de7087a02a201cce031a8a039401f401fa4225434289401b8036000c2aa819d0336081c1ab401b803e0594001852d0036008c2a985550a7a059c01e8d0d152a00e426d801105e900e67dc8ea11a2a10947ea401f8036007c011cf4b1626144a00fc0f30005006e00181590aa60bf4001801b02ba05642aa801f0046134c1d7822d035633e405a4023804601b41d081cf016a05746a88b49056648f200fc0030aaa0d2a00dc00302b6155400d83a707de0eb4033806b072206ac1ab805502ba520c0e082648037000c0ac80f280071bec01d8125033a066ca66801b003e0134037800304ae1a1423f86df081e43c4827809b020201fc0eb85f502ba012c192805d0b1a06f426984ed2c21000e026803b024a006ca12819b000600e42ac4003a99a01bc026803b024a006c8338003010205f4288815d07a501be026803b070e056c9db403980720422026c03b009a049400d9425299a067403782b100fa0d9ca6d81ed01121a14a7381bb038652dc64381e9141d01f601d8003024a006ca12801f0336014491293a9209a072418f84ed03ce134a037c03b024a006ca12801f033606742ac806f00a24ea4826938f05ca4e52037c03b009a049400d942506ce536c0f6808929ce06ec03780bd02b201f2044c09b016a00f4126815d00f901be092803b009a0d9ca6d8559033606ec044404d8076066c092800529be06a4026806f0ab2056401e809b056a2d240c780898386076c18240879e0633840d5407f817643c4092847f0756095a01dc07f0176533487881250abe157427781d7007606b40de82e8807701fc2ae90f1024a095c05d938f03ae11fc01d855f07e2452c18688c9062a04a203fc125003601fc04380890156019c06484f70ab5023e1b3857b0009022603f880a810f049400d80630156202a03fc125003e54042ae407d8252144203cc5ad071e0c9a034c07d00a6001430880dd00fe00543528147105e537c42c804d0e6e021c0c98561088a022419e82d700f201a405785be811300143088015028e215440480dd06a200cc33d8a56810f001406e8011001a0d6c1bf8c1b05ae0d44019407f800a2b8c03780bb0099014e029800b21ae32b488381310a6616f477190ed1faa11344178a5680f70e7405a4053810e0d6c03f8cad0332014c044807b15a10226292808f0275021e02980870126080437c82ad00be299402786d91fe2022429a4093810e01fc049861f2b31021e0298201010e3fc429a80c50db201fc65681990df2017c027808901262a74047c8570e6a58ec2928548811307c4112834d0256168408a8401072a160c46d82bb02263132043c07f195a004452d827914ad01fe6568199059e0a3c13882fe80a7014c03ec82f0639014e41780110c22014c0cc8525034a295a03cd0a311c2046c196835e80df06a4297815d0ab9014e5388b8314f5005656882cf0c22072a002c005033a00540b2819b00160804029806f00e307bc1ab829c80a700140ce82a1002a02040ac816702ca50340cd800d0a7a080437c882f055601fc7f4855506ae021c14e80530146509413a807d00e2081403c8e9280a72314029817680fb0a8437c800d055601fc29e82010aaa0d5c14e8087084a01f4102937104ea3d1c6ce88c502ee35b437281b2810f3f440298f8c80ff34140298d1280fb3e1c7db8053860e136c0d94015905e00140cd8201033a014c2aa8357001a005413a82a11e8e4a7c1a581df00fa01fc0b488bf04020d5c005829d00dd01fe6a882d706620eca03ec00500a615541a5819d033600547a3820106ae002c2e18cdd02ba3da4173807e80a70054002819d03360a84005820104760c6402986970d2a3d1c12f82dd03be0aa4084855902fa0d5c6dc807d02ba166403fc2d70662371a03ec00d04ea4a7c5b7806f809e00be294851d051d0056002819b002a0804163802f03a207e410282fc805f08041638005033a066c1929371002a0bf200ec1fd06610066110821f008900561508c71284206aa002c015000a00bc0b692f702de003439082a10016080437c806f04be006412980cd04a20c8409189610002007403f825503f215840078e251162335468e401984be06ac189839904a2007400c84891636384a037c015000a00bc0b7816d25ee0034150800b04021be402182c700de0d94187825b1022384c967808e80df1be4100800d002a0014017804302da4bdc0b7872105420944000806f00c628e4709406f80020b1c4b082110ac2003c709404382da094c10980cd12c201f4135806f005900be00282a1281a384c021800d05421be413a83b50ac2050c0174043800a003400a87210542002c10086f900864bdc13a817103560c4c128825d285e03f4a7b40438542) (ReplayFast.packedGroup 6 0xd8401d839e802f005415382b9027e185414a800909fa00341b0863b05e20a0c01082c305fe0e7c01886cb0dc2112c227820b011611240ca87410fe614ac00683610e2a0b3c7d380ed06cd005609f8615001200341b0863b002231841788add00421abc75a91ee801300341b08015026a002200ac361051e00446308ad08013003440c800d002e065c0ca81990c7604fc1b0839f0e3a218c404907107be1114433873710be1fa43e187830b5a013c30a829505720a9c23d801506fa018411e85052a161cec0a8814f02f220d422182410762088c00483b7077208dc1614015827e0a541a3833106ee005401d827b007d00ee07681b2802b064c52887bd002a064c006871506ce238430096b30c81005e027800d0c761c744338737027e0a541b0838106620e0c1948011068e218c4049071088a0e7c00a8173065e0b3a00aca510b5a328c98980a7064d003601d805500d20bcc02e800d0096005c0008047002a0cbc09f8295007e07cc13d8275016216fc0ae8eda808f00ec02a806905e60174b3a804b01ba00f40d982c30e620a3a01dc05500d20bcc02e801706a204646e78635013e55bc01d8f47044e2944023405d802e01741a8803d00220a0c02f828f01420bfa02fc0550232240c02ec05500d20d7465690d700ba00cc3578c1a80bb07ac1678295065e2884b2740558502005c0088055007a0d440198295007e006c6568e0d0b9e4cd202ac281002e01541a880dc80ab0a04008861100aa1c2402e8033052a14f401f81f300be019c56a405f81ba101c010800328b6399c02f818502fe0194752405580ba0a0401982950022184428f9085007e2b5442a81f3080e0084001880928b62adcac4805f00aa075202fc011210a21544048ab70cf611140108ac708f221343b788530fbe101c14a803f01ba1abc60d81930ad215840a6816309ae064421786cf28c50176140804f0a520a04019804f00221844384885510125aa455b40598dbe0084000805d0cf2241c07e8a74802f005c03482f300b20af402f81272cea0a3c16192990f321f8caf082ce80bf016414182ff014201ec147405980d21844008805f009e01640378a01033214940d289fa80df012c0da405980220d74358931706560484429885900661e3439b82252b7d01560768afc802f0a045068017070a02d41d28ab7262e214c3cb885510121f0c3dd90b90d6223d447c86110c7a2e0c56a8021158e03dc94c8055009e48bca65809f088a47945db819f28c60a6414b83bb0b6e343a02ac61108920fec29481c7216e10741578073052e074a00bc28100de2b841c286af0dc6215c39a8855101202d4027809f0c6a18441d2803d0332005c91794cb088a0fac02a838b013222a4809942f02c205745f18d5d1b7a123467a8ed90a9a04b4048944109021d2a00bc199070a2b5400b8ab680ab027c31a922f2996016422283a30bfe18dc0cf829104c2070409280551b6501be30883850a5232b40cc8453109d01b611292590801019e42690b110aa004491980611ff901960ae8ee680bb0d4453081c50525016e0d78570809714bc001401fa866007c7d0404383ca2424140403b8df2193c42540238abe4ff42b0401f826e0b4200dd4430179004e00d8043003e000c29686fb000a012c009940d00b6000401d850909e607dc1b0802280b7000c2968013281a012c1848043000a01341e440138096158402180030df600147098b8d07520d9c05a805b02c203fc009810880b7010c05b804b8086000c29686fb0aa23dfc02d8e131756355402583a91fed010e00d80030a5a010c2a88f7f00ba016c8c985688087006c37d828d015e098c021405d8036000c97b852d1ec63dfc18891932c72011202dc13d09ee516c1fa8336809b081c0f881410489007e00f82dd000602d400d80430a12001400f8afd000214b437d804d27f21e2427980af235602fc0c091cc809b000c05a801b00861424002801f15fa000437d804d015e2e345188d4906ce1b9418085be809b007c00d8043000614b42a88f7f0356464c7fb83d11aaa012e11a8417009d010e05a86fb000a00ec7098cd725ca0a341b3817102da144c13f82b305be385201dc001000614b437d8005281a05b497b81cd06ce06845948207062a15842838285042e165a01cc6c51d6e46fc0a3401f8072007c01d80030df6084c06380eb04120fd42a8852d09ee050c08b850b008500ee001852d0072508c1fa8551003e00fc10381d903f20ebc27b81431ede374c24c8f6104063b4a01cc01f000614b437d80050ac2086c108803f007200ec771837b06e63dcc7d292cf0cba28c201dc3550a522ebc59f4039807e3b9c1bd8bbf1ef219749678baa803f000c29685550aa6007c0ad81590a124af4a2e852f0df6057401e809b007207f41b340399b5e008c12c80391cba06246c94039882e012a011c0b31bb5007e00185530046007c17e802309a6000c29690f5003e154c2aa852f281a059c01e803b0136004c1b340238006154c011803900b60f0201cc06700d600e4011801b0006154c2aa852d0a5e0174a6c81e9246a02b401f80cf1a1a31aa01dcb6325ee343454a8259011900e6011806b00ce000c2a985550a5a14bc1fb8039000200ec0268bcf29b201761b381d51f363e942498fa6809b000c296852f0df6144c8a38ff316c6377c1b3403b8df6)))) (q (q (ReplayFast.packedGroup 6 0x404c0b581690d2a3a3c00782c08017001c00582bf05ba02d200cc00700260032005c00b006e002c167800d00160064010881915a1002e2d6800b0056356441d8ffb06c24a84015400b801a001c19985ad057e004400586c11ab201a441e883b009e42e47fd81ef01f2051c904809f0bbe17f483981f106b60bbc036400b801a006401080530b5a002c26e96aa8017003400c802100a61aac2d6800b009e19fc361851f000e00340f780110b5a1c1442a884d223642c427f912507f200fc904823300664a2c00e400b802214840d8867f001500660068007003216b415f804b0026026c1b582cb15860e4c03f802b01f2360c429801f0fee08cc6ac806f2d55012e0068019057e012c0cd80312812037c561404b80620afc003800d0536012a00cc007001a0afc2528081002600c400c804b8abe36fc2ae9429227d00660068007094a02040098031009e0afc0cd819d281200647bd932900960ccc7e6806506b20b8a032c6b10c3a45ec008805300ca490a040c2bf010202d202ec00700ba0032040c00d000e07bc2529209245e00c40be407fa6be4afc6ac407d8d521adc504407b80560d848d2806680f3001c103828680eb0d840154073805611c417f4015a5120052037c6c3008d01a6352850d2005019e01592a121560b8a032c643023d01864268ffb2401011600382b309de13b425f8045010e05ac0b2818680bf001c151405d80620a7a02bd2f702c60efa017c057005e005e003801680b70d440824057801a015c003801280af001c1b54005800a107a02ac0050789014e0028ad480a3001406a4041800a0102026c00503a9012e0028152808f00145bc4043800a28ba01fc00516c100ee0028ab6806f001457e4031800a14ea015c0050501009e0028a26803f00145bb401d800a2d6a00dd483037d0036002801b003a14e4006849706ce075400f80270056057405c402b800a14e4a308b63098e0e32013c0050df6001ca2e828d28c1007e002801d0a72006c006849703aa0d9c8af8cac801b007c006801b0df6001c05a8027051a098a013c005000e0134709401f803a006c37d80070a16098c05a400d803600340ae83c0801b001400d80072c32175c1e0816928c200342059539066d007600d801d004e413c002801d0036009c9209619003e32b2013c00702aa05740ac815b1e9200f4092809b056a2d2427c924103864ba417e80d9040900960028366803f03ec7f2401b803e001429b8007004e006c02881f510e20cd200dc0050a6e009c6668007004a07ec01585fd0062006c4034031800e07d443881d88057001c0fd8ccd022e006c0fa8806804f001429b8ccd000e36aca2e94250106081c02b8085004a07ec3054025800a14dc6668007009e175c7ed8027004a09d41e38116804b00940dc815b0272201a013c0050bae013c29b800703f207fc01381b90196030c0359490804f3f6c02780259a32105c7f4401f800a14dc00ed11d1959006e0028367000e081c0fd8cad0b8633744858547004a03c4071801b02ba202c32e8dfc8037001c01e827d0039005652b8b3514c9002e84c905b22dd0016003800500a6006c00a8007000a002c14782cf2c9e48e4b62401b800e00146564015800e00146568015156614940348007000a58ec3529185027500562928015003644cc003800b13fe00dc034401b8036004408e87a12be201a200dc0070016000435280052c76478c02781fb0a4a01a4008832f2d720f0c8848aca802f09a40274015800e002c56891370fde215c008820c801b10dc06940098d523ad4617800705ae0cbc0008317060614748ec881b14be1fac0fc9286800f001c008800d06c2159a003c00d002a001c00b871506ce006c0278009245e532c1f5831d080e027c00f837905920c2c060833b069d007eb5088610f2e0d8401080032b56007c8f28551011a091a00dc015000e0034b5088610f2e104400d831d057a007e94c82c28037005c003800d0e2a0d9c010801a800f001c00bc017051d001e006801f2d42219c39b88650ee21294179801506c2026c010803d000e009c0cc837f07020ca414c8297006249cc0a6816102ba062c6e98ee309c200aa018c04f0a460772013c0210505005e00a800d0c761c7442f8031009e002443387370fd221843c6886306c20bfc00b83ff029a0bfc15e809f0f8600fc01d819302f205b40b8844101ea415c1a38445004e15a402d403f86660b3a01dc37f07060d1cab840318da20032013c2cd0cfa0b4a00fc015001a007c07682ce803f0d8416784c910c21fdc6ac8cff048d006e0068361003d005600a82ce802f548c17f401580120d4400683610992218c01e8809123a005400d8375002e1a0c52f8027014a184c0274017801200341b08351007a006c1948375099221843fb8863101200c42d6801680630d4415991a70d521b0437380272c760e5c191401b801a0d8426488610fee006c3548540803700341b08009002a16b43418017a62601e200ac715065e010c35484ad071d0026004800d06c21c5409f8295002e0d1c1988015021a00fc5e581990036219c765873706ce09d41c184970566036c709832909e2025c1754015802a005c1a3813f0c2a0a54004800d06c218ec38a802107360bfc85784790dc2218443287df0ee200c40b98367255e06440c980d0806304fc00680170c76) (ReplayFast.packedGroup 5 0x27402284bf04620b0200ac07b051d0026003801500a63ad41b0871b10c21f7c00b828b054a017426d804f00120da414486cf04dd005e003800b002a014c75a83610e36217c85c88610fbe00443579207197e00cc00b8a09145228740d184db06d21b3c5194015802a00ac75a805d240a013a00ac05d0681001600c8005051e003401384ef000a0054027802b1d6a01d4b0a4015801a00640cd801f00b600340038027029200540a1801f05da017c10c802c803f0034005800500be16b4015802709de282412382fb159a33fa00cc007001a009c0a1814909de00540018551003207ec02f8055245e086417680b4800b001c0068027000a000c2a886fb0022066c0318013007a07ecb148387080e02ac0b1801d0399001600680070022009c0a18149027a13bc26b8015000a0acc5308c6306a206bc019801f1d6a00d435280f914fa21342d68ffb0546013c294803103560a4411f82070bd206fc83981f906b60dc201ac00d003e009c2778ac3202e2b4200fc005002a298401382b300a600dc006800706a200cc30f814918c60004008814309de135c07c88530fee00d42d6821912c63adc01c801f0d860bdc0234035800e00341518035009d0016005800d0022009c27784d714121abc020805300861b141068853109a1fdc85886eb226e0012020c00b001a009c50484d70d820104027804b006629f42d6805e809700340038041009e07bc0fd806b013e09dc0f882ee8083002c5048011200621347fd804a806300342a88fe8804f001c006800b033600c450480410582013c01386c1002201848014027801a002c00380310082066c160804f0c3a004c0298b83004d012e59a800b13f5010600582bd0063003400a819b01fe0ce40a5810f0566318c6468a6100d60104018855c8083001c0068013070e0b2c0f780a702c60e2c8094015800e00340cd806500d203fc00a80130096015a00ac007001a0054015819b00ca0b04020828f009e0bfc8d290aa802b0034003819b00ca01a407f801100a2005401780330c3e015c160804f0a422b445868aa880af001c006802100260e1c04795ab00ae3a3a00ac00d00d201940cd805100224a144268ffb00290146008806d007a0d44028406d801a001c160801280d3002c0d14065801a066c09e8149004a335c0f18b8c80370034003801b07de00b200dc00d000e07bc0fd801b0355012e003800d06d60e1c97b81b30042023cad5830709b60b6a01fc00d000e07ec0f7962900020d1421b85f3080a0cdc0be831b00ee0fbc10e84d3058205b43d68804804700340ad802300ad0076006800703de07ec08b400f801a001c37d8021070e)) (q (ReplayFast.packedGroup 3 0x54008803d00160d44012804d00663e9c28f80530d5e2b4455486c12015002e00581a30013001c00681ef002a00440048005007a005c00c819d02d24c9c0384019801a001c0f7829b0ac212dc2b48207058d005e006800703f607bcb14815d02c60a6c2b08345086e17cc2578405066e4be4207401585fe002c006800700560d8400a804f00ce21843fb82cf002e0064124807d293a16b41514019801a001c00b8015009e00ac1b08067059e219c39b88610fee07bc0fd8005051e009403986a9005e0c7400d8079055200a200bc02b06c20054027800900ce217c3f4828f00160af4577800d000e016400d81ef007e) (q (ReplayFast.packedGroup 2 0x140098387080e4bdca2d800b000200440158361003a003c0248b628023002400580010022003e00680070026101c1c381ef0df6007401e8023001d002e003800d0012004c0f7922f0169002600a80110012013c294861d00162064384884d1ff6092a005c0150012013c02980110c3a2dac01d40098012) (ReplayFast.packedGroup 0 0x7001a002400180210df6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33745 : (runProg 6 (evenMask 217) (s33745,get4 s33745 0) p33745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33745 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z982 4),(R (R Z5333 u29 29) u93 93),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),(R (R Z6098 u64 64) u128 128),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2747 117),(R Z7185 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4170,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1174 87),Z5487,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u121 Z2123 121),Z6486,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z7343,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4490,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1368,(R Z5655 u103 103),Z1368,Z1368⟩,⟨(R Z2318 u47 47),(R Z6835 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3179 u64 64),(R (R Z7538 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4728 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5818,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2600,Z7010,Z2600,Z2600⟩,⟨Z3505,(R Z7737 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5369 u103 103),Z1023,Z1023⟩,⟨Z1951,Z6182,Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z277,Z4294,Z277,Z277⟩,⟨(R u87 Z1212 87),(R (R (R Z5529 u29 29) u93 93) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2160 42),(R (R Z6626 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2945 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4536 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨Z2356,Z6886,Z2356,Z2356⟩,⟨Z3256,(R (R Z7596 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5110 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,Z5841,Z1741,Z1741⟩,⟨Z2659,(R Z7034 u47 47),Z2659,Z2659⟩,⟨Z3615,(R (R Z7786 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z5405 u124 124),Z1100,Z1100⟩,⟨(R Z2001 u47 47),Z6294,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R Z7262 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4352,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1290,(R (R Z5555 u29 29) u93 93),Z1290,Z1290⟩,⟨Z2230,(R (R Z6690 u47 47) u110 110),Z2230,Z2230⟩,⟨(R u57 Z3000 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4608,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1444 u124 124),Z5707,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2467,Z6917,Z2467,Z2467⟩,⟨Z3355,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z897,(R (R Z5145 u103 103) u124 124),Z897,Z897⟩,⟨Z1789,(R Z5861 u124 124),Z1789,Z1789⟩,⟨Z2681,Z7089,Z2681,Z2681⟩,⟨Z3683,(R (R Z7817 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R (R Z5426 u29 29) u93 93),Z1125,Z1125⟩,⟨Z2070,Z6362,Z2070,Z2070⟩,⟨Z2895,(R Z7284 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4402 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,(R (R Z5571 u29 29) u93 93),Z1328,Z1328⟩,⟨(R u42 Z2253 42),Z6743,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3060,(R Z7480 u47 47),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z684 78),Z4676,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5746 u103 103),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6964,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3420,(R (R Z7711 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨Z941,Z5189,Z941,Z941⟩,⟨(R u4 Z1838 4),Z5998,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),(R Z7149 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3721,(R Z7844 u110 110),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5337 u29 29) u93 93) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),Z6110,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),Z7191,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4184,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1178 87),(R Z5500 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2131 u106 106),Z6497,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2930 121),(R Z7358 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4502 u124 124),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1373,(R (R Z5660 u103 103) u124 124),Z1373,Z1373⟩,⟨Z2334,(R (R Z6855 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z3184 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z5077 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u65 Z1692 65),Z5824,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z7018 u110 110),Z2607,Z2607⟩,⟨Z3550,(R (R Z7747 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z5382,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u117 Z2783 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4303 u124 124),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1224,(R (R (R Z5534 u29 29) u93 93) u103 103),Z1224,Z1224⟩,⟨(R Z2210 u47 47),(R Z6642 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z7397 u64 64) u128 128),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4544 u103 103) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z5695 u124 124),Z1394,Z1394⟩,⟨(R u42 Z2365 42),Z6901,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3260 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5114 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5845,Z1761,Z1761⟩,⟨Z2663,Z7038,Z2663,Z2663⟩,⟨Z3632,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3866,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z5412 u124 124),Z1105,Z1105⟩,⟨Z2033,Z6310,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7267,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4374 u29 29) u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5559 u29 29) u93 93),Z1302,Z1302⟩,⟨Z2235,(R Z6702 u47 47),Z2235,Z2235⟩,⟨(R u57 Z3010 57),(R Z7458 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1511 32),(R Z5726 u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6928 u110 110),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3373,Z7691,Z3373,Z3373⟩⟩,⟨⟨Z905,Z5165,Z905,Z905⟩,⟨Z1815,Z5868,Z1815,Z1815⟩,⟨Z2693,Z7120,Z2693,Z2693⟩,⟨Z3690,(R (R Z7827 u47 47) u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3914,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1156 87),(R (R Z5430 u29 29) u93 93),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2076,(R Z6386 u110 110),Z2076,Z2076⟩,⟨Z2904,(R Z7290 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4410 u29 29) u93 93) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R (R Z5575 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u42 Z2258 42),Z6756,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3074 u64 64),(R Z7486 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4683 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1607 32),(R (R Z5750 u103 103) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6982,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,(R Z7719 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z5313 u29 29) u93 93),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1854 68),(R Z6014 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3735,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z5355,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u53 Z2755 53),Z7195,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,(R (R Z4258 u29 29) u93 93),Z251,Z251⟩,⟨Z1182,(R Z5506 u124 124),Z1182,Z1182⟩,⟨(R u42 Z2145 42),(R (R Z6529 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2934 121),(R (R Z7369 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z529,Z4512,Z529,Z529⟩,⟨Z1379,(R Z5677 u124 124),Z1379,Z1379⟩,⟨(R Z2345 u110 110),(R (R Z6873 u64 64) u128 128),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z5088 u29 29) u93 93),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1706,Z5831,Z1706,Z1706⟩,⟨Z2611,Z7025,Z2611,Z2611⟩,⟨Z3570,(R (R Z7762 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,Z5390,Z1077,Z1077⟩,⟨Z1973,(R (R Z6230 u64 64) u128 128),Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z7245 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4314 u29 29) u93 93),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),(R (R (R Z5538 u29 29) u93 93) u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R Z6658 u110 110),Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7421,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4592,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),(R Z5699 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2433,Z6908,Z2433,Z2433⟩,⟨Z3319,(R (R Z7642 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z879,Z5133,Z879,Z879⟩,⟨Z1765,(R Z5850 u124 124),Z1765,Z1765⟩,⟨Z2668,(R Z7050 u47 47),Z2668,Z2668⟩,⟨Z3645,Z7803,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3875,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R Z5416 u124 124),Z1115,Z1115⟩,⟨Z2042,Z6326,Z2042,Z2042⟩,⟨Z2859,(R Z7274 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4388 u29 29) u93 93),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R (R Z5563 u29 29) u93 93) u124 124),Z1311,Z1311⟩,⟨Z2239,(R (R Z6712 u64 64) u128 128),Z2239,Z2239⟩,⟨(R u57 Z3014 57),(R Z7465 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4640 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u78 Z1543 78),(R Z5731 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2485,Z6937,Z2485,Z2485⟩,⟨Z3380,Z7695,Z3380,Z3380⟩⟩,⟨⟨Z914,Z5171,Z914,Z914⟩,⟨(R u4 Z1822 4),Z5958,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2705,Z7126,Z2705,Z2705⟩,⟨Z3707,(R Z7833 u110 110),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4134 u29 29) u93 93),Z175,Z175⟩,⟨(R u87 Z1161 87),(R Z5457 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2080 u103 103),Z6418,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2909 u128 128),Z7298,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4415 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1340,(R (R Z5579 u29 29) u93 93),Z1340,Z1340⟩,⟨(R (R Z2289 u106 106) u124 124),Z6787,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7511 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4696,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1612 32),Z5798,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2572,(R (R Z6991 u64 64) u128 128),Z2572,Z2572⟩,⟨Z3465,(R Z7724 u47 47),Z3465,Z3465⟩⟩,⟨⟨Z958,Z5320,Z958,Z958⟩,⟨(R u68 Z1862 68),Z6034,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2738 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3791,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z5361,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1942,(R Z6154 u110 110),Z1942,Z1942⟩,⟨(R u53 Z2759 53),(R Z7199 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4280,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1202 32),(R (R Z5525 u29 29) u93 93),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u42 Z2154 42),(R (R Z6568 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2940 121),Z7386,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z543,(R Z4528 u103 103),Z543,Z543⟩,⟨Z1386,Z5683,Z1386,Z1386⟩,⟨Z2350,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2350,Z2350⟩,⟨(R Z3233 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5106 u29 29) u93 93),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u42 Z1726 42),(R Z5835 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2635,(R (R Z7030 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3578,(R Z7773 u47 47),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1088,Z5397,Z1088,Z1088⟩,⟨Z1978,Z6274,Z1978,Z1978⟩,⟨(R u53 Z2807 53),(R Z7253 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4336,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R Z5551 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,(R Z6674 u110 110),Z2224,Z2224⟩,⟨(R u121 Z2977 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4600,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,Z5703,Z1423,Z1423⟩,⟨(R (R Z2452 u79 79) u103 103),Z6912,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3341,(R (R Z7672 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z888,(R Z5139 u103 103),Z888,Z888⟩,⟨Z1777,Z5856,Z1777,Z1777⟩,⟨Z2674,Z7076,Z2674,Z2674⟩,⟨Z3674,(R (R Z7811 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1119,(R (R Z5422 u29 29) u93 93),Z1119,Z1119⟩,⟨Z2055,Z6342,Z2055,Z2055⟩,⟨(R Z2881 u64 64),(R Z7280 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4394 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,(R (R Z5567 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u42 Z2243 42),(R (R Z6730 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z3038 121),(R (R Z7473 u64 64) u128 128),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4652,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5737 u103 103),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6942 u110 110),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3412,(R (R Z7704 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z926,Z5179,Z926,Z926⟩,⟨(R u4 Z1831 4),Z5974,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2716 u124 124),(R (R Z7136 u64 64) u128 128),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3713,(R (R (R Z7839 u64 64) u110 110) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4157,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1165 87),Z5479,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6446 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2916 57),(R Z7304 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4419 u29 29) u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,(R (R Z5583 u29 29) u93 93),Z1358,Z1358⟩,⟨(R Z2293 u124 124),Z6823,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7520,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4704,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1620 32),Z5810,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2584,(R (R Z7000 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3491,(R (R (R Z7729 u64 64) u110 110) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5328 u29 29) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z7179,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R Z5334 u29 29) u93 93),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),(R (R Z6100 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z7186,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4172,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1175 87),Z5490,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u121 Z2125 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z7344,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4492,Z493,Z493⟩,⟨Z1369,(R Z5656 u103 103),Z1369,Z1369⟩,⟨(R Z2319 u47 47),(R (R Z6838 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3180 u64 64),(R Z7542 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4732,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5819,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2601,(R Z7012 u110 110),Z2601,Z2601⟩,⟨Z3531,(R Z7738 u47 47),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1030 53),(R (R Z5370 u103 103) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1954,Z6190,Z1954,Z1954⟩,⟨(R u117 Z2780 117),Z7227,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z4296,Z281,Z281⟩,⟨(R u87 Z1215 87),(R (R Z5530 u29 29) u93 93),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2161 42),Z6630,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2946,(R (R Z7392 u47 47) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z551 4),(R Z4538 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,Z5692,Z1391,Z1391⟩,⟨(R u42 Z2359 42),Z6895,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3257,(R (R Z7604 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5111 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5842,Z1744,Z1744⟩,⟨Z2660,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2660,Z2660⟩,⟨Z3617,(R Z7788 u47 47),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3862,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z5407,Z1101,Z1101⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2820 53),Z7263,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4354,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R (R (R Z5556 u29 29) u93 93) u124 124),Z1296,Z1296⟩,⟨Z2232,(R Z6694 u110 110),Z2232,Z2232⟩,⟨(R u57 Z3001 57),Z7444,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4612 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5722 u103 103) u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2469,Z6923,Z2469,Z2469⟩,⟨Z3357,(R (R Z7687 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z899,(R Z5147 u103 103),Z899,Z899⟩,⟨Z1805,Z5864,Z1805,Z1805⟩,⟨Z2683,Z7093,Z2683,Z2683⟩,⟨Z3684,(R (R Z7822 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R (R Z5427 u29 29) u93 93),Z1126,Z1126⟩,⟨Z2071,Z6374,Z2071,Z2071⟩,⟨Z2897,(R (R Z7286 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4404 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,(R (R Z5572 u29 29) u93 93),Z1330,Z1330⟩,⟨(R u42 Z2254 42),(R Z6745 u47 47),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3062,(R (R Z7482 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u78 Z686 78),Z4678,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u15 Z1572 15),(R (R Z5747 u103 103) u124 124),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6970 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7712,Z3422,Z3422⟩⟩,⟨⟨(R Z942 u23 23),(R Z5190 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1848 68),Z6002,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3722,(R (R (R Z7845 u64 64) u110 110) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R Z5338 u29 29) u93 93),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6114,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z7192,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z4187,Z228,Z228⟩,⟨(R u87 Z1179 87),Z5501,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u42 Z2137 42),Z6514,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u121 Z2931 121),(R (R Z7361 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4504 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1374,(R Z5661 u103 103),Z1374,Z1374⟩,⟨Z2336,Z6858,Z2336,Z2336⟩,⟨Z3202,(R (R Z7560 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z5080,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u65 Z1694 65),Z5828,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R (R Z7021 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3563,(R (R Z7753 u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5387 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1969,(R Z6218 u110 110),Z1969,Z1969⟩,⟨(R u117 Z2784 117),Z7238,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4308,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1234 u96 96),(R (R (R Z5535 u29 29) u93 93) u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2212 u47 47),Z6646,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2950 57),Z7398,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4548 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),Z5696,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2372 u14 14),Z6902,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R Z3261 u128 128),(R (R (R Z7629 u64 64) u110 110) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5127 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5847 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z7045,Z2665,Z2665⟩,⟨Z3641,(R (R Z7796 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3868,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,Z5413,Z1110,Z1110⟩,⟨Z2036,Z6314,Z2036,Z2036⟩,⟨(R u117 Z2843 117),(R Z7268 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4376 u29 29) u93 93),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5560 u29 29) u93 93),Z1305,Z1305⟩,⟨Z2236,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2236,Z2236⟩,⟨(R u57 Z3011 57),(R (R Z7460 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4624,Z595,Z595⟩,⟨(R u32 Z1513 32),(R Z5727 u103 103),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6929 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3375,Z7692,Z3375,Z3375⟩⟩,⟨⟨Z908,Z5168,Z908,Z908⟩,⟨(R Z1816 u103 103),(R Z5869 u124 124),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2698,Z7122,Z2698,Z2698⟩,⟨Z3691,(R (R (R Z7829 u64 64) u110 110) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3966,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1157 87),Z5449,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z2077 u103 103),Z6394,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2906 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4412 u29 29) u93 93) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R (R Z5576 u29 29) u93 93),Z1337,Z1337⟩,⟨Z2267,(R (R Z6763 u64 64) u128 128),Z2267,Z2267⟩,⟨(R Z3075 u64 64),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4684 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1608 32),(R Z5752 u103 103),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6983,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R Z7720 u47 47),Z3430,Z3430⟩⟩,⟨⟨Z952,(R Z5316 u103 103),Z952,Z952⟩,⟨(R u68 Z1857 68),(R Z6018 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),(R (R Z7167 u47 47) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3737,(R (R (R Z7851 u64 64) u110 110) u128 128),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z5356,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z6142,Z1935,Z1935⟩,⟨(R u53 Z2756 53),Z7196,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4260 u29 29) u93 93),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1196 32),(R (R (R Z5521 u29 29) u93 93) u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u42 Z2147 42),(R (R Z6530 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2936 121),(R Z7373 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z535,(R Z4518 u103 103),Z535,Z535⟩,⟨Z1381,Z5680,Z1381,Z1381⟩,⟨(R Z2346 u110 110),(R Z6874 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7566 u64 64) u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z758,Z5101,Z758,Z758⟩,⟨Z1712,(R Z5832 u124 124),Z1712,Z1712⟩,⟨Z2613,(R (R Z7026 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3572,(R (R (R Z7765 u64 64) u110 110) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z5392,Z1081,Z1081⟩,⟨(R Z1974 u110 110),Z6234,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2788 117),Z7246,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4316 u29 29) u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5539 u29 29) u93 93) u103 103) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2220,(R Z6662 u47 47),Z2220,Z2220⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4596,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),Z5700,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2439,Z6909,Z2439,Z2439⟩,⟨Z3331,(R (R Z7651 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z882,Z5134,Z882,Z882⟩,⟨Z1770,Z5852,Z1770,Z1770⟩,⟨Z2670,(R (R Z7052 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3649,Z7806,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,Z5417,Z1116,Z1116⟩,⟨Z2044,Z6330,Z2044,Z2044⟩,⟨Z2865,(R Z7275 u47 47),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4390 u29 29) u93 93),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1314,(R (R Z5564 u29 29) u93 93),Z1314,Z1314⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,⟨(R u57 Z3015 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4644,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1544,(R Z5734 u103 103),Z1544,Z1544⟩,⟨Z2487,Z6938,Z2487,Z2487⟩,⟨Z3382,(R (R Z7696 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z915,Z5174,Z915,Z915⟩,⟨(R u4 Z1825 4),Z5962,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2713 u124 124),(R (R Z7127 u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3708,(R Z7834 u47 47),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4135 u29 29) u93 93),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1162 87),(R (R Z5461 u103 103) u124 124),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2081 u103 103),Z6430,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2910 u128 128),Z7299,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z436,(R (R Z4416 u29 29) u93 93),Z436,Z436⟩,⟨Z1341,(R (R Z5580 u29 29) u93 93),Z1341,Z1341⟩,⟨(R Z2290 u106 106),(R Z6789 u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7514,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4698 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1614 32),Z5800,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,Z6992,Z2576,Z2576⟩,⟨Z3467,(R (R Z7726 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z961 87),Z5323,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1863 68),Z6042,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2739 117),Z7173,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z5362,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1945,Z6162,Z1945,Z1945⟩,⟨(R u53 Z2760 53),Z7200,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4282,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1205 u23 23),(R (R Z5526 u29 29) u93 93),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u42 Z2155 42),(R (R Z6600 u64 64) u128 128),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u121 Z2942 121),(R (R Z7387 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4530 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1387,(R Z5684 u124 124),Z1387,Z1387⟩,⟨Z2351,(R (R Z6883 u64 64) u128 128),Z2351,Z2351⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7584 u110 110),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5107 u29 29) u93 93),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u42 Z1729 42),Z5837,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2648,(R (R Z7031 u47 47) u110 110),Z2648,Z2648⟩,⟨Z3579,(R (R Z7775 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3858,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z5399,Z1090,Z1090⟩,⟨Z1981,(R Z6278 u110 110),Z1981,Z1981⟩,⟨(R u53 Z2808 53),(R Z7254 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4340,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R (R Z5552 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,(R Z6678 u47 47),Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7434,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4602,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5704,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6913 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3351,(R (R Z7677 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z892,(R Z5140 u103 103),Z892,Z892⟩,⟨Z1782,Z5858,Z1782,Z1782⟩,⟨Z2677,(R Z7079 u47 47),Z2677,Z2677⟩,⟨Z3675,(R (R Z7812 u47 47) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R (R Z5423 u29 29) u93 93),Z1122,Z1122⟩,⟨Z2056,(R (R Z6346 u64 64) u128 128),Z2056,Z2056⟩,⟨(R Z2883 u64 64),Z7281,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4396 u29 29) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1320,(R (R Z5568 u29 29) u93 93),Z1320,Z1320⟩,⟨(R u42 Z2245 42),Z6733,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z3039 121),(R Z7475 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4656,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R Z5742 u103 103),Z1553,Z1553⟩,⟨(R Z2502 u110 110),(R Z6943 u47 47),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3413,Z7706,Z3413,Z3413⟩⟩,⟨⟨Z932,Z5183,Z932,Z932⟩,⟨(R u4 Z1834 4),Z5978,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2717 u124 124),(R (R Z7144 u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3716,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4159,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1166 87),Z5481,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6448 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2917 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4420 u29 29) u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1363,(R (R (R Z5584 u29 29) u93 93) u124 124),Z1363,Z1363⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6828 u64 64) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7521 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4716,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1623 32),Z5813,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2585,Z7004,Z2585,Z2585⟩,⟨Z3493,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5329 u29 29) u93 93) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6082,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z7180,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5335 u29 29) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6102,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4178 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1176 87),Z5494,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2126 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z7350 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4496,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1370,(R Z5657 u103 103),Z1370,Z1370⟩,⟨(R Z2321 u47 47),(R Z6844 u110 110),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3181 u64 64),(R (R Z7545 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z5074 u29 29) u93 93),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7013 u47 47),Z2602,Z2602⟩,⟨Z3534,(R (R Z7740 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5371 u103 103),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1957,Z6206,Z1957,Z1957⟩,⟨(R u117 Z2781 117),Z7229,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z290 15),Z4298,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u87 Z1218 87),(R (R Z5531 u29 29) u93 93),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R (R (R Z7394 u64 64) u110 110) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4540 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨(R u42 Z2360 42),(R Z6898 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3258 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5112 u29 29) u93 93) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1750,Z5843,Z1750,Z1750⟩,⟨Z2661,(R (R Z7036 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3619,(R (R Z7790 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3863,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z5408,Z1103,Z1103⟩,⟨Z2030,Z6302,Z2030,Z2030⟩,⟨(R u117 Z2833 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4358 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5557 u29 29) u93 93),Z1299,Z1299⟩,⟨Z2233,(R (R (R Z6698 u64 64) u110 110) u128 128),Z2233,Z2233⟩,⟨(R u57 Z3002 57),(R (R Z7452 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4616,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5723 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2472,Z6924,Z2472,Z2472⟩,⟨Z3359,Z7688,Z3359,Z3359⟩⟩,⟨⟨Z901,Z5161,Z901,Z901⟩,⟨(R Z1813 u103 103),(R Z5866 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2684,(R (R Z7117 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3686,(R Z7824 u47 47),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R (R (R Z5428 u29 29) u93 93) u124 124),Z1127,Z1127⟩,⟨Z2072,Z6382,Z2072,Z2072⟩,⟨Z2898,(R (R Z7287 u47 47) u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4406 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5573 u29 29) u93 93),Z1334,Z1334⟩,⟨(R u42 Z2255 42),(R (R Z6747 u64 64) u128 128),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3072,(R (R Z7483 u47 47) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u78 Z689 78),Z4680,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u87 Z1597 87),(R Z5748 u103 103),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6979 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7714 u110 110),Z3424,Z3424⟩⟩,⟨⟨(R u87 Z944 87),(R Z5191 u124 124),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1851 68),Z6006,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z5339 u29 29) u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6118,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2753,Z7193,Z2753,Z2753⟩⟩,⟨⟨(R Z249 u14 14),Z4188,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1180 87),Z5504,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u42 Z2138 42),(R Z6517 u110 110),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2932 121),(R Z7367 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z517,Z4505,Z517,Z517⟩,⟨Z1375,(R Z5662 u103 103),Z1375,Z1375⟩,⟨(R Z2342 u110 110),(R (R Z6862 u64 64) u128 128),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7561 u47 47) u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z5081,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u65 Z1698 65),(R Z5829 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R Z7023 u110 110),Z2609,Z2609⟩,⟨Z3566,(R Z7755 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5388,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1971 u110 110),(R Z6222 u47 47),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2785 117),Z7239,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z334,Z4309,Z334,Z334⟩,⟨Z1235,(R (R (R Z5536 u29 29) u93 93) u103 103),Z1235,Z1235⟩,⟨(R Z2215 u47 47),(R (R Z6652 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2951 57),Z7406,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4551 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,Z5697,Z1398,Z1398⟩,⟨Z2428,Z6906,Z2428,Z2428⟩,⟨Z3263,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z859,Z5130,Z859,Z859⟩,⟨(R Z1763 u106 106),Z5848,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z7047,Z2666,Z2666⟩,⟨Z3642,Z7801,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3873,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,Z5414,Z1113,Z1113⟩,⟨Z2038,Z6318,Z2038,Z2038⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7269 u47 47),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4380 u29 29) u93 93) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1309,(R (R Z5561 u29 29) u93 93),Z1309,Z1309⟩,⟨Z2237,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2237,Z2237⟩,⟨(R u57 Z3012 57),Z7462,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,Z4632,Z599,Z599⟩,⟨(R u32 Z1515 32),(R (R Z5729 u103 103) u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z6931 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3376,(R Z7693 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z911,(R Z5169 u124 124),Z911,Z911⟩,⟨(R Z1817 u103 103),(R Z5872 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2699,Z7123,Z2699,Z2699⟩,⟨Z3692,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4130,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1158 87),Z5452,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2078 u103 103),(R (R Z6398 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2907 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4413 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z5577 u29 29) u93 93),Z1338,Z1338⟩,⟨Z2273,Z6781,Z2273,Z2273⟩,⟨Z3076,(R (R Z7488 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4688,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1609 32),Z5794,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6988 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3433,(R (R Z7722 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R u87 Z954 87),Z5318,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1859 68),Z6022,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3738,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z5359,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6146,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z7197,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z254 u14 14),Z4268,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1197 32),(R (R Z5523 u29 29) u93 93),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u42 Z2149 42),(R (R Z6531 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u121 Z2937 121),(R (R Z7376 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4520 u103 103),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1384,Z5681,Z1384,Z1384⟩,⟨Z2347,(R (R Z6877 u64 64) u128 128),Z2347,Z2347⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5103 u29 29) u93 93),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z1720 42),Z5833,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2623,(R Z7027 u110 110),Z2623,Z2623⟩,⟨Z3574,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z5393,Z1082,Z1082⟩,⟨(R Z1975 u110 110),Z6246,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2789 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4324,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5540 u29 29) u93 93) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6666,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z569,Z4598,Z569,Z569⟩,⟨(R u32 Z1412 32),Z5701,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6910,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3337,(R (R Z7659 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z885,(R Z5135 u124 124),Z885,Z885⟩,⟨Z1771,(R Z5854 u124 124),Z1771,Z1771⟩,⟨Z2671,Z7053,Z2671,Z2671⟩,⟨Z3651,(R (R Z7807 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R (R Z5419 u29 29) u93 93),Z1117,Z1117⟩,⟨Z2052,(R Z6334 u110 110),Z2052,Z2052⟩,⟨Z2878,(R (R Z7277 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4392 u29 29) u93 93),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1315,(R (R Z5565 u29 29) u93 93),Z1315,Z1315⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,⟨(R u121 Z3036 121),(R Z7470 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4647,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1545 78),(R (R Z5735 u103 103) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2489,Z6940,Z2489,Z2489⟩,⟨Z3384,(R Z7701 u110 110),Z3384,Z3384⟩⟩,⟨⟨Z916,Z5176,Z916,Z916⟩,⟨(R u4 Z1827 4),Z5966,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2714 u124 124),Z7131,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3710,(R (R Z7836 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4136 u29 29) u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R Z5462 u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2082,(R Z6434 u110 110),Z2082,Z2082⟩,⟨(R Z2911 u128 128),Z7301,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z440,(R (R Z4417 u29 29) u93 93),Z440,Z440⟩,⟨Z1343,(R (R (R Z5581 u29 29) u93 93) u124 124),Z1343,Z1343⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6792 u64 64) u128 128),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7516,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4700 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1617 32),(R Z5804 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2581,(R Z6997 u110 110),Z2581,Z2581⟩,⟨Z3488,(R (R Z7727 u47 47) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z967,Z5325,Z967,Z967⟩,⟨(R u68 Z1864 68),Z6054,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),Z7176,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z5365 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,(R (R Z6166 u64 64) u128 128),Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z269 78),Z4284,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1209 87),(R (R Z5527 u29 29) u93 93),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u42 Z2157 42),Z6602,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2943 121),(R Z7388 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4532 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,Z5685,Z1388,Z1388⟩,⟨(R u42 Z2353 42),Z6884,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7586,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5108 u29 29) u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1735,Z5838,Z1735,Z1735⟩,⟨Z2649,(R Z7032 u110 110),Z2649,Z2649⟩,⟨Z3613,(R Z7779 u47 47),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3859,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z5403,Z1093,Z1093⟩,⟨Z1984,Z6286,Z1984,Z1984⟩,⟨(R u53 Z2809 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4344,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u93 93),(R (R Z5553 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2226,Z6682,Z2226,Z2226⟩,⟨(R u121 Z2981 121),Z7435,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4604,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5705 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2454,(R Z6914 u47 47),Z2454,Z2454⟩,⟨Z3352,(R (R Z7681 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z894,(R Z5141 u103 103),Z894,Z894⟩,⟨Z1787,Z5859,Z1787,Z1787⟩,⟨Z2678,(R (R Z7081 u64 64) u128 128),Z2678,Z2678⟩,⟨Z3677,(R (R (R Z7814 u64 64) u110 110) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R Z5424 u29 29) u93 93),Z1123,Z1123⟩,⟨Z2067,Z6350,Z2067,Z2067⟩,⟨Z2891,(R (R Z7282 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4398 u29 29) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,(R (R (R Z5569 u29 29) u93 93) u124 124),Z1325,Z1325⟩,⟨(R u42 Z2246 42),Z6734,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u121 Z3040 121),(R Z7476 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4672,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5744 u103 103) u124 124),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6945 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3417,Z7707,Z3417,Z3417⟩⟩,⟨⟨(R Z938 u23 23),(R Z5184 u124 124),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1836 4),Z5982,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u124 124),Z7145,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3718,(R (R Z7842 u64 64) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4160,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1169 87),(R Z5485 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2095 57),Z6474,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7334,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4472 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1364,(R (R (R Z5585 u29 29) u93 93) u124 124),Z1364,Z1364⟩,⟨Z2295,Z6831,Z2295,Z2295⟩,⟨Z3158,Z7525,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z710 15),Z4720,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5814 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2598,(R Z7006 u47 47),Z2598,Z2598⟩,⟨Z3495,(R (R Z7732 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5331 u29 29) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),(R Z6086 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z7182,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R Z5336 u29 29) u93 93),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1905 117),Z6106,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z7188,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4180 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1177 87),(R Z5496 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2128 121),Z6494,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4498,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1372,(R Z5658 u103 103),Z1372,Z1372⟩,⟨Z2332,(R (R Z6847 u64 64) u128 128),Z2332,Z2332⟩,⟨Z3183,(R (R Z7551 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z719 15),Z5076,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u65 Z1689 65),Z5823,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,(R (R Z7015 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3547,(R Z7744 u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z5372 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,Z6210,Z1963,Z1963⟩,⟨(R u117 Z2782 117),(R Z7235 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z296 15),(R Z4302 u124 124),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1221,(R (R (R Z5533 u29 29) u93 93) u103 103),Z1221,Z1221⟩,⟨Z2198,(R Z6638 u110 110),Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4542 u103 103) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,Z5694,Z1393,Z1393⟩,⟨Z2362,(R (R Z6900 u64 64) u128 128),Z2362,Z2362⟩,⟨(R Z3259 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5113 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u106 106),(R Z5844 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z7037,Z2662,Z2662⟩,⟨Z3620,(R (R (R Z7793 u64 64) u110 110) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3864,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R Z5409 u124 124),Z1104,Z1104⟩,⟨Z2032,Z6306,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z7266,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4364,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R Z5558 u29 29) u93 93),Z1300,Z1300⟩,⟨Z2234,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2234,Z2234⟩,⟨(R u57 Z3003 57),Z7456,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4619,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,(R Z5724 u103 103),Z1500,Z1500⟩,⟨(R (R Z2475 u47 47) u64 64),Z6926,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3372,Z7689,Z3372,Z3372⟩⟩,⟨⟨Z903,Z5164,Z903,Z903⟩,⟨(R Z1814 u103 103),(R Z5867 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2689,Z7118,Z2689,Z2689⟩,⟨Z3689,(R (R Z7826 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3886,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z5429 u29 29) u93 93),Z1128,Z1128⟩,⟨Z2073,Z6383,Z2073,Z2073⟩,⟨Z2901,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4408 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R (R (R Z5574 u29 29) u93 93) u124 124),Z1335,Z1335⟩,⟨(R u42 Z2256 42),Z6749,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3073 u64 64),(R (R (R Z7485 u64 64) u110 110) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4682 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),(R Z5749 u103 103),(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6981 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3425,(R (R Z7717 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z945,Z5192,Z945,Z945⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3733,(R (R Z7848 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z5352 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u103 103),Z6126,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2754 53),Z7194,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4254,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1181 87),Z5505,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u42 Z2140 42),(R Z6518 u110 110),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2933 121),Z7368,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z522,Z4508,Z522,Z522⟩,⟨Z1377,Z5675,Z1377,Z1377⟩,⟨(R Z2344 u110 110),(R (R Z6868 u64 64) u128 128),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3206 u128 128),(R (R (R Z7563 u64 64) u110 110) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z5087,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u65 Z1700 65),Z5830,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z7024 u47 47),Z2610,Z2610⟩,⟨Z3568,(R (R Z7758 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z5389,Z1076,Z1076⟩,⟨(R Z1972 u110 110),Z6226,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2786 117),Z7242,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4311,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z5537 u29 29) u93 93) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2216,Z6654,Z2216,Z2216⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7409,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4552 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1401 32),Z5698,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2430,Z6907,Z2430,Z2430⟩,⟨Z3317,Z7641,Z3317,Z3317⟩⟩,⟨⟨Z864,Z5131,Z864,Z864⟩,⟨(R Z1764 u106 106),Z5849,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z7048,Z2667,Z2667⟩,⟨Z3644,(R (R Z7802 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3874,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z5415 u124 124),Z1114,Z1114⟩,⟨Z2040,Z6322,Z2040,Z2040⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7271 u64 64) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4386 u29 29) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R (R Z5562 u29 29) u93 93),Z1310,Z1310⟩,⟨Z2238,(R (R Z6710 u64 64) u128 128),Z2238,Z2238⟩,⟨(R u57 Z3013 57),(R Z7464 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4638 u124 124),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1518,(R Z5730 u103 103),Z1518,Z1518⟩,⟨(R Z2480 u64 64),Z6936,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3378,(R Z7694 u47 47),Z3378,Z3378⟩⟩,⟨⟨Z913,Z5170,Z913,Z913⟩,⟨Z1818,Z5954,Z1818,Z1818⟩,⟨Z2704,(R Z7124 u110 110),Z2704,Z2704⟩,⟨Z3696,(R (R Z7832 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4133 u29 29) u93 93),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1160 87),(R Z5455 u103 103),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2079 u103 103),Z6402,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2908,Z7296,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4414 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R (R (R Z5578 u29 29) u93 93) u124 124),Z1339,Z1339⟩,⟨Z2275,Z6785,Z2275,Z2275⟩,⟨(R Z3078 u64 64),(R (R Z7500 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4694,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1611 32),Z5795,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2560,(R Z6989 u47 47),Z2560,Z2560⟩,⟨Z3460,(R Z7723 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u87 Z956 87),Z5319,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1860 68),Z6030,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z5360 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z6150,Z1939,Z1939⟩,⟨(R u53 Z2758 53),(R Z7198 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4278,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1200 32),(R (R Z5524 u29 29) u93 93),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u42 Z2151 42),(R Z6554 u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2938 121),(R (R Z7382 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4524 u103 103),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1385,Z5682,Z1385,Z1385⟩,⟨(R u42 Z2349 42),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7576,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5104 u29 29) u93 93) u103 103),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z1723 42),Z5834,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2634,(R Z7028 u47 47),Z2634,Z2634⟩,⟨Z3575,(R (R Z7768 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3841,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1087,(R Z5394 u124 124),Z1087,Z1087⟩,⟨(R Z1976 u110 110),Z6270,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2806,Z7248,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z345 4),(R Z4328 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5541 u29 29) u93 93) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R Z6670 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7431 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4599,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1422,(R Z5702 u124 124),Z1422,Z1422⟩,⟨(R (R Z2451 u79 79) u103 103),Z6911,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3339,(R (R Z7666 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z887,Z5137,Z887,Z887⟩,⟨Z1776,Z5855,Z1776,Z1776⟩,⟨Z2672,Z7075,Z2672,Z2672⟩,⟨Z3671,(R Z7808 u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1118,(R (R (R Z5420 u29 29) u93 93) u103 103),Z1118,Z1118⟩,⟨Z2053,(R Z6338 u47 47),Z2053,Z2053⟩,⟨(R Z2880 u64 64),(R Z7279 u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,(R (R Z4393 u29 29) u93 93),Z384,Z384⟩,⟨Z1316,(R (R Z5566 u29 29) u93 93),Z1316,Z1316⟩,⟨Z2242,Z6725,Z2242,Z2242⟩,⟨(R u121 Z3037 121),(R Z7471 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4648,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u78 Z1546 78),(R Z5736 u103 103),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2498,Z6941,Z2498,Z2498⟩,⟨Z3385,(R Z7702 u47 47),Z3385,Z3385⟩⟩,⟨⟨Z917,Z5177,Z917,Z917⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z7135,Z2715,Z2715⟩,⟨Z3712,(R (R Z7837 u47 47) u110 110),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4148 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1164 87),(R Z5478 u124 124),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u57 Z2914 57),(R Z7303 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4418 u29 29) u93 93),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1349,(R (R Z5582 u29 29) u93 93),Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6805 u64 64) u128 128),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7518 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4702,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1618 32),Z5806,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2582,(R Z6998 u47 47),Z2582,Z2582⟩,⟨Z3489,(R Z7728 u110 110),Z3489,Z3489⟩⟩,⟨⟨Z970,Z5326,Z970,Z970⟩,⟨Z1865,Z6074,Z1865,Z1865⟩,⟨(R u117 Z2741 117),Z7177,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z5366 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6174,Z1949,Z1949⟩,⟨(R u53 Z2762 53),Z7220,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4290,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1211 87),(R (R Z5528 u29 29) u93 93),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u42 Z2159 42),(R Z6614 u110 110),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2944 121),(R Z7389 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,(R Z4534 u103 103),Z546,Z546⟩,⟨Z1389,(R Z5690 u124 124),Z1389,Z1389⟩,⟨(R u42 Z2354 42),Z6885,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3237 u47 47),(R (R Z7587 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5109 u29 29) u93 93),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1739,Z5839,Z1739,Z1739⟩,⟨Z2658,(R (R (R Z7033 u64 64) u110 110) u128 128),Z2658,Z2658⟩,⟨Z3614,(R (R Z7781 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3860,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5404,Z1098,Z1098⟩,⟨(R Z1998 u47 47),(R (R Z6290 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),Z7260,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4346,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,(R (R Z5554 u29 29) u93 93),Z1288,Z1288⟩,⟨Z2228,(R (R Z6686 u64 64) u128 128),Z2228,Z2228⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7441 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4606,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5706 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2465,(R (R Z6916 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3353,(R (R (R Z7684 u64 64) u110 110) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z895,(R Z5144 u103 103),Z895,Z895⟩,⟨Z1788,(R Z5860 u124 124),Z1788,Z1788⟩,⟨Z2680,Z7084,Z2680,Z2680⟩,⟨Z3680,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5425 u29 29) u93 93),Z1124,Z1124⟩,⟨Z2068,Z6358,Z2068,Z2068⟩,⟨Z2892,(R Z7283 u110 110),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4400 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,(R (R Z5570 u29 29) u93 93),Z1326,Z1326⟩,⟨Z2248,Z6740,Z2248,Z2248⟩,⟨(R u121 Z3041 121),(R (R Z7478 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4674,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1560 32),(R Z5745 u103 103),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3418,(R Z7708 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R Z940 u23 23),Z5186,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1837 4),Z5994,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7147,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3719,(R (R Z7843 u47 47) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4166,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1172 87),Z5486,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 Z2121 121),(R Z6478 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4480,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1366,(R (R Z5586 u29 29) u93 93),Z1366,Z1366⟩,⟨(R Z2316 u47 47),Z6833,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3175,(R (R Z7530 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z711 15),(R Z4724 u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5816,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2599,(R (R Z7008 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3498,Z7736,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5332 u29 29) u93 93),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6094,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),(R Z7184 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33745 ok33745)
