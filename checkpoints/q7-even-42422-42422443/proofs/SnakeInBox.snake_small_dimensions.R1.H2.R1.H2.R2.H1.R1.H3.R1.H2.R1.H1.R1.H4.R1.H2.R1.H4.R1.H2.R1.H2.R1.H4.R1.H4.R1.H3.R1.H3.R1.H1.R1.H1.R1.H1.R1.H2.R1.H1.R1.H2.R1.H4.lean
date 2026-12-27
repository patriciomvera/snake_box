import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1022425976460066828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003056068993060733092) (lf 1044913185855619086) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 9150611980239078457396) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 1022408385884373028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 7010483406417541988374) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1089632) (lf 10134659219) (lf 10134659219)) (node (lf 797232803100295312) (lf 136353804124246) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726246480931749908) (lf 1044959922079203408) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 8117414157129253093408) (lf 8523800663) (lf 8523800663))) (node (node (lf 119857371824266) (lf 783713200205316126) (lf 119857371824266) (lf 119857371824266)) (node (lf 1548467) (lf 1026933971449806926) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 8560280119092047478796) (lf 8389402717) (lf 8389402717)) (node (lf 3244303) (lf 7969849220534656024624) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 125356003328046) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270279) (lf 1022431474152505358) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 720657310548230164) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 10603446279) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 17046683702) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 1022431475763118118) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 792716004097916950) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 16912523388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 126459138850916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118761685926086) (lf 6493920523659648335884) (lf 118761685926086) (lf 118761685926086)) (node (lf 16712016089) (lf 936836689732173856) (lf 16712016089) (lf 16712016089))) (node (node (lf 34636831121431) (lf 10604118046) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 125351037239380) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 7231799294908138962958) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244321) (lf 7674692312553558081592) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 1035923579323858990) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1022431474555158548) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 6936804515414115024916) (lf 909421) (lf 909421))) (node (node (lf 113811198713999) (lf 11677319175) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770711055) (lf 119860458373196) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1022421581366280248) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 936831192174034966) (lf 974899) (lf 974899))) (node (node (lf 963853893275631750) (lf 981902375571374166) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 927853679867445324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043033) (lf 6493974566855176880140) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980484317) (lf 846766896207855652) (lf 16980484317) (lf 16980484317))) (node (node (lf 10671546511) (lf 9371873817837565493278) (lf 10671546511) (lf 10671546511)) (node (lf 13624729795) (lf 1026938370301657174) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051153) (lf 720654012013346830) (lf 53332690051153) (lf 53332690051153)) (node (lf 3457327) (lf 7674701321951836094524) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3457393) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 963869282075836468) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 124804636852246) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859787) (lf 8117450179329202356244) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 13690830853) (lf 5436088337) (lf 5436088337)) (node (lf 7010555477762724118670) (lf 138552290541646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1022424880303865918) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 6789194540624220913696) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 7516979207) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 1026932871938179148) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 7969786150348663422988) (lf 1810525) (lf 1810525)) (node (lf 2081016) (lf 846767995719483430) (lf 2081016) (lf 2081016))) (node (node (lf 10805821584) (lf 1144001175227203614) (lf 10805821584) (lf 10805821584)) (node (lf 1026932878649892996) (lf 9150621013826612281444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892579) (lf 828740403070435342) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 8117504245614475083838) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 99517145063587) (lf 1035922479812231212) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 124803965763596) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 7969669061156398088212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171595) (lf 3506557) (lf 1171595) (lf 1171595)) (node (lf 90671650296583557193433100) (lf 9371981916323250487348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 1022425978070679588) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 8117288050842128351254) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237139) (lf 15301910628) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 125358956118106) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 124809334472796) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 7969849211738563002400) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911053) (lf 98966650126366) (lf 4093911053) (lf 4093911053)) (node (lf 1466539) (lf 1144027563506270286) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 6789068429939049660430) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 8560172052492199690288) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 138550143057966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012101) (lf 1044959917650018318) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 7674584206371291693076) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918828891447050372) (lf 963857190736281630) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 126450682986550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1044959919260631078) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 8117396137233185439766) (lf 17114718415) (lf 17114718415))) (node (node (lf 47832447000599) (lf 112159112200268) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 139653278580836) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211594469526) (lf 7231790286609372577804) (lf 118211594469526) (lf 118211594469526)) (node (lf 1121530463204868280) (lf 8560262115688654241824) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 52231030448159) (lf 7600977379558972555294) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216607263) (lf 139646433230932) (lf 69823216607263) (lf 69823216607263)) (node (lf 52232909938767) (lf 8117243010447808053262) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 7674701319752812838968) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 112162266251316) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 1007727) (lf 8117396136133673811988) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 12080021511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524510351) (lf 13691125836) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 1022435875017654328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 1044917583902130198) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 1035945570965700694) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 112156629172300) (lf 31339772796951) (lf 31339772796951)) (node (lf 1117012018962432152) (lf 7674566187574735667212) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2089087) (lf 6789194543922755797030) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 1134993975838146590) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7674593210272011567118) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 882808887366418492) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253509) (lf 3391859) (lf 1253509) (lf 1253509)) (node (lf 3154468899) (lf 1135006070466052148) (lf 3154468899) (lf 3154468899)) (node (lf 121509793849541) (lf 1022413883174158368) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 7969930269934786052116) (lf 1941613) (lf 1941613))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 786516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569923) (lf 1022431477776384068) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 7969786161343779700768) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 1035953267547095140) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 963883575726997582) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321755) (lf 8117396131735627300876) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 8117504232420335550502) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 11543167020) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 124805576613924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328477483077) (lf 8117414147233648443406) (lf 64328477483077) (lf 64328477483077)) (node (lf 3260741) (lf 990896377935134782) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 918829986595913774) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 1022407284896333838) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 6493974571253223391252) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 14362001462) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 1044959919126413348) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 738672808569372694) (lf 8523751535) (lf 8523751535))) (node (node (lf 1728659) (lf 917509) (lf 1728659) (lf 1728659)) (node (lf 12148170899) (lf 138553095848026) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 5903597691702104670220) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 882793494203629600) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6241296397) (lf 112160789856286) (lf 6241296397) (lf 6241296397)) (node (lf 68723570810925) (lf 1026938369496236116) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553297944780) (lf 666610816484802574) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227927) (lf 8117504237917893689392) (lf 3227927) (lf 3227927)))) (node (node (node (lf 106501) (lf 3375457) (lf 106501) (lf 106501)) (node (lf 783718705347707014) (lf 927837186387722286) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8560262142083443769540) (lf 1022408384810631188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 8560036929110215540756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43432789811215) (lf 86870479208478) (lf 43432789811215) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 119853210615862) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416656526) (lf 1022431476434206768) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129454063665) (lf 8117414151631694954518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 113257214492679) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 139653412798566) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 666609716973174796) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 8560036937906308562980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52231030431759) (lf 9371864810638310735902) (lf 52231030431759) (lf 52231030431759)) (node (lf 140200551768223) (lf 1117019159478976596) (lf 140200551768223) (lf 140200551768223)) (node (lf 52232909873183) (lf 6493974567954688507918) (lf 52232909873183) (lf 52232909873183)) (node (lf 3260711) (lf 8117459206319666413624) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3211625) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 119858847760436) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022413882503069718) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 8117414150532183326740) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 1089590) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 13825114190) (lf 131404458762415) (lf 131404458762415)) (node (lf 941365585509941392) (lf 1022421581634715708) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 738678306127511584) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 1117010364392734806) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680295) (lf 1135019264605585484) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608357357961290) (lf 8560009903114404757516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 792724800190939174) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 53328528793625) (lf 9371909846634584522782) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681079912863791333380) (lf 1135026961187078234) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 7010555459613533536270) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 8117504244514963456060) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 1417387) (lf 8412697181293080428596) (lf 1417387) (lf 1417387)) (node (lf 114912724033677) (lf 1022424878290599968) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 8117540251321749930004) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940557) (lf 1106004) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 16643981396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1044959921273897028) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 7010591498306157215776) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 126451354222599) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 8412679181188222074958) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718605901) (lf 846753702068322316) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 7010609521500759752752) (lf 3211529) (lf 3211529))) (node (node (lf 11476983971) (lf 117659287601196) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 1022405085738827788) (lf 118211393167559) (lf 118211393167559)) (node (lf 107598382910851810972958756) (lf 855762000834707470) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211591) (lf 972886377472131142) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 11677630510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 1022420479036063758) (lf 7047094345) (lf 7047094345)) (node (lf 1044962122311188646) (lf 7231844334202947633172) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5167751181) (lf 1089543) (lf 5167751181) (lf 5167751181)) (node (lf 103915728511141) (lf 15435874358) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 1022421580158320678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 747680007824130070) (lf 7449927759) (lf 7449927759))) (node (node (lf 5704687637) (lf 16643981317) (lf 5704687637) (lf 5704687637)) (node (lf 33538930286629) (lf 917600) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 8117206980551277395980) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114393) (lf 891800693458386976) (lf 16712114393) (lf 16712114393))) (node (node (lf 1279072875734892556) (lf 119857371365406) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 16980091061) (lf 1135024762163740756) (lf 16980091061) (lf 16980091061)) (node (lf 69825498701915) (lf 6493929531958414721038) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 972874282844225584) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3490145) (lf 1155205) (lf 1155205)) (node (lf 1035923583015338118) (lf 9371873826633658515502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 828743703551475732) (lf 6107553867) (lf 6107553867)) (node (lf 1049465172316979368) (lf 7674638249566820237332) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81605370723237347941498886) (lf 11543085061) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 1117019159478976566) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412365) (lf 124806381682736) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 855766398881218582) (lf 974965) (lf 974965))) (node (node (lf 118208171548823) (lf 125353251864660) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 138555109113976) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 7010438364923710062604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050138345532) (lf 8560081973902582349860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12819112095) (lf 8412643126002923978782) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 9371927891819419615318) (lf 5570601027) (lf 5570601027)) (node (lf 69825364418591) (lf 7231844330904412749838) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 8117540271112959230008) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335897) (lf 3285391) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 12080513076) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1022425977131155478) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 855765299369590804) (lf 1941675) (lf 1941675))) (node (node (lf 2214731789) (lf 125353251864630) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 125358150811726) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912656949392) (lf 1022435875286089788) (lf 114912656949392) (lf 114912656949392)) (node (lf 8121131109) (lf 7674593220167616217120) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 126450683084807) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 963882477960216652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696389844703002698) (lf 8117315066942334484492) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114833145) (lf 8560118003799113007142) (lf 17114833145) (lf 17114833145))) (node (node (lf 10625756950164884619280) (lf 9298140884738121613342) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 918844288368394372) (lf 1035953265466703968) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859683) (lf 8117360104038119899150) (lf 1859683) (lf 1859683)) (node (lf 3178809) (lf 972880879913992252) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1646761) (lf 3539321) (lf 1646761) (lf 1646761)) (node (lf 11745452171) (lf 1116991671688233012) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 1022438072430329888) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 6125039690877872898070) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 14362083414) (lf 97318524526761) (lf 97318524526761)) (node (lf 51132995510293) (lf 124807858077766) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 828750298675085344) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698143883) (lf 139646433361927) (lf 14698143883) (lf 14698143883)) (node (lf 136351858360472) (lf 9371909873022863589454) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725987057749) (lf 8117459182130410602508) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326217) (lf 7969840213335401267248) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 1022418279878557708) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474179749) (lf 936826794127523854) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342663) (lf 1044949469739335760) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 963864884700430380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1022431474018287628) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074083391570215076) (lf 5903633724897170210836) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155211) (lf 3416479) (lf 1155211) (lf 1155211)) (node (lf 33538393350181) (lf 9371972909123995729972) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707800064226900869260) (lf 1022418281489170468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 7231844335302459260950) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220755) (lf 786439) (lf 1220755) (lf 1220755)) (node (lf 97318457409680) (lf 138552827412566) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726248130400518164) (lf 1022438076188426328) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 846764697184600096) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214764557) (lf 95668115193886) (lf 2214764557) (lf 2214764557)) (node (lf 1548459) (lf 1035941170838765646) (lf 1548459) (lf 1548459)) (node (lf 68725718556749) (lf 5534689832924518449166) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260687) (lf 8117423173124600873008) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1022435872199081998) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 8560009907512451268628) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 774698310208405636) (lf 10604306462) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 113256140750902) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1022435873809694758) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 7010591492808599076886) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 17046683653) (lf 98966046916740) (lf 98966046916740)) (node (lf 93091568025198314593337364) (lf 15301738596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118761685926038) (lf 6789068428839538032652) (lf 118761685926038) (lf 118761685926038)) (node (lf 16712016057) (lf 8560226086891635212320) (lf 16712016057) (lf 16712016057))) (node (node (lf 52229017165847) (lf 136350046027806) (lf 52229017165847) (lf 52229017165847)) (node (lf 34638307647519) (lf 126450683084884) (lf 34638307647519) (lf 34638307647519)) (node (lf 69825498701903) (lf 7305586271203111387150) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178789) (lf 7969840217733447778360) (lf 3178789) (lf 3178789)))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 12080037940) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022435872601735188) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 7010591491709087449108) (lf 893003) (lf 893003))) (node (node (lf 113811198828687) (lf 98964972421172) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122169894) (lf 13690994764) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192721) (lf 1022424879901212728) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 8117540252421261557782) (lf 811091) (lf 811091))) (node (node (lf 963857191877664902) (lf 117654187327493) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 8412643151291691417676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354006221000) (lf 6789122472035066576908) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980484285) (lf 7674728330355460833316) (lf 16980484285) (lf 16980484285))) (node (node (lf 12819095703) (lf 963857187447930910) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 9150611998930776129622) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051105) (lf 8560009904213916385294) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211569) (lf 8117423179721670639676) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384583) (lf 3482023) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 98962489638964) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939107644646129676) (lf 1044959918186889238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859755) (lf 882786897133862932) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 13691297868) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 139651802185806) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1022431477373730878) (lf 14698602707) (lf 14698602707)) (node (lf 8389566517) (lf 6936768493214165762080) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 9060614240) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 1035940071327137868) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555817045) (lf 8117360102938608271372) (lf 53332555817045) (lf 53332555817045)) (node (lf 2064632) (lf 7674701309857208188966) (lf 2064632) (lf 2064632))) (node (node (lf 88521290481808) (lf 9372062969021915398174) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 9371981942711529554020) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 7010609502809062080526) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 936853182406590526) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 810743594062610478) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798886) (lf 8117243013746342936596) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 1116991671688364084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 1022431475628900388) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 720658410059857942) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 15435874309) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1044959922884509788) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 8117423164328507850784) (lf 2039929) (lf 2039929))) (node (node (lf 6241394701) (lf 10603642910) (lf 6241394701) (lf 6241394701)) (node (lf 104466222563498) (lf 1035941171509903438) (lf 104466222563498) (lf 104466222563498)) (node (lf 139103053766861) (lf 7010429358823966933006) (lf 139103053766861) (lf 139103053766861)) (node (lf 3326229) (lf 7674737344151785357360) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 139649654702126) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564335817) (lf 1022399588717477908) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642341) (lf 6494001592850987663380) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 918828891648401540) (lf 981871589245796382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 117654187327542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 1022420481317765168) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718383) (lf 828744801116946454) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832446984211) (lf 1135019265209892940) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996995749) (lf 15435956326) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 7305577262904345001996) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 990879885260718112) (lf 1024123) (lf 1024123))) (node (node (lf 34636696838159) (lf 8043699237328807100446) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 1035953265466703956) (lf 12819226783) (lf 12819226783)) (node (lf 69825364451415) (lf 675618015739559950) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 7969849224932702535736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 3825606697) (lf 113261777895476) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 909387) (lf 828743701605318676) (lf 909387) (lf 909387))) (node (node (lf 7600842271574581174406) (lf 98964972666932) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155303) (lf 136353133035596) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553901350691461164236816) (lf 1022438074040942648) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 6789140497428692369440) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 1035945571099918422) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 1026932871938080844) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117012018962432152) (lf 7969714092754625363980) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529118) (lf 6936768496512700645414) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 8043744273325080887326) (lf 1318945) (lf 1318945)) (node (lf 55531042021443) (lf 9298194958719975735382) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555800657) (lf 8117315068041846112270) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424565) (lf 7674737350748855124028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3424627) (lf 1384581) (lf 1384581)) (node (lf 3154468875) (lf 963869282746941492) (lf 3154468875) (lf 3154468875)) (node (lf 112713566560397) (lf 1022418281220735008) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 8117504222524730900500) (lf 7584194661) (lf 7584194661))) (node (node (lf 14026940559) (lf 688133) (lf 14026940559) (lf 14026940559)) (node (lf 8781505959233624260750) (lf 15301640276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 1022435875822960708) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 8117360113933724549152) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416458905) (lf 1035953267681312868) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 113256140800078) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 51133398294605) (lf 7010609501709550452748) (lf 51133398294605) (lf 51133398294605)) (node (lf 3514795) (lf 936839988267057190) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 112161729380396) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1022395190134030348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 846754801579950094) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293509) (lf 8560226106682844512324) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 95663954509870) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 1022408384407977998) (lf 5973286981) (lf 5973286981)) (node (lf 131407143297191) (lf 6789122476433113088020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 14630469686) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1022413883576811558) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 7010510428015306260502) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 1089648) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 139652607492186) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151174) (lf 6493893502061884063756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 8560172043696106668064) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241624085) (lf 113260301500446) (lf 6241624085) (lf 6241624085)) (node (lf 8389107765) (lf 1035945568885194836) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 8559955861018387841038) (lf 16913244364) (lf 16913244364)) (node (lf 3277079) (lf 936845485825196080) (lf 3277079) (lf 3277079)))) (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 8043708253324154880046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1022413882368851988) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 6789194534027151147028) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 1134993976576671774) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 125351037239350) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416623758) (lf 972874283179769904) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 846759199626461206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 16643981424) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 8559955859918876213260) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347548) (lf 6789194542823244169252) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10551960982613844549654) (lf 7896134291938117009438) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 139650795946142) (lf 136347495825492) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364451359) (lf 6789122473134578204686) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 7969930289725995352120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 204817) (lf 3309929) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 12080382004) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1022418280549646358) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958125) (lf 846758100114833428) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 112159112134710) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 117661569302606) (lf 131403519221903) (lf 131403519221903)) (node (lf 941365585509941392) (lf 1022424880169648188) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134155586912434) (lf 6494001599448057430048) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 3825410069) (lf 1135024762163740677) (lf 3825410069) (lf 3825410069)) (node (lf 34638307680279) (lf 963882476886474828) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765696389844770185298) (lf 6493992581253686394892) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457101795695841518534718) (lf 8560081975002093977638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 53328528793617) (lf 981871586628550686) (lf 53328528793617) (lf 53328528793617)) (node (lf 97926681115941660810297348) (lf 1144034160576036954) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 7305703364793423233038) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 936852082894962748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 11611234443) (lf 1026919677798645812) (lf 11611234443) (lf 11611234443)) (node (lf 130306960662733) (lf 1022425977802244128) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 972858889681436692) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 16912449620) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51133264076869) (lf 1022431477910601798) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980549813) (lf 7674674284960909033504) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302675) (lf 1135033558861054054) (lf 1302675) (lf 1302675)) (node (lf 136351858458792) (lf 8486466157483194499150) (lf 136351858458792) (lf 136351858458792)) (node (lf 6241869901) (lf 8560136003903971360780) (lf 6241869901) (lf 6241869901)) (node (lf 3227913) (lf 7231970450385677025328) (lf 3227913) (lf 3227913))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 1022407284762116108) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 882783598598979598) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 8117540284307098763344) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 117659421818926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 1022424877082640398) (lf 7047159881) (lf 7047159881)) (node (lf 1071983720075411622) (lf 7674566191972782178324) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017446539126980612) (lf 8926396423) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 917558) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644899552838074382) (lf 1022424878693253158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927727) (lf 6936768487716607623190) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 16644087928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286613) (lf 16643981408) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 639588119208902668) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 8560181050895361425440) (lf 16712114361) (lf 16712114361))) (node (node (lf 1279072875734794252) (lf 10603986974) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 16980091053) (lf 119853210615892) (lf 16980091053) (lf 16980091053)) (node (lf 53332690034719) (lf 6789077437138304417806) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522845) (lf 990888681353740336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 1022420479438716948) (lf 6107521091) (lf 6107521091)) (node (lf 9150634525732254580904) (lf 7969786154746709934100) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044590043142) (lf 11543814188) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 113263388508236) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 1044959919931719728) (lf 62127843434573) (lf 62127843434573)) (node (lf 958563) (lf 882787996645490710) (lf 958563) (lf 958563))) (node (node (lf 118208171532435) (lf 8926396500) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 139654620758136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 7969669056758351577100) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 114852565098911132447113276) (lf 7674674287159932289060) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357582479) (lf 8486430102297896402974) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 1026938369496318038) (lf 13356277955) (lf 13356277955)) (node (lf 69825364353055) (lf 7674566188674247294990) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522861) (lf 972878680890736696) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598057) (lf 3375473) (lf 598057) (lf 598057)) (node (lf 12416524453) (lf 136351522422836) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1022431474689376278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 8560145015501272629268) (lf 1958115) (lf 1958115))) (node (node (lf 3288473613) (lf 126452763508790) (lf 3288473613) (lf 3288473613)) (node (lf 105015105872015) (lf 126457662455886) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 1022438074309378108) (lf 1728595) (lf 1728595)) (node (lf 8121131093) (lf 7969741125347505913888) (lf 8121131093) (lf 8121131093))) (node (node (lf 5973155865) (lf 126452897726560) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 9371909871923351961676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832853203) (lf 6936768482219049484300) (lf 14832853203) (lf 14832853203)) (node (lf 17047716088) (lf 7674692302657953431590) (lf 17047716088) (lf 17047716088))) (node (node (lf 88521290481808) (lf 9371927861033094037534) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 125351842578528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 792711606051405838) (lf 827491) (lf 827491)) (node (lf 3227961) (lf 990895278423507004) (lf 3227961) (lf 3227961)))) (node (node (node (lf 7379454317793767374980) (lf 3187075) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1400995) (lf 1144013269855109172) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 87967574769696) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 6493974572352735019030) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 14630469637) (lf 1204243) (lf 1204243)) (node (lf 97318524526737) (lf 125358687682646) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632900) (lf 1022435876628267088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 7010609512704666730528) (lf 8121147479) (lf 8121147479))) (node (node (lf 1794207) (lf 774706000950558750) (lf 1794207) (lf 1794207)) (node (lf 1116994424494424216) (lf 981897974907617358) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510321749) (lf 8117504218126684389388) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 8117414165925346115632) (lf 3244301) (lf 3244301))) (node (node (lf 55528894308389) (lf 11543642156) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1022420478901846028) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 8560226076996030562318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375437) (lf 990910671586295896) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 981879283209945132) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 1022435872064864268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6789077440436839301140) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1035926877858742324) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1022420480512458788) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 7674566193072293806102) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 1106016) (lf 12013707411) (lf 12013707411)) (node (lf 97318457376912) (lf 139652339056726) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 124809066037336) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 8560136014899087638560) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093911061) (lf 7600842271570151194654) (lf 4093911061) (lf 4093911061)) (node (lf 1564851) (lf 113257214640206) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 5903624714399380570126) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 855780692532379696) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 11677859886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1022438071222370318) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 6493992585651732906004) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918813498284261508) (lf 927828393717252126) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884133) (lf 6443139126) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 1022438072832983078) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 7674674279463350894614) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966248267908) (lf 17046741118) (lf 98966248267908) (lf 98966248267908)) (node (lf 93091568025196665124454420) (lf 136354743648356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 6936642381429482881036) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16711884985) (lf 8117540257918819696672) (lf 16711884985) (lf 16711884985))) (node (node (lf 34636831121423) (lf 138549069316126) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216672815) (lf 7516979284) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689936415) (lf 7674521152677973508110) (lf 53332689936415) (lf 53332689936415)) (node (lf 3195173) (lf 8117414170323392626744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 98961684086836) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022438071625023508) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 7674674278363839266836) (lf 892971) (lf 892971))) (node (node (lf 6420178585566483398790) (lf 12080021509) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 125358016593996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553310987325458780586000) (lf 1022431476971077688) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 972859989193064470) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 963857191810515078) (lf 117656804655190) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 963882476215369804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 6936696424625011425292) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980353213) (lf 8117504231320823922724) (lf 16980353213) (lf 16980353213))) (node (node (lf 12819095695) (lf 86867861733406) (lf 12819095695) (lf 12819095695)) (node (lf 14161633475) (lf 9298185951520720978006) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7010501416418004992014) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 855787289602146364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3506545) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 1026919677798547508) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1022407286104293408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 8117459186528457113620) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 13825064965) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 14362001492) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1022438074443595838) (lf 14430134467) (lf 14430134467)) (node (lf 7852564565) (lf 7010555469509138186272) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 136348368306272) (lf 10805780629) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 112157703012428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555817037) (lf 792710506539778060) (lf 53332555817037) (lf 53332555817037)) (node (lf 3162371) (lf 8117423167627042734118) (lf 3162371) (lf 3162371))) (node (node (lf 10805772432) (lf 95669054717996) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 1144040757645934694) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 7674692289463813898254) (lf 1859747) (lf 1859747)) (node (lf 3178821) (lf 8117540274411494113342) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 98967723868206) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 1022399588314824718) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563297027211302) (lf 675621314274443284) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 13825065014) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232238784583) (lf 1022435873675477028) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 8560009908611962896406) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 15436128358) (lf 14161207443) (lf 14161207443)) (node (lf 1482931) (lf 14630649946) (lf 1482931) (lf 1482931)) (node (lf 48934106488855) (lf 127558583386206) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 855771896439357472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6241624097) (lf 1026907583170396190) (lf 6241624097) (lf 6241624097)) (node (lf 1548349) (lf 981902372551442516) (lf 1548349) (lf 1548349)) (node (lf 14832845004) (lf 7305577264003856629774) (lf 14832845004) (lf 14832845004)) (node (lf 3162391) (lf 891809489551409200) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 7600977388355065577518) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638077641) (lf 1022405086275698708) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 8117315071340380995604) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 1035914784774340638) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 1035945568885194806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 1022424879364341808) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040714415) (lf 7674692293861860409366) (lf 16040714415) (lf 16040714415))) (node (node (lf 47832447049751) (lf 963883579015348302) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 136354877866086) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 7674512144379207122956) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 8560280130087163756576) (lf 1040507) (lf 1040507))) (node (node (lf 52228882882575) (lf 918821191845249054) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 1117018059967332436) (lf 17114325167) (lf 17114325167)) (node (lf 52232909938719) (lf 8559964868217642598414) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211559) (lf 8117423177522647384120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 12080283700) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1022407285433204758) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 7010609506107596963860) (lf 811083) (lf 811083))) (node (node (lf 7600842271574514024582) (lf 1026919677798285319) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524477583) (lf 138552156323916) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858316945) (lf 124806918553656) (lf 114912858316945) (lf 114912858316945)) (node (lf 1859795) (lf 6936714450018637217824) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 117656670568534) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 1035940071327039564) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354006106264) (lf 8117288045344570212364) (lf 136354006106264) (lf 136354006106264)) (node (lf 14093884496544902529086) (lf 7231916401692590342182) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214846481) (lf 963857188119035934) (lf 2214846481) (lf 2214846481)) (node (lf 55531042086981) (lf 9372062999808240975958) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555800609) (lf 747675609777618958) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 8117459208518689669180) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 11745468587) (lf 9150548929844295155764) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 1022420480244023328) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 936830092662407188) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 15435874388) (lf 1450033) (lf 1450033)) (node (lf 981902380672499858) (lf 1022438074846249028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 792721501656055840) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 8043744299713359953998) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725718605909) (lf 7674692288364302270476) (lf 68725718605909) (lf 68725718605909)) (node (lf 3383707) (lf 6936804530807277813808) (lf 3383707) (lf 3383707))) (node (node (lf 11476967587) (lf 113261241024556) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 1022398488668962828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 7674701296663068655630) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342661) (lf 936857580453101638) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 112161863598126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 1022413881966198798) (lf 7047028805) (lf 7047028805)) (node (lf 1071984270166999238) (lf 6936696429023057936404) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3020038157) (lf 3473791) (lf 3020038157) (lf 3020038157)) (node (lf 103915460059301) (lf 786486) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 1022418281623388198) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 7674593214670058078230) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704425491) (lf 917511) (lf 5704425491) (lf 5704425491)) (node (lf 1466515) (lf 15301640288) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151126) (lf 7674485122781442850828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 7674737335355692335136) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6241624077) (lf 10603888670) (lf 6241624077) (lf 6241624077)) (node (lf 8389107757) (lf 117655261069396) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034775) (lf 5903633721598635327502) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 8560226095687728234544) (lf 3293463) (lf 3293463)))) (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 927837187193028654) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 828743701940862996) (lf 5302231115) (lf 5302231115)) (node (lf 1117020816129425608) (lf 6936768486617095995412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81604190059559036492267526) (lf 1144001175697211422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 139646433230902) (lf 1433647) (lf 1433647)) (node (lf 1071970524325265550) (lf 1022435874480783408) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 7674701301061115166742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279848181766) (lf 117656804573268) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025317) (lf 16912449648) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 5903633720499123699724) (lf 66526963769429) (lf 66526963769429)) (node (lf 14020088513050675347516) (lf 6936768495413189017636) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805829783) (lf 8043708244528061857822) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 981902372954128470) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 6936696425724523053070) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375405) (lf 8117504242315940200504) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335889) (lf 3359083) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 125356405981236) (lf 12416524455) (lf 12416524455)) (node (lf 51132727140421) (lf 1022420479572934678) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 8560136008302017871892) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 113258757996598) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904807) (lf 119860592590926) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912791199888) (lf 1022425979681292348) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007157) (lf 6789149504627947126816) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1144031962157006934) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 8412679180088710447180) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844770185290) (lf 7674584201973245181964) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 17114718399) (lf 7674674288259443916838) (lf 17114718399) (lf 17114718399))) (node (node (lf 6509830169) (lf 981871587702292510) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 9372063002007264231514) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944728738600517664) (lf 7674638246268285353998) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 8560226102284798001212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 11745452195) (lf 1035926877187604532) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 1022431475360464928) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 990873288190951444) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 14362386518) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 17046683732) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076821) (lf 1022435875957178438) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443547829) (lf 7969822190140798730272) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698143891) (lf 1135033558995271782) (lf 14698143891) (lf 14698143891)) (node (lf 136351858458776) (lf 963883577471844430) (lf 136351858458776) (lf 136351858458776)) (node (lf 8389369947) (lf 8117423153333391573004) (lf 8389369947) (lf 8389369947)) (node (lf 3260681) (lf 7305757426680649449520) (lf 3260681) (lf 3260681))) (node (node (lf 8338730055520019054755) (lf 11543511084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 1022408384273760268) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 891790797853736974) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260743) (lf 972891875030270032) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 119858445107246) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 1022425976594284558) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7969714097152671875092) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743115) (lf 10603446277) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511117) (lf 16643981366) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 1022425978204897318) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 7674638250666331865110) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 16644104312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 16912449632) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 7969930276531855818784) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1302559) (lf 125354929586206) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 1117012562409111636) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001999) (lf 6936651389728249266190) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490079) (lf 8560280138883256778800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 95665028595758) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 1022424877485293588) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129196200) (lf 8117360107336654782484) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 96217938927759) (lf 94565516541959) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 13690896460) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 1022420481854636088) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 891795195900248086) (lf 958547) (lf 958547))) (node (node (lf 711652314142883974) (lf 9060614228) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 139654889193596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297449857048) (lf 8117243009348296425484) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980549853) (lf 8560118002699601379364) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014166282391) (lf 927828392173748254) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 1144031961552781398) (lf 13624713411) (lf 13624713411)) (node (lf 105784551419033653416149022) (lf 7969714093854136991758) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359023) (lf 990893079400251448) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014184452) (lf 3408241) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 138550545711156) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 1022435872735952918) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958091) (lf 7674728321559367811092) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 126452897726518) (lf 5435957261) (lf 5435957261)) (node (lf 131403384938639) (lf 13825343566) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 124807186989116) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 8117315077937450762272) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268893333) (lf 7516979205) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 981896876469731404) (lf 1515577) (lf 1515577)) (node (lf 14832853195) (lf 7010555458514021908492) (lf 14832853195) (lf 14832853195)) (node (lf 17047716088) (lf 7969840207837843128358) (lf 17047716088) (lf 17047716088))) (node (node (lf 88521290481808) (lf 86868935573534) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 126451354222688) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 7010591488410552565774) (lf 843875) (lf 843875)) (node (lf 3277113) (lf 8560280145480326545468) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 1400971) (lf 8486529193584326639668) (lf 1400971) (lf 1400971)) (node (lf 130306960629901) (lf 124805307940896) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 6789122477532624715798) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 126458199326806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762089264516544363790356) (lf 1022438075651555408) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147447) (lf 7674692299359418548256) (lf 8121147447) (lf 8121147447))) (node (node (lf 1794195) (lf 94568603549726) (lf 1794195) (lf 1794195)) (node (lf 12819341491) (lf 981897975981359182) (lf 12819341491) (lf 12819341491)) (node (lf 68725987057741) (lf 8117540246923703418892) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162383) (lf 846773493277622320) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 136350985551916) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022421578413490188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041039229092) (lf 972855591146553358) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 95119098552483) (lf 1026915280557473836) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1022438071088152588) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 7010438369321756573716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 9150620987438333214772) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854107422429315212) (lf 1022424878559035428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 7969714098252183502870) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 15301640197) (lf 14161191059) (lf 14161191059)) (node (lf 97318323159184) (lf 14630518874) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775721031) (lf 1044959922616074328) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7674701306558673305632) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241394709) (lf 810734797969588254) (lf 6241394709) (lf 6241394709)) (node (lf 1564843) (lf 1135020364117311566) (lf 1564843) (lf 1564843)) (node (lf 8389369941) (lf 6493920524759159963662) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 7674728336952530599984) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 136351119769646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 124804099981326) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 6936714443421567451156) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 86870478979102) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 125351037141046) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 124805710594086) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 7969822184643240591382) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 17046757502) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 138553766936676) (lf 103916265447603) (lf 103916265447603)) (node (lf 118761685827734) (lf 7010429357724455305228) (lf 118761685827734) (lf 118761685827734)) (node (lf 136904835801273) (lf 972865486751203360) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52229017165839) (lf 139648580960286) (lf 52229017165839) (lf 52229017165839)) (node (lf 69823216672799) (lf 138546787385428) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 7969669057857863204878) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260709) (lf 846777891324133432) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 1035926877187260468) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 124804502634516) (lf 14698537163) (lf 14698537163)) (node (lf 909411) (lf 7969822183543728963604) (lf 909411) (lf 909411))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155307) (lf 126457528238156) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901283135817486237712) (lf 972878681226281016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 990874387702579222) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 1026938371845161046) (lf 1253401) (lf 1253401)) (node (lf 34638441930803) (lf 981896874993287244) (lf 34638441930803) (lf 34638441930803)) (node (lf 136354006220952) (lf 7010483400919983849484) (lf 136354006220952) (lf 136354006220952)) (node (lf 1139544861982818492) (lf 990882084283973668) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014031999119) (lf 1116979577060229150) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 1035945569556414550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 7305658328797149446158) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 8560145037491505184828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187973) (lf 3359091) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 1116991671688134708) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1022408385615937568) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071986468854513834) (lf 891794096388620308) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 10805715087) (lf 13825515598) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 14630469716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1022425980218163268) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 7674638256163890004000) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 139647037456480) (lf 12416393365) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 1135019264605683788) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057755) (lf 7969822179145682452492) (lf 68725987057755) (lf 68725987057755)) (node (lf 3416479) (lf 855775194974240806) (lf 3416479) (lf 3416479))) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 124805308178464) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 7969840194643703595022) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 972881979425620030) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 11677384750) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 1022405085873045518) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 6051252713483388846100) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 688182) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535523106831) (lf 1022438072698765348) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 7010501420816051503126) (lf 7584211047) (lf 7584211047))) (node (node (lf 1466515) (lf 15436144742) (lf 1466515) (lf 1466515)) (node (lf 12148170915) (lf 136354072559706) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 5460875833932270125068) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 7305793446681575456800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4093812749) (lf 1035914782559354910) (lf 4093812749) (lf 4093812749)) (node (lf 4094074925) (lf 117654187327572) (lf 4094074925) (lf 4094074925)) (node (lf 16913244378) (lf 8117234003248553295886) (lf 16913244378) (lf 16913244378)) (node (lf 3211543) (lf 7969930285327948841008) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 918829987938271278) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 1022407285298987028) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 747678908312502292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 25840603766799) (lf 86868935032839) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 1117010363385823286) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1022425978875985968) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144045712428351662) (lf 7969840199041750106134) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84022336846697872777953286) (lf 113258758144078) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 8117234002149041668108) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 1044923081460269088) (lf 1007707) (lf 1007707))) (node (node (lf 52231030431767) (lf 9298077834343338311710) (lf 52231030431767) (lf 52231030431767)) (node (lf 17114325151) (lf 1135032458745249876) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451407) (lf 6125039686479826386958) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 8560145035292481929272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (node (lf 7046897705) (lf 117659824472116) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1022408384944848918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 614443) (lf 7674692292762348781588) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 1144013269854748677) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 139651667968076) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912791199944) (lf 1044959920468590648) (lf 114912791199944) (lf 114912791199944)) (node (lf 1859763) (lf 7010501426313609642016) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 117656804786262) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 1117004865827668044) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 720652912501719052) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902398014) (lf 8117360117232259432486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830175) (lf 9150548917749667250206) (lf 6509830175) (lf 6509830175)) (node (lf 97926090784102505085681668) (lf 119854284406874) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555735073) (lf 6936768483318561112078) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 7969930291925018607676) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 11611234467) (lf 981883681256456244) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1022421579755667488) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 8560226080294565445652) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456909) (lf 688135) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 917588) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076883) (lf 124807723860036) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114357) (lf 6936804522011184791584) (lf 16712114357) (lf 16712114357))) (node (node (lf 14564139161) (lf 126451354222597) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 963883576398102606) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241869909) (lf 8117414146134136815628) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 8560118009296671146032) (lf 3178761) (lf 3178761))) (node (node (lf 12013838499) (lf 11543412780) (lf 12013838499) (lf 12013838499)) (node (lf 118210990497987) (lf 1022399588180606988) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304280612) (lf 8117423154432903200782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162439) (lf 8560226107782356140102) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 113261375242286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 1022418280012775438) (lf 5973352521) (lf 5973352521)) (node (lf 1071984270166999206) (lf 7010483405318030360596) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5167521805) (lf 3506559) (lf 5167521805) (lf 5167521805)) (node (lf 95119232770189) (lf 15301640246) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364581849158054887438) (lf 1022420480646676518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 8117315072439892623382) (lf 8523735143) (lf 8523735143))) (node (node (lf 5704458261) (lf 1106032) (lf 5704458261) (lf 5704458261)) (node (lf 1482805) (lf 15435874400) (lf 1482805) (lf 1482805)) (node (lf 103367511405016791359471638) (lf 7969633027961332547596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712114409) (lf 8117459193125526880288) (lf 16712114409) (lf 16712114409))) (node (node (lf 1279072875734892564) (lf 117658348077086) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 12685058221) (lf 1117010363385823316) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034767) (lf 6124994650483552600078) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326231) (lf 8117540266714912718896) (lf 3326231) (lf 3326231)))) (node (node (node (lf 565253) (lf 3473761) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 8486430111093989425198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 1022418280415428628) (lf 6107537483) (lf 6107537483)) (node (lf 1117020816129425576) (lf 7010555462912068419604) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370651179753903570950) (lf 1144001175831429150) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189349415) (lf 1035953265466703926) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1022438073504071728) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 8117423158830949711894) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118207768879251) (lf 8926265428) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025301) (lf 17046683760) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 6936651388628737638412) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675216444) (lf 7231916400593078714404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10805829775) (lf 927828391100006430) (lf 10805829775) (lf 10805829775)) (node (lf 5033730115) (lf 9150566962934502342742) (lf 5033730115) (lf 5033730115)) (node (lf 52232641437727) (lf 7010483402019495477262) (lf 52232641437727) (lf 52232641437727)) (node (lf 3440941) (lf 936849883871707192) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3457387) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 126455917625396) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 1022424877619511318) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 8117423157731438084116) (lf 1941707) (lf 1941707))) (node (node (lf 5435957263) (lf 8926167094) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 13825212494) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912791167120) (lf 1022431477239513148) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389599349) (lf 7010510433512864399392) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825475609) (lf 125351037239303) (lf 3825475609) (lf 3825475609)) (node (lf 65425170161703) (lf 8486466156383682871372) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696388745191374922) (lf 7969741114352389636108) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17114710206) (lf 8117396146029278461990) (lf 17114710206) (lf 17114710206))) (node (node (lf 6509830161) (lf 9150566932148176764958) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 9372081016405773746266) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600452128) (lf 7969786151448175050766) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 8117540273311982485564) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 1433771) (lf 98963563479092) (lf 1433771) (lf 1433771)) (node (lf 130306155323533) (lf 1022435873407041568) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 8560280123490093989908) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 14362001415) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 119861129461846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 1022438074980466758) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 8117396142730743578656) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 138547391594608) (lf 1302667) (lf 1302667)) (node (lf 1116994424494424216) (lf 9298122896727891165262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555767885) (lf 855760901323079692) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293449) (lf 7674692308155511570480) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1022413881831981068) (lf 118211393151171) (lf 118211393151171)) (node (lf 134705812644005) (lf 8117504219226196017166) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293511) (lf 990906273539784784) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 11677728814) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 936826794463068174) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 8117288049742616723476) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835723) (lf 10604290078) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812916909) (lf 16912449590) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 936839988602601510) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 8117360108436166410262) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 16912449541) (lf 83572884127876) (lf 83572884127876)) (node (lf 33538661720085) (lf 17046683744) (lf 33538661720085) (lf 33538661720085)) (node (lf 118211661586583) (lf 6051198665889813790732) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 8117504229121800667168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022421519) (lf 126454441230366) (lf 18144022421519) (lf 18144022421519)) (node (lf 138551150149804) (lf 1135026961187029076) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701911) (lf 7010438366023221690382) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 1044931877553291312) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 1135002771931267118) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 1022425976996937748) (lf 13758980291) (lf 13758980291)) (node (lf 1117020815994978472) (lf 792714904586289172) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113810124972175) (lf 11678031918) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637904994319) (lf 117661435084876) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 855785090914435128) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 8117504223624242528278) (lf 974931) (lf 974931))) (node (node (lf 7895918115861830975622) (lf 136348368306260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 7896134317226884448332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043081) (lf 675616916227932172) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549821) (lf 7674692301558441803812) (lf 16980549821) (lf 16980549821))) (node (node (lf 105014166282383) (lf 9298086841542593069086) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 8117288046444081840142) (lf 53332690051161) (lf 53332690051161)) (node (lf 3408175) (lf 8560280143281303289912) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3441009) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 139650057355316) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 1022438071759241238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958059) (lf 7969876226739257507860) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 136348368306230) (lf 3288604689) (lf 3288604689)) (node (lf 131404458745999) (lf 136353267253326) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 1044959920737026108) (lf 6107603027) (lf 6107603027)) (node (lf 8389566565) (lf 747685505382268960) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 8926396512) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 9298140910026889052236) (lf 31339772813353) (lf 31339772813353)) (node (lf 120960977617098) (lf 7674638245168773726220) (lf 120960977617098) (lf 120960977617098)) (node (lf 2081020) (lf 8117414160427787976742) (lf 2081020) (lf 2081020))) (node (node (lf 10805821592) (lf 1134993975838244894) (lf 10805821592) (lf 10805821592)) (node (lf 1026932878448541828) (lf 138546787516512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876195) (lf 8117396132835138928654) (lf 1876195) (lf 1876195)) (node (lf 3309881) (lf 7969930293024530235454) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 1026919678603984948) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 1044959918857977888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 6936696430122569564182) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 786437) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409704) (lf 14362214486) (lf 97318457409704) (lf 97318457409704)) (node (lf 102762974726248130400632852) (lf 124808529166416) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523800679) (lf 7969840204539308245024) (lf 8523800679) (lf 8523800679))) (node (node (lf 1794187) (lf 6641611579735509680158) (lf 1794187) (lf 1794187)) (node (lf 1564861) (lf 9371927887421373104206) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 990868890144440332) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 8560136023695180660784) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 138550008840236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1022424876948422668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 990869989656068110) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p29921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c30551398dbe19cc39ac72b0e6944de13882ac8f73218c3dc51358b0623b2899c439200544c61f28cf8a25f00ec01e86ef20311cde395873685230a44333512d89c216ac2a9480590c62012895c5ab0e95210e24388e28f9b146436943218642210c43187cca25308f465450758aee405a410c821111e20c42e9484ba0ea116a401c84b10ea200a893c86310851dce436877300b913262649105a20a0172884c05d221207fa892c84110ea221240dc1d9103614ea891c8190f1b21ec3c64869910621a436251218a1a24b288fc05d0ee621b43e282f4a23b0d5415d8a0e8f0f21f43c3511b8ace15c42b68b48a23303f40984b79a23216542cb859916f1446688c8b890b522ef288cc5ab0b5e2dba88bcb7b0b6a2ed25cfcbb90b3a2dfa5b6c59f0b462db25afcb1f160e16ac57c4b5196be2d445b3856b174d2d462b1856516a12d7e5e88b5f0aee2e7a88ac1630279444e20084b48fab21d43ea51118dce21ae43a886b0d891df643d877c9037206c43687a0a21f03d403d510d901613fa885c05d040244263d287708eeb01743ba881ca20b44143b95107903644164368806a207115c562510180960baa87fc0eb00f543f60b7807aa1f7400c37086430e6543e627183c307f943de3548756a1eb03d40f1807709ad425e2eb9021a042208242ac0f303c5205e43a88168ca31944359909710a943ce07b807a909b218c42650f189c216542a850ef80f20c1a876d0a30ccd43ae4418832a1d31bfc34b874aa1cf03a406350e58eea01723edc86d0fb51f7e41787de8a2b138428a50e38c2218ea3b6c76d0e9541ee348874a90af215c328488d89d200b23b3c7671101208e25d86b68edb15d4397888d11221db43b3887f104641ec3218738a1c309dc33350df818612c286ec3ad21b71aac3ab50d9911e20823a8c72d0ea1435e039807703b9435641985d6a1a71a743a848398e061d3a3b5c76b1071419e02e906706d543460848144a19f1a44381874a8a8f14b428a45438a8601dc2a34303875e1d5a17fc30300e20bfa3a6c69f0e5a1c0c1d2874ca19b1124222802ca1931cb439990712191432e1fd861b096a12ac16d80eb0189432639686ff0d2e1d32863c2610c7518362ee860ca18b178435283fb0c35430e21e9094a183095c12885fca17f17842f28232a17b1db442a8650a177177c36590052066095c2fe48298ed620a285cc5af0e5a42dc399887f0eda20844469014a16f16bc21c869d0e5a1ae435e874b09aa154285ac883104542ce048817d089600b2858c443087e00b2857c74b09ab135441150ad80520602855c6d3215302441e281110059429e1cd8687055542961658304a107420c44950a38bc6179401650a18e0216d43a5509f910e1ffe43187fea13b19c425d84350132118284dc6b521332204441885c8f7b19c484086b50f7a425e447885aa12b1a248295091886e1cb4848509389be15ac2a8509191221d9c411888d0eda21fc2b887330d7a1542847c691211b1cb43a6508b8bbe1bc433f85fc83e707cc11c5089818609dc1d582e6a10f177c3419052a0e341c4446508587363c6a841c8751095420613382ef058541fe0778304a0df1d4c83782c2a0fb1944413886310ad41ee39785750aa21af439b50798c8a193c35b82b909311d2e396874aa0ef154423090759042223c3fd5073904241c6447887e8f83218c3e0506f8f82218c44a506d84621a9c11a506b809e08c43539032a0d30da402e90678fba1dd642c8774a0cb0eec1ff4345807a09440f5821886770cec3658344a0c703cc0f240a380720a740514105820e04143695061861a0e2a82fc03b0dde049282ec6d10a413ca682e8f2908323c7282ec41b082e3c8a827c6110846413a309c5e10c26199a82dc6f5067d41660f58216a0af0cfc19d86ef0dea097431d4f1b84a609441554f1398e6102c63a4f0f9e1e3c6c2048f129e1f103c20a8f0ea0ab09341248ee105363b2a829c2710ccd4146352843d0ccd029e01c82a708ee029a827c04f209d047608181670239413e11a802b08014136028842300f5412e1bb862f0431412614e8306a08f17843695045866a0dcc3768218a0870a8c81b504186f20dc43778342a07f40dc0528689055540f607681daa0771c8c1bc80770c7940e621687230c7940de01c80a28f4b21f43d2502d809e40b2819c251206540d60b581e2a067013c0f58234a06303bc0788ee6a05f0b2c815502d846a006403d502b809e094c11b4007801a001c000805d07ce1dbc3f7c87b0fdd1da60fe838f0ed140a63968703074e1d4a813c42d00f51ede08081228ed316141e686e50132176c2f988410ed21edc3fe90070c9e118a812c06f0a89408e35684b4a027404c2e95021911e20c226ac7671121133e267807309a9407e25c901d886a118280dc3f70059401e33e90068c83176c37386770c8140661868342a02f14b42e945fb8bbe17ea80ac72d0d3a10e43a586bf0aa1404e0f08830a02304b40d9500f87aa00b2806c4e32017111c2af50098dc619ec1c88734a00f0264146464183fa17ca1bac72d1042208c3b6876710fe224439986410e950dce1ba807506e540161898234a0071cbc26f856d0aa140061dd841d0dda0f720f0c88f1119077e0ef806f03c13ffe1e084049ffb167421a83e5092918de0378075060d18d631a80790c6d) (ReplayFast.packedGroup 6 0x41828e7c085206d473610582aaa3970fec25551c9877e0f621bac3750aa2190c325873320e21d2a8e3c6e910d5470e370856d202a0dd42a8889123851f8e3f18806a38b07842a891c38c961d2a8e0c61d07c618528dfc62f235146f64148552a37704640cb51a98c2a186432986a7218246a411851b9a0e21cd28dbc6a70c2946d60f782148e7704641c985010e7620464088888a35307ac2fe519987760ff2801c6d70df64664297900307c620948d48614a367095c11851b182ce0dc28d7d0b50aa146b61c9873aa3570f3c3f0805c9027204c43751a9905e187438848158ece20521ebc68107ae17ea8d3c8691121469613b82eaa30b19fc8c2512d879a44b28d1c08901894686084919f82c204f28cec25f06e1466e17382e904ea08d28ccc4e10a5e400c8cbc513232b205c41251938f8e1dda8c8c2770715033604480cca31f041409050938cea424a896c56b225a211a8c6c2130679462e839873aa31319ec39d5181839e460280ad0b50ece40528c3c1330f1a1dba8c2c6f10bf5460e04480c690c7159421b8862a2cf15948b351818aa645fe81085d4a2fb17b48bdc4fb102221128bcc57d22ef19e43994873897221ca8bac6790ae245a48b9d0730e6545c607580caa2df2014413516d8a6a158c2e9516ba16a154a80bc579202d45a6270857122cf10dc2a8516584c218e28b1c4df22c310e42a8512d89f644664078824a227042409e50fb8db614d438850f18eee1f1c17b50cb8a4e1484273813ca177138c2af5093879a17b2848c5310e21421607480ca895b197425650818776100283cc15720d1004e009876ea0ef14bc3884847886e211a837c6a5219541563509078a0971cb483750498e5e41da822c25b209540fe0259160a077177c8894f0b80363c2a80ac72b21f51ef617787bc9ffb00e481f488f8cda4242441c24f20a921f612d904490f7097c81d48758b5e4052439c6991ff921b6022911890cf1cb489648638e5e43c2430c04f2175216634a908090af1a1c84248398e5a20e2423c72f212520fe07790488bdb176c2f646098bba1822100c0350401080e01a820283ff00d40ff43d1806e0f421e7c037079d0f4e01b83d2813700c404d4133808a04ca098c045026104d60228134825f0114097411b8066046a05ac043016902e602180b8816f010c05b40bb808602ea113c047044d08a60238228844b011c1124205806a0812115c04704550fa602483e887d701241f543e780920f9a1f6c04907d91d3e396874e8c171774305480d9106203241dc883107d1b1644786c49027223c42347f5911e204a3e9c88f0fa51fa642c87e88f6321643d847a790b21e9a3c1c8590f051fce42c87f48f5f21b43d7479190da1e423f1c86d0fe51f5e3f187d68fa31f8c3e847bb8fc61eea3cdc7e30f35204641d8810900320ec400479d90761e723ccc83b0f31214e43188569083218c430482f90ea21ca3e5c8750f95203e43a880e8fdb21d442047e18fc21fb240fc7e1103d20263f088088ff31f843fc47e7905e214a3e3c82f0f8d1ece41787b28f5320bc3d447ab90fa1f9a009c87b00251de643d87aa8d8b219c362405d8ef201723bbc77700b91dc63b8805c8edf1dbc02e50d38e5a434a399c72b0e651cee395873a8e731cac39c47538e5a1d4a2aac72f0aa9156639785588aa31cbc2a845538e5e154a2abc72f0aad17be2ed85ee8be3176c2f845f38bb617ca3b4c67d0ed145460289150a22b013488a50e78096439a87cc05121f107ce02781f2a0d70944835506d809e41b2051c0ef014543062ef90c0a0cb014483250a784e2429a844c6ad2111434602690d0a1431a74850505984a2416208ec03b0239413e12b904e814f03c4053503181da40c281cc2632071453e04190428463013c1184233809e08ca11ac04f046908e6027823888030144200440580a210121ffc05107fd0ff602883fc880701442014fff80a23ffa11bc04f046d085e01e8216a00b013c80240a9807202a2052c039014907d62f281f4878f178c1e341238076048a08fc03b023d032602580c8819b012c066461b8bc2186a3dbc03b0f6d04fe026813e828301340a04145809a05120a1c04d0285032e02580ca818b012c06240c78096031a055c0390155048601d8120827b013409e4125807604922fec5df0bf918062ef86008c33178430c46178bc2185a30ac5e10c29085601e8214843b00f410e4219807a086210dc03d04350f6e01f83da87b300fc1ec43df807e0f7a1eec03f07b90f8601f83e0a0131cac80445ff8bbe17fa301c5df0c0544fe025914ea17f00f489f5001809e42fa3b2c03f2001004e3b28012a2c30314045915f811a199a8aecb3514520bbc4ff515b8802178c1e186d2a2b3198c13e827b22af1b4c8aac4e509ce00b28a9cf4b1eda0d3c74d4fcd9f9a181c7af514f81d6127c8a7515187820ffa8a7c08d018d453622083870ccd452e33b81fd0515395e72b914980a2149a889c5e50cc608641564f0b804a11248894e578a4e148c1e183fe9aeb35d472b81831e15451e0b681e4a28b10f425851438a82149a597cb2f07ca2c0a8a0d141030e062c69851419cea060c6bf513f80c6007c10c513d9a8e385c0c88f0a9ccf39b46c8848f1ccd44ee00d801d030143ae4d281cf163940b681682e28d37177434d8707227522068758880a277)) (q (ReplayFast.packedGroup 6 0x4df66358c65063a30b29bdccf91a0a14346305379a0764b629bbcd0b030e062c6248c0b26eb040c9b9c08321454dc62ef85e126df01dc03a8638a07701c407980ed20754db603881e4a26316d4898536b81ee135a9b4c6f10e8d423634886f72119438e21190e28eeb1dd429b47e3882e171424683e70fc613129b3c40d076a13dc1f585390fe620729b2c34526ae4d8e34185faa563058c958536182c614742108548a1c7095c871535f87760f729aec44709614d6e28f86d284ab095411a5359820205740a0535783d608529aac0ef206d4d4e189827b071546ce30d91b30c294d46301825d0bf54d3e0bd813c945b130425f8a2ca69b1a041ea8602a6971a2415853098db24c229a4c0ef01ee120a9a3c71b0da547ee07a91faa68b370474581ab1e194d0e07391a2a68303cc8a3533f825a3b1a975c16b25d5470e26f85af2385483e381908ca2d345a42b8920e86eb159c1ba533d8e6641cc8b0533b8d520c0a8b6c82122c14086810916ca6730fec92093270a52186c88a8257004e08c299bd31f0d654cd60968e8aa66712dc2555331910e2104359532f8a4601bc09e532d8d520e143ab532b89c61482994c20b26194c9e1fd8520a2571c0489553258d060aba991c62b0e2141462f09050a64307848745307a60e1c4298fc82f10bd21164008844a63b097410e531b86161b1298cc62f0e514c5e1f290a10b6a22544028494a62b159c8b0882911121ce2989c1f70c054c46348866f09821aca987c61d05da1ad2808c3a720214c0e9818894a61b0c3480c833d02ce047a985c83b10b94c2631585eca60f20ec438530585660abc105827300594c0e42086b4909f15e437087328faf1a6c111884f0fae0d6a38ec71d0da504de0138021026e49d2980c31d03fd4bfe0a092fd821a042c36952fb8102039481b80a5253a031497cc43d0d5a4b4297bd2f10edd122627b80fd023512062448657090111f623e846d0ccd4bd63d487eaa5e70b7496842278c0e089a978c78d0ef204bc112819d056a0312977c03101ba1dba976c42d09b14bae391837a83f707ec1e952e98ff21e5a973c4f7076a0f3a259c113063a13dc1a08a64895b12b425952e58092011475e47c78d461d5a179c7770f8e0bca971c0f709b14b8623a84d8a5bf03c426b52dd88ee1362927c075249d4b6e097800f04494b660b581e4a5af097c18251458d524512967c16d259e4b5603981e4a5a7194c32e8484a5a31a2491952cf82da152a966c78d10d94b2e03c807109ad4b2630f83d0a58f042488a52c581e60c14961c07503c94b060769146a52719b494942c5881e1dca135c0f709ae09a603c83048027106435882c3058a09a413580d700254afe32b866505554af634386f30e8d11de23384770ccd4aee0aa80fd0a1a04ca95cc10f0da54ade0f7821886730974013810506724ad62fb8218a567094411852b18a3a0502957c5050a894ab6081811ea5571c9c1bb52a98bf20f72416c78310594a9e04180a4a54b023c0c052a38d06199c14b85fca54301bc26b529f80fe02e294ec08101ca031a94dc085253303c40525297a2aa49d4290813b20354a5612c8218a527426c399529184b6085a947c4170ba20384264528d89c6148a7e7cfd91f9e172477f528b8d8a21ba944c0d501a63b9a943c0e101ae36c2942c791025d4a0e0379036a503105c680527f82ce0d0a93eccf51946181c683527b8f521dda93ccc5b0a1233fa93bc07700f20de293ad1550a451cee371873aa4e701dc1bc5081883a4202938c82f112549be0f481fea4db0a6c10b526b863e0614632526998920c7c64852678e7a1bc41ee847ea0e31c0c8385265959212e456e526382d2049291ec4dd24794986296811924bf137427f525d81da02aa92dc6a50ccd49660418180a4af0464191525586164822929c4b916b146261ca86e12311494629685d4a49f01bc18243c3878613b2231c43708c5493608c8500a48f4394923524b8d3e28f2924c11109da00940c05247903a14e28acd159071549161cc8a58a4871c0c54d504b8d3e412a920c6a507f6185291fc1fd0dce17ba41cc3a7107148f6185886aa4770ea434f8750a4731b8439b523784da0aba91ac6f50da548ce1368666a463137c2a9522f84260d0a916c30d22b24182915c259060948a62f383d0a44f0e0436952258f8a1f6c1b5518d8dea4632838c73320e21d3a911c2b108f6180a910c80d1121487e0e78ef8a43b10f48e5c6a52395486e37a85faa4331bb48df52178c9a154290ac0810059484e33d873294831a7c52051ad8dc646b2908c69d2051483e33c918aa41b057409e520ba1061a6a904c5dd0e0e21aa903c61d0c2d48161c986e30e6d480e362887ea40301e4384c0750a99151e096870909ba151a8ffc665055d47f621c80b30d4212628fdc0ed090547e612a8236a3ef01c403a81dca1db05fc0be838721d942ae3aa90ab20a547d60b6854d00e6078a8f9c1cf1e4d47c60b58378a3df01bc26c51ed861a0cfa762cec5033e37f2152c2a50ccd46ee1c991baa3d7084c8f4c6830c05479e037854ca3cb1a041ee51798dc245e48398846a3c7190c39951e187321d1a8efc6ad0ccd477626e84faa3b709c41c55105861a1b4a263c419049e441426351d99052225c3a751d78dee1b5c1ba51d591221d9c39951d38ce61b7c39951d184e2) (ReplayFast.packedGroup 6 0x13dc0af93c717592a2e2ef85e10e1e4f3a543ca8b150d501e2ef8c37199e13dc9c58a64a78f1c3c9e385351952318c1a78a44a79b4f3461d8319185d4f3618d831d190949ce6368c6b0d9e177c3638c65067a0c649e64acb86f61a1c363839b0e8e198c1579273281231c46358c770bbe178431a8c7f280e1c3c23a93d115960f34592540982ca03b40f254078bc2177c31a8c6b18ee31a463f8c750d621c3c599539d80ea084409252738d0e198c1cd82ab06f61b1c36785df0bca0cfc10c807100ea07946358c6d185a4e7418d8a4c99bb335c2e88cd886f70dec66ac5e10bbe098c939863a96d3061466b8cd319b2335466e84f716d1501623a80a4a4ff0dcc93f8378a80709241218c80a4f749ec1025401806e00d46435109883210546744a7983d2442253ac5df0bc229e4539862114e94f6e0b392ac86f71a1c1cd866312ae0dea5e3c0d901c2300a4b7c18f1859255e0b581e501e603b4157437b8d0e1b1c1cd87470cc6255c4b782ab0562097c1bd816706f12f0623d83de86f71b3c2ef85e30d8e0d0c9ed837b02de05845cb847b07b52e5e36685250bbe50045cb8c3f189230ac61e8c43185e14342f58bc71786189c5e04b978d9a14940c28cdf19aa31546698cd90a1a13dc5c8cb91172d500636686c70a4a1b3c1a18c6d185a31cc6328c4b273a31dc286831f14c125be4ab86870d8e0e6c3a3865b0cc24e04199896f27fa11d407884cf014a020425a53ff806600dc61e496fa7020ccc1cd896f05364ff69fb90f0a7f70b3c18253f7a7da2fec0c18c3aa7db06149f650f198da30b45eec18f17e125be9c0833304b6255c1cd85e10bca09fc11a85e112ba31fc63a8c7318ce31a430386b11655257665d85e127ca4fc4023895d187e3124619860708161ac44b78bdd03aa4eda4aec04701c200cc0a8895d0832061465586b121e1006e00d805f01492e2e32d866109562e2c6234b938d9a148432d8661095630b463a8c7318ee4e745b48c7c92af1a1c363839b0e8e198c5c9895727ee0aac9fcc33327014fde343839b0d8e1d1c5c9895702ce4fd612f8378a71317ac58a4b9380a2198c2f085e3083e100497082b1055e00f412d80f727122e4c03d53f1992e061461853ef810203224abc5e10bc6255c93b83fe92af1a1c1cd86630bc217944ab93e39e3608d24abc48b07364f8c9f88956a7db06245f6495792ae4fbc9f293ed27e7257462453ed84be1b3c2ef85e50d8e4fcc61d818927da2fb29f9c41901c200cc0a88183030a2fec64b80ef04864a9c3b98451100e13129f8d3ef27ca1724623818519b94fbe12f86cf0bbe17943638c6d185a063c5f893eda4da0d0c1b953e38d0e0e6c33182af0556096c9f153eba7ce4f942e8818519b13ca679493e50832105c6834cbba7d632ec11f8ca8a7d709341218c9292bb061466f4957808e255c65442f781c2310c6248c3305ee05644ab86b10f8a25743b942f781c2312461986b105ed4f9666b818518814f8e01c80510cb6198425880e50102428c9f1927327c94fa66828c7718fa171463a4d059a0a33ec2e38cfe9a0b17442e48d04a7cf310c2e88c40a7cb01442f085e3080204dc03d53e382de10842a653e18f2604c25c5c5e1189231046198c310d6230fc246860717154f7e61f850d18554f76038806f06f54f6e03b807906f54f6667e8bc98d6232da5e3c5df0bc22efc5e4862b178d2da6246850716d14f5e0af93d5837a076a81dc06720752d3e0b28124969b187c5994b4b969e2d343108b4a8fc7141c3f153d38206048a596c61f16594f462ef85e115e22bac3108aeca79f2a1c5408a8b8c3e2a2a9e6c5eb15014f2e5268a55079a2922981c66b26054f262058770a78f1c2c2ef85e10bca4e4c81d81e500ee01d40b282190c764e5452953c58bbe17845ec53c3884a4e629c0c5df0bca4e025ecd3c317b218ac5ee53c38c42189c5ed53c18bd631c29dfc6cd0a514ef60a58130a7771fa43c953b98092011462c53b781be43c29dac57b276715a457353b1804204829d7c70b275b177c2f08634972705849d54b918bbe17845c9862117214eae3668522813b00e436693ab0a52013409d807b013a428a9d5c65b0cc217842f1805107fe01ec9d4c0bf09614e9e0e789a0a74b17842f2823497674e8c63c8bb318ed4e8e9d185d10b9e340a9d1ccfd0b9a33ea9d0c5df0bca097410c539fa23213fa8bec675079a45f2464c505119200cc0e781d713121ddc872813b0fbe1e4c1b5886d18a54e7663884f718ed4e6e2ca84e10aa54e662ef85e307b94e5e237842507b54dd61a78c4a9767172c63a4bb180764dd25d6c5e10bbe18d45d98bad14ce2ec430f93959922312418e8ccea727019c03481e4a72331e468185c71a114de62ef85e100ca018c31c495992b24de29c7d38f180e060c622538f830e062c5f653798d8e40ec9bc81e5271b4dc4394538b990617ac6615379a076451a4b0c96118f2301c0c19263188925864b08bf1030e498c5f64961831606449318c2c92b34de40b5806703c9255e2ef85e112ae256430f8960a5c303c49705193a3260bc29c4c16f00f6097c9c3c25b05594e1607884d0a70716d44db417982f205d485151318b762dba4adc65b0cc21b342f0804d009601444ad8529096a2514898892ea703096c10c537f89ee298a5d1c1191745445e3a48b79222d))) (q (q (ReplayFast.packedGroup 6 0x4f346418cbd063e30da4acc0d31841255e20392e1119905c634386c7073601f433186cf02e225644ab8acb067d25663318a6512b11f8e158940b055d05c634386c70736198c3a385df0bc605c415887e3178231c23f1c17118ca0e6c34386c70cc6299403e82ab056203bc3f18c7f0d9e17ac4b78a8106860dbc9564a8198da2a0418f811d18592a062ef8a5492df31fc63285eb18da1b3c2ef86c718d60cf418c8a548fc7319401a8c6d0e161b3c2ef85e10d8e1c8c8b2872126e209848268c6b067a101c2168c7718e60c641238c7502b60124261c36b14b2294c3ee84c321c905c61cd807d0e16177c2f087e3053631a44b78c71006e05c463f8723274209746358317175618e4125836b080e108c21687dd18e631d402480e321c905c64b78c710fc60a6c634839b18da1a1c363807d0cc629943a385df0bca18745408c6b0e522c840b88219185a01e418d92e114b22d563588c7496431b3c3638be7067d2a0620a824d006e17849c0872516420c5c1998c77206630b427b8c67008e020c540811b0f12439406780e3014a11d463a496f8fc60a6c63485df0bc2178c1ee8429084a107463f8c7518e640cc3588c670c0e2caa3f1c39b18da1a1c33182af17e2502c3f1833312dd1f8e343866307360abc1768bf10d8e01f43ac86610d9a1b3c2ef85e1067e2f9c63b87290c3a45942118429085a31cc6388c7509060ed422b80dd0fc62e5c093850d0a4a2d5c5ad8b5516b21a3c98190e897cf05a49564bab8d9e1b1c590833f18d605345cbcbad18952c861998725185a055463b4a8b8c4e2eaa540c0fb01fa428c0268c4a94ff189c5904a7d88564b8a53ac841104d25762ef85e114fa2a043138a7e919b442467884111a01220ea01912919211c3618f926e86f74ffc66f8c851876334c64b8cd7280644240a885eb008e07a4070910a85ef05640a88c42840b039404080c482e3177c2f2903a80fb0e6c331868700fa05c41588259055d05c63438663073601f478d823b00ea01c403185e30bbe1b1c3a3888307ba4eb410281cb14ca178413f8083254e2ec4851845108ea4ffc084854d02e209649f293f11e524fac070804705ee05443b98807098a122c1ff895c82e31b342f085e3172e148c200407d8bc6177c363839b11060f749d6820503960dec36785e500fa01340288061255a0cfc2a68219172d01f62ef86870d8e0e6c1bd86630d9e17941db807d00de03bc466407d8d0e0e6c1bd83b70bc6177c363874711060f749d682050396198c532807b028e01f40418bb1214604240b885430a0a4a9c23a829b28021b3c363833d17621c2465e93cd0e191c269538475176206143848c4908323102386ccdf1876334c62a8cd7049e105453a804501c21dbc0e792cc80fb051c343839b06f6178c2ef86c711060f749d682050cc6299436785e10bca0ac410c8317067e040c0ae8169214601f40448a710e1a337c6698bfb19b2306462a841b049e00dc06c870f0086067c3b790e50efa1f7405a8367056a0d3c1198c968e1b06246058bff180a2fac20d824f0e1929c665e818917f1299601e80390561220e9d6820506f61a1c363839b0e8e0194036807300ee01e42038882919b0ac410c92ad067d220e1db827f1106337c65e824f02ae233414d8083254e2ec464290a308f611d49ff93cd0212334c66b8c550bd60384022927a919b4ab49fb4883876e061438492ad27d91c3601b870f0086034c83347098d9e177c363827f05364a9c5d8833d185e11ec23a93ff189230dc6208c3d048e0c642f5815701c2233493d43b78cc61b3c2ef85e50d8e0abc1558bb1280d08162ef85e121e21c24863837b0d0e1b1c1cd8a8b0e8e1c2433186cf21e24efc19f940b056203bc8a38c6b185a054c9be8c650bc6177c9618c7117ce15842f0827f18fe220c93993c7082a1c342f584510b16081453e8a6514e24bd42a1854d0f46045427883b70a0a058c3c68557189604cc41283492411502e2ef85e525291c262ef86870d8e0e6c54590f1277e1b3c1bd833f0cc61794155870904314efe0b4854ca1e3177c34386c707360dec33186cf0bca01cc03b8079277e43c415782ab014a08640109409823e0cfa878c07900ee01cc2ef85e525aa4f1c93692ad21e14f1e33192a705614efe545842b084210bc20380790bc6177c34386c707364b0c1bd86610d9e17942288483277e0cfc10c92d518e231cc9be8c65076a31fc97ac27f110617ac10292f507a14b5603b92d4a77f2a2c2a18421175a4efa961c42707b92a2e343839b0d8e1d1c1bd8a8b2586198c36785df0bca4f1c15893cf04b2501e19f8218a79f177c2f183dd00ee4ab29e3c39b0d0e1b1c3a38a8b273b177c2f18bc0a587198c2ef85e317820aba5d6c15d0202047a565d40902ca418c1574a8b86f61a1c1cd8acb175a31dc63886cf0bbe1794363803708262a2c18b833d067e084401e926d258603cc0b281e4a58717842ef86350bca31ac63f8bf102b6093c3878103023e01840ae90a3189602240228c0f01a243943ee8367069e08d46334a8b8bbe17945458bad18d631b418d8319185a319481dd39d04312eb632d92c503be1d841d8c3b10ead2a2e5458bad20764b0a5d6ca8b169e198c2ef85e504320ac407793a517592a2e2f085df0c6a31ac5458c7e975b17842ef8635280e2a2c63f8c4903ca) (ReplayFast.packedGroup 6 0x1fbc3f4881f0a6e14e438583ce8e3f1e7c01390448443060c6ad41fb8f3e08ec013802919561c7c0fd8f7f0492090c79a8f4b042a08649738235046241b434191bf04da0ddc157866700ee11ac1ec41fb8e3e1e7c7ba810b1d36016c11d8027005232ac9558f790a1a07ec2f3937f046a3d2c11e8f3519063dcc1da81051c6a13dc1e987e50fde1e341f5822125754dfe8df837283f7042c74d823b004e00a465582191e6a08f47a582350c0a041471a81fb26fd4aae0b792aa83f70ed402d850d07d61fc43c387ab03f51c7e3cf8027208a1c7c1b9504584763dfc1218f4b10fb08d483686148f3f08ec013879f208a3dfc1248f3510fa1bb4377821890fb08ec01390451efe090c7a5823104923cd443e9389042a0864973868304da107495e82af014245b29c4d0451efe092479a8cab0222446a822c87d0f3e1c2c0858e9b00b6016411d8017004e00a465584230e3e1c9c87181051ef23d2c71a823d1e6a320c7b984f72712411418b84890f16207c9f28538a713042c010801d002e009c0149275080121f63cf872310f9438e308823490fb1e7c1b7823b002e009c7bf824904863cd47a5887d042a0864973823504621a0c136938925791e7e11d90e3274238d48f8879f1dc54f960858e9b278f14247be53a1995604129c4c2af08d6184a3cfd3891ef2042c74d805900aa4f8c9d0879f0f1a4f1a9f1c5c71ef9438e8718372a78f042c74d80fb1efa142466e53b784623d2a9d0c1d9030649a46ad50e38d9232ac88d86f51e6a08f41248f4b21c63dfa9c4c23b02de0de21e7c05b04760ed41f383eb079e181425c863b085a3dda0fdc05b00b2122427b81faa6ff3dcc9bcc42907b94dce2118400a5cf08549b18218919311ec052410d82de1c9c2178548821708ec0868f6d02c2042c1b8410d849e3dfc11d802704823d2c11a86111eea00a41238f3519564bf44648c831ee60ed418b8605020238d402d805901f604347bc84f702361e143f783eb0a0e3df2086c2471e6a093c7bf8cab047609047a592fd11921bbc2fb842f0c7d042e0b0810d1efe0404085823b19564b9c8205273a4e6373a9abc0ed206d04360868cab0492093c79a911b1ed94c0e0638dcea5eb114422b80a51ab54b9e086802725fa446c95a52cd89ee0f647b952bd877610741ec52af884e15123efc40b07cd1e563ef8794a55306d40a1527b81a202da939c2db1ee149ae97e813ea4d332ac0ce819f25f6373a914c109028122de04080e5014922d645b88b500f546ae0418ffc858b0124162516d802e007403d505fa0be047a894c105023d446e19a83290da5442e205848d0989442603790f180e61532863c04502921dbc3c692af026542fe090905fa0be041281dc47b07b1409e02483b52355409631b826d249d3ca6131863a99bb068c9de4cd98d4a185a043c3310239021604280870ccd321624881a7016d320e21492a884a309449ab4c3b891e02da5fdc3b50c0e0fa25d5c1c523452e862398b68813701fc22b809a972f039481b4b8b807203b403d449f893e12943334b69885613623fac409076a0f9c1e787ab0fe1145e37d84dd0db61c5443787f50a2d2d5e1ce92bc96a30efc1ef4b2196a2161c88d8589168d12a625384a90ccd29ce16482d30ccd191620380730fca4b9c22880a4851f14340984289851219141474957884618448a848c98bee0d12424c7b3045120ee03990248fc7008c0624203847a07a410144c381ee409a257c42d09a618e4228922886f700dc20990e482e31bcc3788218813b0aac15880ef014901f603e809d0d0e1b1c1cd874702fa163203ec1710d0e1b1c1cd8747164201f423a93f680fb1a1c1cd86c70e8e01f40b8809d16421d641bd87230e4a130c9c0836f04b6007425781f70cc629943308483014201ec21883e327d6177c2f08ae9163e2c5458c8b170d221b94335861f0dfe1824384c5ef10762122261c663056211ec23a81cb0bbe130c5ab8bfb0e1249ac08c8c8519ba17ac5d047098bbe4f9c9c48c2e89871b1c36783430bbe130c62493e7185e30f42f58a7289870614384437b82120074385866314ca1b3c2ef85e10bca1b1c19f87e308f6028423a93ff11920aac4b793e306f61c849b8916504c2413417b84072772130c61d870999a6336466e937e8987061461b8c41185e091c261437b84fe1c241bd48c9a7fe1b3c363833f0e16177c2f2827f053608641a293a100f201d411d872912ae15145c5815116d223245294b8b989230dc6188c411866055c02386b1276d2da60c2811919be32ac66b86b115dd2c86081809c95032c5430f8b16813b1a1c363839b00fa1d1c590858b1502027408f9371172d0276343839b0d8e1d1c03e81711642162c04e84af88f64fda04eca810cc6299432d86610d9e177c3638bab055e11d404f90a303020194031804b009e01440309379217e12bc19f8b8b013a1c945b44bab95020a6c9fb4b5b9a0e171c6864a818cc6299432d82ab056203bc04f90a300c6013c540830507560602590c1710d0e0e6c03e86c717562c845cb8b5a9643198c5328b2105612fee6698c87063e30f25d5c66314ca1b3c363872326e2047c19f8b210fc52e5e091811f066605a43944b5b8cc6299459093f696b302248514b57a4d2337a590c01b26e51f8e33187e29597137c8b64a818096017c175830492df)) (q (ReplayFast.packedGroup 6 0x42e019805901f6431a003cf7d066a3dd40848e9b008a016c7bf810b1eee10640b682b31c6a00cc02c8cab0a22123400384271ee60ed41f387ef0ff21dbc977879701ae0dde6ad886d1b9e067497d4007891a14440228059003a005c5c5807b1ab6033c07392ef000e373c3be81ad18750cd60848e9b008a016c7bf810b1eee10640b682b300b2007400b8421171601ec6ad80cf01ce4bbc6e7877d00fe3df40d68491016d0ace71a8149020d042e215810a822f057c0b59152821b0c741b5409b99ba3df202dc09b1c6a32ac0868117021204440878e9b00b60acc7bc816d06690ace02d8029195613dc110cf7307ba17d43694117822e00cc02c80fb004200a46558ee30306061c6ad8f7b0212044408783391d36011402d926902363de438e903b1ee608847bb841121ca1e4c3cf93bc844303c423a929b1ff9046e27b92cd08f63dca086c09b1e6a38d4010810d02123a6c1108ee30306061c6ad8f7b0222043c1598f790672046c20b84131eee3dcc237929882370524022803300b203ec8728789103a046c18b831d1eda4f8c29e870b06e50ce606780e1254e11d47bb42b39dc605240198059004200a4655871d20763dcc1598f750672479c05243398812114423a902701c23dda159ccab0e3a052407d854d0f0a05bc3c78f6d0f0e0c7408d42219c6a04340848e9b01363cd46558111021e08848b682b31ef20cd638e854c856703d47bb80cf02920114019805901f6105c872878902360c5c18e92eb1ed9088671a809b021a042474d82211ab606447bd8149008a3cd4019805901f6009c037816d02d63de47b6831d02361e243d382b303fe49bc0088f4b066a438c7ba4335881a1522159c059012a43941bd84171ee607ec7bb42a985521964159422182923cd402c80fb004200740138b8b01da40dc0b58ffd04fe3db4136831d02361e243d3926f276d0436083805b885e3de40aa84291ee6108c7ba83b5085a3ddc203807301f60084286805b0fde1e343ef828f0916123c19a409b8136041e0848e9a814f10bc2a6409b9c6a041c7ba83391ee6026c2098f7908223ddc211810b1dc6043401080271956060c6ad80a7044212742508667052e04440878215246a085a110c42309ad04362088f7701e20882085c16d01ea45b204dc1071eea0ce47b984231c6a0524022803300b20074013810b095e01bc067876f0ee61e343bd810d0bee3b8c5c580f501ce356c7bb8dcf013609fc10a82170622416a086c021003a005c0138cab0e4e04348aa911b06ed12be0a480450066016400b904d0f0a1e4c25790e48f0b05b4771816f0bef03ec7be8127034633740978505209e454a257c16d1dc6108c07080d31eee373c1e9c4a309ad042e7bc810b0bee043c65581110da5042e0838f7506723dcc2118e3502920114093803300b203ec0138219062e0c4424487850f121e34872810b20ae18448a993c70265042e00b80cf209a009c10c8423005232ac0b58ee301c2034c7bb8dcf2236128c27383fc820f38d401484af020e3de408580b18a1a0524022803300b203ec0108027076a13dc2a48489062e08642f383d30fca1eac3f7878d01621dc22a4c50d008a016407d80210f0a1e243f7878d21ca02c61f3828f019e122c0588335833a4c0a083c4af020e38d40a48045006601640138cab085e0ce47b983b50f161dbc2a487ef04320c4419a9057067e181437783eb0f3f14142a1478b824e007400b8027019e01ec0b7816d1eda454c771834d0462034c93945498bce0ed40a48045024e00cc02c80270ede01743f787e107a211443c58549046a1fa48a94549885e181431783eb0a0a15223c5c42f024e01bc0b78f6d22a60d3411a82311ee2181416d83e91b9e122c24784d31eed12be20483391ee5041e71a81490066041c7bc83391ee612bc322c5111ef912be1da842f008a016407d801d002e04cc1e7878f0f2618143d587f321ca0f9c067848b00f605b477180e1095e3dda1e7c13306c74ba41f543358622008400e8017004e043419a9156867300a46414107804e00a4083810b99063dca083d2bb0f1e1e1c0a483630912179c18b821880b705240228059004210b42148f771ee64bbc3228d5a80b3009c11d805b02163a6c0838f6d048e093c79a8f7f00b2108c21784291eea3de47b983391c6a0f3c18b835f0432179c1b14339820e3db41278f7f048e3cd4655833880b3041c7b6824f1efe091c79a8cab0672041c7b682411e9608ec013805904690d8e27b83b525764eec1e940598052041c7b682471e6a093c7bf8c831ee638d41208f4b02163a6c02c86050c223dd43c58f79079e14341b193668f17041c7b682471e6a093c7bf802704761e2c10c862f0a86041c7b6824f1efe091c79a802704764ad4010801d002e32ac8aa92b88f1700a40838f6d048e3cd41278f7f19063dcc71a82411e96042c74d831706220cfc82b86c90dde18447ba83cf1ef214a42a1471f852e11f405241fb88de1362083c10b1d3608ec014879f1eea07ec18b83110e3e041c71a878b0686320c7b983cf1ef205bc3f4c72706f10f3e1da805b00b20f3c24484f70bce1e243f483d28f17041c71a871f03f60c4418b879f1eea042c74d823b00520cd437a93791ee60f3c7bc816f2081041e0fd83111956041c19b86d2879f143402d8059091213dc3c287890f16) (ReplayFast.packedGroup 6 0x1c4a8fec0f125b941be2f0906e8eeb19b43ba4f7f8cda3dfa8f5c68124450ede32a83b6a3cf107c26b51e58b2e4c528eec68524cd47562ef92a2a37f056494751818ad246028adc05122b5412621b904884271bd410951b980de4ab22f9c6e10be5046e121811a8a2f14bc28b413780d204da8ccc1012419462634e93168faf1c1c3eb512d8dca44b23dec6950f79457e35191b29877103461d4645809a1912642c0d719090a3e0a7828e8e1b08f438642278486089a8abc247260120e62d38838a02b15b480a433781de0cda3f7c4230fdd1dee211877a88d30e6423451538cd64c22887c0d1253d43f62c39188a1c7096493650c781ae4a22835c0e3250d41962dd921090db0524436485784e2215a41fc25f107d2e5e0408b96a0b705949565059883a4d7a82bc0e527dd413e2139398a08b10748cc503b83d641aa813c41d20c9404601e90589fe318bc3b04de1833e068c6f04775a3aa483a188c3110ee93dfe8dc920e8427084c8f5847b26953dd62d891fc9ee713543a94f71888242ea7a5c25f21f90cde12c829b060d059e0b38125066e44a204dc3d901360f726fec0f1015530ee283848d07cd2fee10a921b042d21f612185eb03d2080240fc6ed0bf902e600680b884f309e416e915e8fdf18441ff47e98cae12c23f2c0ef06691f8607491a28fbf03d40f2479f81e211d4953478b81064a9c84a90368f13194c32f82aa8f0f03d48a3478581d60322261c2610985023e048808f0ccd1dee30784a107fd045e07881168eeb0c3c016476583d64aca38fc17d00591c7633c84370ae2116a322c15f221d17de1878311219917d653980e9207d17ce2c191dc8a9310d422d4539a1321ada257d1ad0616480a24ec5e30bc21b342908489883e0ffa174c77d0f1a02dc004812e85c30ba432f82e088f319fc9b44469a0c21bcc32c87468217042c23f43778b720dda233d1e5090910c6851876507761b4c189802c8813221c89385f286ef20e4808879d112d0ce60768335810640da16ac5890b0e2d22159cdfd1fea123c7f8410b8d1240dc2404107a1ca207429d401787b24af41de84aa800f041c0038079002e14140858f79045701d42a2422187fa336420041fb82224ae2085d3c7002f005c0858ee282370b04115410b800e02c603a936c81371a042fe4059852e199a00bc04500b203ec014814b0222043c0818e35006602c47bb80e1002e43943c9809a8163040c204405b88ee029200bc40708323dfc65584110441001e08181091d36011402d8f7f000e3de420d82b31c6a00cc02c8027002e3dd4286811b1dc602c47b9810b019e03b407380f5058a1dbc6ad8dcf1eee1e043f7848f253e0fb415a8607276d02c60038f7900b63dfc20d82b31c6a00cc1da80b10a923cd42448317063a3db40b58370821738d4010810b1eee109408b8d5b032207ec7bd411788e20292085c04500b63dfc0038f7908360acc71a803300b200840858077022e356c4648f7b09ea119c2e581b7093a1dd208bc05b1efe001c7bc816b1eda1c3c03b804508360acc71a803300b203ec0138029195603740c892ef21ca3dec3c6881d026614e408b834d259a41b41188f7108d211e416a86668217011420d80590042042c27a8f7b1192356c977878d10da06740ed411b9efe3de420d80210306061c19a811b1ab63dec21880731191005e74d805b1efe001c7bc841b056638d402c8017083e10747bb8f7309ee4f1c085c045006632ac7be85c50a6e1dd440c80dd01ae1e341bb4017800e008400e8017004e49d4085411b8066016401080290306061c19a8d5b1ef63ddc19c811b0ba21dd2233c04500b63dfc0038f7908360acc71a803300b203ec010801d004e32ac27a81911ab64bec5c580ed1b9e05ac81b80a51eda1c3c29c8819103a1e34872813301ae045c7bb906d0462119c968410b9d3612bc0858f7d033a001c7bc82b301f6007400b8509034606b40d781331dc6373c7b880e723460b6c08b807a895f00a41fe804500b63dfc0038f7908360acc71a803300b2008400e80170f261e5c872881f019e01ec7be8509095e3ddc19a84a31dc6373c0b580d11eda356c38780a50a7211d427a8f7a895f106c07085c51dc614ec0b5870f1ed9127606b8dce82173a6c0038f79056603ec9e38130800f0acc02d8f7f1c6a00cc02c80fb004e00a465580071dc6042c7ba8421093a3ddc07084190212060c74d8d5b008a49a43b7877d0f1a04c428283fd0802122c352861704620ad405d8dcf01864bea24ec0071dc6102671a80210669042e0108e35000e3b8c0858f77066b060c0c38d5b1ef604ee0789404821704ec085422b8c0e08aa09dccab066a3a6c09d854306f71c6497e4335833a012402d8f7f081e38d401982b300b2001c77180e10ede1e34322886c821738d40038ee30052042c03b806f066a3dcc0c181871ab640ec7bd43359c6a00cc024805b1efe103c02c82b301c21dc43d580210669042e71a80330092016c7bf840f00b20acc0038ee301c21dc43d58021021645b42138f73066b0ed497a83d10092016402d8f7f081e0acc71a803301c21dbc3f78021004e32ac2f385eb1e6a085c0c181871ab63dec97d871f1b9e123c8368bfb1e95042e0398107021e044471a80071dc6016c7bf840f01c2042c09383e3004e32ac19a887d22a50cd6820911b06e1)))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c80482ef013235721a3c70b160e1d84a468a950e162c64435854315f214bc663856f186a0d1c1a983990e8a294c1b983611f710d4ea46852f0ade2c643978a950dfa1b6ca26838b143e09c44fa82ff05de32cc7bc910d253e0e3c0898871287e294a1a8c12d0b5a14548ca8552868f523454a86db06a60c2c1a383510a2e294c38983e3073251148308b1726a6197c8d94c3596323f943a2944d0716287c1388c34998f2be4297870b0a862a5437e86db06120c34529837306c2331c98b4c3593ea0bfc1778f8090d72c64a468a950dfa241448086db0e1643dca448ad714a60dcc1b0830b186a266c08c886a986b1f1c1d88b1727ca287a435c56f09be1cbca0e882527a630d443554938882162c85d532787f64c9c9638528a9231c2c3b0548f84ae08da305c2230c1552363858762a9171bdc83d512b90ce135489554898de60e6491653838e5e1d2c4499383112150fe379943f067d4a2e36d84dd251550ee26e943aa8d31a14a34510d8db6137429786c52219521e56b900d15f1521643588250aa1446627f91190aa141f63ab865d2175378e0d38de29d1b41f474654838d4210d485e5429887250a2a40c0c3039151fe32f82ae889b112c226855ea5a31a742dd874a8c1b1a5c30651e38b56273283bd0b50ece478c96845138df614bc26e8817105e144c8e09076a8fb43649185433a0e650caa3dc66b10a52e1e5b38b8709762f7a8bbc58322ed51e63a28fa0a8ef0cac369547580d21532a39c593201951c601e803b068504fe0ae813ea8df0fec35291b2a15f42bc423546d8b722ed2a35c7451f5951a62c58746a70721ac90bd0b5242d47662d591d910cd423643f81e1211944c689885b9270544c689889cca8cf07240618e56a8cb13548b0546189aa48c25c4d461171216ec2d98b7a97132f4c2d88b88a8c7072404480c8a8c327844e985af136d517e213854ca1c31aac870545d82fe05f4851426980e609a2a2dc3830ccd4f1e25f8693278d51161cc9444a8b34c248d951d18de601f48e88755075e023c96e51818b364602878d14702da43c2a2bc39b23b545fe2b1917f246151561cc847916ae1bcc1cc8469075e4a52a29c4bf0b2e4084a21545182da078aa27d31b10dd51361d69190a6371bf498d54438ac6510aa25c6a30c294a2e37d928b20ed48ce343807d24650f8621383e0a89319fc301517b8aee14d436d94110c5645ec89386bf10ee1c42a23c03f007a180aa22c3ad251145ee36d83cd22f65042a21c59722c50ec635583b0a25b137c896544180be00b2a1fc35d262d50f60f582aca87714bc83b9439a85a13eaa1bc41b020d4a3e117928ea86b1a0424143d18bd60f42a19c56d24614b462b692d0a8631b24394542f8d5a12c2a16c61d079217eaa15c6cb0e5150a63508852a84f013c028861aa84b19941565423844a1ec63d88792a84307dc0fa541f80f208caa0ec5b122c53a3626f8e8c8deb1bd4882541b84462162305c68f0c4e1be43054501806600dc28045ff8d0217faa0cc1050245505e25d8548a82b177434c8852a827138c36950778db641da98bc6db262d50461e69152a81f0f74240540d8f36065a83bc6fb20ed502603b80750c7d501e25d86b2a6171a4c315866b079a12ec8a9930b0d6550160938528a40f087c90354038d46185a9dbc56b276d3a3621c85569b873cbc6e181ad1d1937460d38dd0a7e310f4242522f8dea48ba3e7c7cf1d071e640cd4d6f9ca235bc0c18f009b7336e40d68e82a7df3a1c0d68dbc9cff36d473f81ad1e054fb60c781911e013aae6df8e89035a3caa6ceceab1d66069c6ce4eab8346067c6f54de19bc23be473e81ad1b6537866f08eab034e366a9f5ce031c4206b46c24d359a9e34440d68d34a7cf0e5c8e8455989be16c421c855890471a4c41153e584461c4a2fec6f50bf94f8e32f8756a78f210435b53b789be4eda9ded24f10a94eee0c281891a654ede21b8556a7430214052409d813a020c15853898d8a20f29bfc0ef01554db6329865d08fd4da634a86b4a6cf18bc30b500f9bd23c040cf8eb08bfb1a042fd900f0bf942b601290aca6bf0eac944535180ba2024262513d8dda18bc90c85fd0c0210741dd868107b135d66ba913d030e062c69353178df614bc38a53158c3a07dc2fe530f82d20482984c05107f200b2981c0f106694c0612c9298a5eb12dc24052ef84c20c1a934d2690abd4bae048808309094b760fd8180a5a3137c2ab52cd809a012c0e452b988464a8a95ac0f7060d0f161e284ec911b1b4c0fd817f11194ace82e92aba22a14a2951d3510c7a17ea389c6f90d1e189c30588130e25331e6638871253f1cbc26f8868a5370bac94cc0e9060d403e107900ea1bf1ab486f51afa25613842d591af11214a569079291861a4a54081901925220cfa94ac30d261a085c03a825b2811473613791cca51f1a9c171930f0c2d4a2613b9060817f02fc256413f820204fa943c6730dbe17ba939c44721d949be0bf817d09c6428c882444d889a00b2225c4e90896157a936c441212949a63668666a4cf09c4155523584ce452a911c6750bb607f4133838f217a1ed4803521b8dce18ac90152118d124d2c94a82aea41f008c0138180a013020c05447098cd6187c384920c8f770e4413382ef2012452c3dd888aa41b187c34d4a8b8c562a2a901c3610dfa) (ReplayFast.packedGroup 6 0x52ce041802ca1670e5c859449b8c1a200c24d4d5d8ade3572a58c08903914ea626693a8973f2de45cf506f887a41ba0b3c6ef067a059c1a150b38dde0c34a3890b29fbf17247ef54af888213b2903cf790e8a3e5a42cc6950cda1ccc44387c105de21649039292a90f15eca4354ad9e3608daa55c62b0c422caa848c6fb2121471634991c4a2fb108c1ff5093a126449c43b85350aee43ec35f917ca95319cca0b5125a24a424a859d0b327cd3a3621c8e8c96ff16945bf548b8c3a0f8ca2554078d4a0fec3e881c1096917ce1e69177102217ca892d12522ed471631594069ee743648e244d5a88613547b952718e26264a65fc6f7291649c465f4fe99fd206946ff525f8a5a497aa51c5b12945529e95394a584e20aba8bcc0ef254d129e33284a705d51c768e98885101e221c3ff84df079a45e438e85c509f5528e899856d231520364068832a943225491d47a78f4e1f72955c6c925561482a02c35b07c6501284fc66b0b060f3484f9176909719ac2b183cd086e211c260884a8f931c0c3e4549f8d221d428b3c88122cd505e26f856d2679405e25f884f1102405a84fd09f282d50cea19884ea93b137c2b1859726793f962b68fe48de719b442746ef8dde1bcc3b153398d4a4ce2859c38721da027410590b2a76f4edca4dd07322ed41de2b69076a9330fdc2944f738d3a16bc3a548678b563dcc433549795de2bac3158af0a7134e24579857515cd4e262c39388a92b130480954878b3648c2a3ec6a9095549462559173884210028b3c5a124a11ae633c85650d7e1ae48b99166a8d703cc18350d38b76434a824c5732091519634891aea09319f404c9048a0eb12e42ce9074a8c3167c380907aa73f12fc33685d311021cca96dc5750b5129e6a21811909be4e7a434c30b0dd221a23d7c6bd0e6508f611e8a788f231e443d792daa8ab01fc05a544f853a1f92a23c0e9060950fe213803f009603a47a5543b81de0c1aa1ccd430322384a438c871216a48c2a16c22316610c861c78320a3bf09dc8ef45a989c216a48b0541da50e44948e944638ae6118aa08c43710a50f4620a83d0a7db060c9f6413780c204da306c6ff0c1945de3709176a1271b94849523f8cee48fa009c69500254bde02392f689670d7425944af8dc612ba218c05108610c8633b923f03fa0c8233ad46301d207222a4c6750a9145068a08f2b1c4206446a744d1885613429c4c56f16214cde0f88238905f14d41914351901e20bc1a853278af22b32992c1cf016616946e0460b8c16295a991c67f288d0cee035803d007601a41bc833a8a930f342a4531f910e1ffc2a453178186408a2a4c4b90a914c2e3158cbf263e4a7a945c68f0c4e4a2a983c1191c91480e9018824a53f1a4c25f86b290271a3c359460b8dfa189c305881321f54a5697e813ca40719fc37885350db6203c4179202a51f0f2430e9184a5174cdc87d526f94b2283417789e6a4370d845065203a87243ea411c66f1045474658c85991619470656a859915ad46ce1dd83daa35312fc35b5153898219bc35b50478d6650b422f501d916e12c2761c65d090d32fe36c9322968712fc2608b428f931f242d79464996714c42e94c39813219f480e487995d2166457347d38e9252423e8c3fb0a511f2634e85af0ea51bd61f184948a5f09c4992432386462a521a8c6db28750d1e2c9855e86471bf41a383a10db61c2c1a8838d291a0e6452983610616046419187c90fa21f4c43c83592406087c30e8761075a1d5450f861704462c5a1a8c34718722c1ca469491075a287c58c83510a5e294c2abc58d28a914be561856b09be1cbc37e86db06c20c2c9f28b170a5e2c54378867f197e1874901855710e114be36d85db19650d46a469491068e0ebc4cd875518722c1c48289010e161a149078ec3162a177c378835115f21bd4529837328320d8408c8e41071e0e1485589f486a315bc26f86fd0a5e0d42761cb1918722c1c26f872f0db6176c76191b314a53b0e2f38c39291a52443428347075e47448a946f58bbe1bd404791549873241448083470db61c2ca469491075e0eb450f817f186a2c64561838502fa16148518ec314a60dcc9e983610616046461c93e523522c5c39e855b208d3b0e4cd890512021c2c379910524de156c2a18af921a214bc0968ec2a367513c90d51a9986a11e45618b150bb618ac985928b290d1ef631382230f7946563569232a2a71bcc94a43538db60f341a9510d8b06145287ec6911efd436e2b785b328c21d2a7f2d0fd28fa21fa7d5c66d0e653e06331865f060607ec9524e43861a0d0c081930c8aaf42d426f85570c9a4a7a6aec1191ce9331e1fb83c6997f17ec95e91a899674e24a084c358882162ca3486c90abd2ed626f84dd176921ae21a86b323821252389c4e3264d154e97e814484eb09d494745178b0e1456348877486a718ac9839152868f0d1c54a83530a2a2c7c1d3817b133514561a98347152a05ec4cd83a321b6287a1a9c70b291a2a5436d8353163e1cb428a838d0732294c1b98361061604647218cbf28d60c8c93187c91f5613bc98d45158e1652341a38a950a2a11a49f3858b13ea2b0c804817b0132266c0ef8d771ad6351c0d181851a722eb469343538e1652341a38a9506a61456529837306c204649e98e4286a72c6423493e7288a162c4fa82ff143e)) (q (ReplayFast.packedGroup 6 0xf412c904d19cd33460df8854997b02049aa4c858102028a03fc07f0bc2178c642927b19d2122c249848919cd32ae8ad8ce6993309041a78224992f17842f282b5058208e464d4c9381a6037c60a4b4d8c422d32648c6b5213252ea277c4ef0ebd188e1aa8c5289df188c1cc8a5f0c461d1455085e116621c1c27746238c460e8433186cf0715188e3118aa0991b17842f28c5584a608d25f4d4e1009e2fa260cd37518d52fa632d866307564404a7046e78dce324a311c6230ebd233e01d85e50bc60224081802c8dcf0d3c62846238c460e64373483da98e4bba373c5e118322cc43838a5f09df179403e85df043617641858b2929be280446786e717d2323c59b9479192248fc390883d191a1b142778af498331d143114be58bc21794544c2570469188e64c94fd250e188c66848cf94be5324594462397ca1b3c363862318aa233c19f8a8383864662467d3cd14bd188e9e68be5197a1b3c2ef85e10bca1b1c022834f029a325c11a823905b640bc819823b04ae3064655833d19be03544678a831512188c88f53cd97ca17842f28317279a325c11a903300ea04944b753cd97ca32f418b85df0bca0d3c62a81092a0601d40ae82192799540e0e1813ca50f4a1ca6c807d14be0e3c50054d994be0e4c59e5287a9fa2f9433186cf0bbe19542f286c7067a0cfc0fb8b292a061874a5c807d167a19cca6c9287055e1fb41768b3710be1a3c35a550397ca1b3c363833f29be2f943638be70e5154066278c630c0e31629bad37518cd50b614e82fe993317842f282b50472249c492942d29c20ecc64c4a71997a31ac0c28a71176230daa72c07700f20dc2a3ad475166d2f96a728be529f7177c82c4be5a9ca53c466a85e117ca54042128427166253ec93e85d1163d54069cc94e497cb53945f29398a9ff05ac1b8807125b12f963af807d29ca53c466a85e100e601e4212830725b253e45aa8be4a9f753ec67954f9a9f231ca940d2810836106467d5281a502341aa7ec5e116614e5e2ef85e3272d53ee68086071941418e0b59062a9f3319c3038c7ea9ef11441ef44098ce61b7c20491d2a9eb105420d8ceaa9e705bc3928378a9e317842f28254a9df0ffc6734c8999ce17ac64454ed991a13dc61754eb8e4a05bca74c37900f21532a73c25f2569539659b947919aa33c457a8cd50ec21c9468384f727b63122a71d3c118fd53860b981772145537ea488b3a99ab1c8c66a54cba99632d2a16d42d154145b60b0916d233d53760df9034a9b703d496c50938dca424aa03c5df0bca501a141cc69050631b2a6cc9271761535e5f88c69050a3192a20c5e50bc6019ca2054d5885e52f217ec06b00ce0bf2a69ccb7191e0a1460354d188e20f6aa67c5e10bc614742004c81990217ac64d53c1a7823192544c5df0bc22a0c30f8a88a99b2fbc62d845718ad532e61984f719592f265e48d0aa99307f450054c78bbe1784a5fc07300e218e28bec5e10bc645f2a3cc5df0bc22ca430f8b30a8eb28ac1778a00a8e3165458954218bbe179414c940784b2085a9ecd3d91a152d5663f8b5518d1501664785eb19d94ece33085df0caa178c212932f890a0f7a065c48b01952d660848b58a5634424955c42b09ad48b621694bca35b1bbca38922c9d1b177434c8e8ca1ff10ac87f5083a1d2420c306510586462c6a80dcff927662ba27fcc57b0ade2c1a5efca1d05de27ca53cc6530fd124de1918936885315ec53c40178852005a5edcfed1ed61d64303863d1ff12e162718bd494ef111ca5f49638d5210f425a495f8d46509a4a7c393297524ee21092b10a3a00a41fe471392761c4c4a78b3715fe167c58c494f966e138c4a7817b02fa05fc4af85a71341257e4af896317be2e94851832316661bac53b86d2929f05ec4a789dd0b4626f24a7c5a70b762e12389c93b02f61c4c4a74bd5809a01442944a77a566014453b47138e26268253bc31320364aca389cb370b4e16ec4af8963170a40340be817f0ac2428c5ea8a7707262e94091832302322ccc3898b2b15360e9c5ed9413070a0e047264bdb95360c2c1c986e312c6257c36592ab0dda0f8c1fb8bdb005a19cc13d91ad110e221442687cb0c1a0c9410f942097ab138c5cac6ef2209253e0bd893b166e2bfc2dc89a0929b1bfc111874d074a2254449884d0faa5014306493ba98e0ebc49d493da8f23ed249dd4c717aa268458c85a1075a24ec354876315fe4034a03859300a2244c80684e302fe05f41c2844721da428c239941326ba1c649978baa9277077c9d384470d52253449e8b9512765324806494d870e1d6459984470d5215ec29a894d201a501c3a0805107e2199c939947518ed25362a1894d129e3c94a64c74121d94ca685186ef0da613a4994802ca98f05ec87b8bd5963226842d28adc93c7171478348f18e8a1d8a476c8ed11e201ea4ebc9e313ae169c5ea49e38b32166c4f154c58d0e1d1a2a4c5770a91530e245859d0972133c7fa540789c64cac29481c3258d0fa62718447280e1c4a05cc05d0ee61fe43c080b907d1329e2f28239194d53062c081cf1e0135ae0c18d6aa2eb1b8c8ba54bf8d5212d2a3dc41f0801471e26f91c688cb176ca3d445d88ca190c22e54bd8bc2177c31d54bb8cda1cd2a5cc25d042d52de04280a2a96b1e64444522f8dd20464192518d872e0c3491793db2319) (ReplayFast.packedGroup 6 0x4002008c011019631c2008d4db0021032e0088183030e2ffc3cf8cec815f01f42c94011824232b4a788c9b0066011c00887a5019608fc0de8c7102a233a4057822519c2089c15e8c1b056a04040e28bab019a01cc037848b237e33ac392854c844f33a408080af223d089611f80470576040488f41bda5b2048465694f1193606ec67082bb0cb6198c171806700be039ca708c1b19d2196c3308cef096206c42488984837706e40ef41218242418c63841218242513c2f285df21c6321ca788c9b00221e94669813d8e1a09fc3f2412183062ffa065cce90bbe179407180d701ba32b460d8bff190a438c65e8cd3190e09fc38640af880e06f2008d4f10f1e044c0198c9b008e048462b814915320bd43b8801119d203741128bfe8023004464d812118ae052454c8033008e1e3c17a8771019e03f409e82b5019e1e3c3f8842b083e10b46758ce719e20a3c2868607033a02bc1f680cb1835004664d812118ae052454c8033008e1e3c17a8771019e044c0dd8bff044a004467442258d9e177c2f280e301ae03846568c1b18e2097c8718c8502d64102008c78f02420bd462b8c9b0f5a1fc409e842b083e10b46758ce719e21434113860700220faa09ecc9b0242315c0a48a990066011c3c782f50ee203f436785e10d8e04f467593ab22b6339c95d828f06aa06746708225195a037c1b3413d9936048462b8149153200cc023878f05ea1dc409e816f01fa05244368133033a0d54670822506f232b217acc570bc2178c20381bd038e0b94678840f19ce0ffc20084a30a0a33bc60d81ad10d90b9613187272459071e20386cf0bc21b1c1728cea8377326c0908c5702922a640238033038e06ea172c40d275632aa0e3c77f00e6033c3b881bd01d603d460d8c71033e51520dec5df0bc21f0c67441bb8242315c0a480fd0f1e06ec0ce8cef03460d9a0ddc131027b2a0c67741218efe05840dd8ce105ea048465682e50f622ffc0de8c1b038e0b3c062802102791ec60908cad04be058408986cf0bbe1794871883f208106f63bf81bb19c20bd40908cad037a101c0b093f51936011c01980d128aa06740a1853f19d6055464c41bd85ca097c0b0804d22da01ec0ce81bd038e00e46388c1b17fe1f74a2a42e58bc2178c03980e901ee03bc60d8ce917fe443c245848f29dd04860dd8ce102c2326c02380330cb6198c2f085e305da08fc09082e5038e1f643d880730182039c07583ff18e233a4673815127911ec60b081bb19c2198c32d82ed02420b940e387d9193608fc02380330bbe178466a8c7102a21dc420387b1192e2a7266ac16103763384331865b05da048417281c703c51f66067837981be078c63841218376338409080cf01b6037c06a8bff18e2306c04081bd0189048664d823f037633840b08047006604843ec8c9706f21dc264bc7b10e4633c23ecc1bb19c2326c02380330bbe17843ec8771080e1ec454ecf2919e11f660b0837982a24f54638412182c201c41bc8c9b00661c8c67887b1024205543928cea85eb06ec67081611936011c01985df0bc20ad417a8cad047e0af460d81c7027a00840628073019e039c0758c7119d205443b887c3882e233467587271e510bd615a825f193600cc2f0887b0fb253cc1828cf119d6033c0aa81208377326c0dd82b5192e0aec60d8cad01d24b5a0ddcc9b0f862a74656823f037633a407182f50203177c2f086b1020233c20ddcc9b153a32b411f8161008e00cc2f0903919e21ec466a8771019e037c06a8c71183606ec0f14cd582a2536c6384c9995321dc254ec25f0742058464d80470066178443d87d919e20dc4a79824319d605543b88a9d19d24f9ca734a9d81c2037406b8c7117fe306c0dd903c9533090c66a8cf0950714142f085e30a121444675917319cd08961128c1b107b03a43bcc2cf17550d9e81a8c70844b06b46774121808e090c3b841018e4618d2002c00501e604041a78c5702be08940ed410182424ebc678870f020108960de81bb19c2325c60d412182420d743638a9d26821ca20ffc3670f4e07fa090c0f3000a0ad4130830482034d046754005800a33c408085df0bc22a5c54c861f15350406112834f0696315c5418ce0800b089436685df0bc218d413093af0e4218e49b894c719d610b4211815b000a0d3c62b81010a420502002cce906ba1b3c2ef85e50d8e048418b800501ba035c5ff8c1b21c6321419e422586ba102c112834f18ae1f643bc47dd81a6036460d8bff038e0b3c04080cf01891de63bc8c7106ba102c112834b19c230f4643831d0d9e1b1c1a0815327fe090402385df0bc2283452a8a57059e306c06990e5047a1f7413f836b107a188467847d98bbe178420387b122ca33c23d8c40729ea103ca678ce68ef30d742058225069633841a78c5701e64f5a205c6cf0d8e508419f940a844b30f40a98241190e07a418e82250ef21f641b241218482502c64381e9044a1de43ec840b18e204843d88c3d02a60d923d8c7b72816321c2058c71024209040f482250ef21f6462b814d06c9048618e812102ca30f2205cce901c2055c64381e92802090402385df0bc208943bc876f080e45944664121862e502c643831d187a07a407981db0f6e04840ce8c5701f60d3c0a68c990f6204ba002cce90482011c1b387d90fba1de4112800503d2439464388cd0816))) (q (q (ReplayFast.packedGroup 6 0x1ec6a7887b08fbb033c3d08bc7010223223d6d4fb000918963d6862518151eb6002939d0145132e00280a30bbe178c26587ad1782302a3d6c0050146132c3638729022e4e5c2ef85e307be11ec6028c0317f21c3c2e88b1a8997132c312c117000a060c9e78c488997045c00284cb03064f3c61b44cb86ce1b1c394800506d6132c9e78c428a4b4ab4620436b8306045a1b3c117000a028c9cb8d04814700149e180a285ef177c2f0863885eb2fcc9fc8bf8814700142ef85e30caa028c330932e8147045c00282f505ee038406f87a119fa32c404080a3031a335a17bc00506ce4e6403980650bbe41641b582f5022e00fc9bb87db05ee1b3494093a30bbe17841f683350a4a4ee403e87ad171e1f742c38bc51796254c3128621020d1f763ee8c45030a336ca278bc915fd1eb63ed93df030e1eb23eeccfd030e31023edcd03030e310a29bc417098a441c29b47d981be03645fb47b18092011c64e47ad88e233da3d0c0e112b11dfe1918a628c4732543118cc08b7b177c2f28219036e47da11ec5e112ba1e845a6862b1509045e002877f022e00142ef85e3181e4de49e181f90479132e3878b1a847b31fc63a8419185a132c5f880dd047a16f40a9815518d650fc63b45bd8f5a31940658c6703d231fc1248035007e032c63380e9009617942f1808916b200b462580fb25ee0bce1aa877918dd08f663a84cb17e203746168c7f08321eb46328249006a012c01f86630bbe19542f085e50d8e31a45aa94d7055a281c45e8a09169a2d64625814905e60ad40c8818f18f231b482787450e520e7c18b836d047a08cc63344cb985a132c0aa87b0899731d426580e30b7a31a23e1c6630d9e513c1c545bd985a22dc23d8c790a7b513c0c98c6c899722dc63f87ad18ca092401a8c75083216f4872881d0ee6201c228847b209e31e461684190bbe178463b85cb09ea132c545853c8b7b177c02485bc8f63413c63b47ad98fe1eb463593c30d8e413c63b87290e1e1ec40fc840a8f632d5459947ada7024fe41978c2d18da1eb43d8847b116d1ec65ee8c6c8f5b30b40c98c788f431784543895c8f1f4f1458d41ff850a07fa3bfd2d527311c9e24585a317111c366008493181117b632d8661096116f682c8c7286d70dac00245078bbe17848b244719a06143462f440d80c2079217ac5df0bc61094a684117815a001432d86610bc20bd42388083022e1032264cd0919ee144462f4471800a11c49d99398893b2db488b4471815a001432d86610bc24e5c206c4b1204e1034171c2e319fe123c67c440d800a413c2f090270d9a14840af8ad307b74dec1ed85070a1231621edccf50a2231720afc15f25510bd61b38043015a001432d86610d9a177c2f08c7d185a00cc1ed84b118ea409c06b849118e63c4c17a8561209e31dc9f4852102aa141c5b88b73273a2fc40c78c6d0e8a2ddc33986df23a6221c89385ed0c3e189426442f58bc2409c61683db18ea31f433086cd0abe31e40c885c105ea2fc21f6c04d07d90bd636682f5125e14a41f6c10902010f6e2ef85e3084a4e5c1ed8c7908e20fb2203cc2d18f20fb60c88bf086f31c8431a436b8bbe178c9bc4367a79e00121b2c23519490bd632d85e10bca2dbc88b8b8316f616b427789b70eae0ec40dc8a3504722a8c1118c6685c712442498cf2851f012c90a41d988ea164a0e3cb15162e187c58c407f8e8a1d7a008c4751bf9001633086cd0022157c6778005187a196c0fc807f17fe2ec4026805122762f5462b84b506062a0c5bc894080ff00446768005187a416c0c58c70802333bc0028c3d002201fc5f38ceb0b8e31c404ac1650fbd01fe677801103b233ac0e38005187a02542a7879f17fe07e460d807f00ea4ab20fcc04b119d071e2828507037a339a03fccef0bc2178c03f849d16de10142498ce680ff02b46778005187a00ec32d8661091612d420f81bd2756191463881a700fe20b42de41bd8bc2178ca3d409583b233ac0088cef000a30f436685df0bca2eb42c781bd18ae071c291807d17fe0114541814f02ba250c5dd8a03103a0254872823b03f2085c64341d9800a2f9c61e41bd88ea1632008c01119d233bc0028c3d0b8a2f9c6754011800a30f4008905b18e10046677801119d1057629b882f0a7500460708005187a040c5f38ceb02b205740ec87a10fb606f418b801127b6330a0dec005024630f20aec005187a00ec0d181a718ae306c090c04d16b100460ac85e10bca004411d8241046a326a008c005187a040c1b2836b0e1e33c45f28c9b069e0d2c62b8ce102ba540a002c65b0022330c0a981bd000a32b41478bff007204841718c7101be061c0418ced0f3e33a467785c905ea33843ab81a909de07644ad87a121461f6c0848365069a315a17ac2e318e206141bf8cd285c7001465681bb19c20a3c5ff80ed0cb6198c2f085e503ca01d40af823518ae326c171911c851f060c63881bb002200140c18c71044a326c6568cc30cb6198c67082e30576089e1a58a0e844b196c33185e10bca4e948fb81b9036e0b9c11c40058022330c2f085e5044a2ffc0c1800518e108960088cc30bc217941128005800a315464d422598e20614a278cd2837b004466181130496091c656840b190d04860088cc30bbe179418b831d0636321c66982a3043504062f285e3007252ca065c253059a) (ReplayFast.packedGroup 6 0x532c04b87f5036e122c8c1400f840204cc0688121019e05940078c8d0452312c60782f318cd003e0b2813301a20484067800f01964b64607400f82ca08041ef813d275606f4090805300ae01540678005037e08a463b8c6729f231cc1da850d07d60f3c3fb800f109108a681a825f29ce0c1403e81e987621d7a0dfc20107be04f49d581bd0bc254041ed8aac82cb08041ef813d275606f409980d1024232340b281bf0d8e1ca41148c6a837f32341ef93ab037a06fc04a81e88453178463b8c7f29f21c3c55c41bfa80e01f41ef86c70e521d8a0b2cc8d07be1b1c39493ab037a30640b2836b037e501c101c07d0ec506fe36387290bbe17841018c5d18c654040df822884071b1c394836304050dae6468c1719a2188a1b1c0050792177c1a78c9d19523204286870f1785059664683df02ca4eac20581bd03d20d8c00286cf0bbe1b1c62e8c631856313462981bf09650d8e363872904060bd41b18ca9069e333a1b1c3db17210bd600285df29da13dc4178c4927be17ac5e1420399920d3c65141e9800a1b1c39485df0bc20bd4a76820324fa07a468342f58d9e1b1c1a085df0bc22a9c5548a4509924e52101c00509ee20bc9ef8aae840304f409980db01a2037409080cf18ea316c6108cb1019632841018cc5069e33ec62d86cd0401080e0658ca119f6316c36694dd19c60d54100ccff0a461424548413d826604f406e812118ea036c9a08cb083d317ac55b413d819e451c09e41bf800a0f242f58c8127160d3c626413d8266036c0688121181e31a4244812107be032ca7c8c7f18e6012c625842b019e00141e486cd0bbe178463e85290a222efc4a493c11e960964205816921fd04ce09e813318022fbc0908bf10d9a06fc29181e917d603549a08bf683d304840db8bf0837f302432d86610d9e17842f186c7037a10148ad8c030962437c03c8421037e40046028bfd17ea14242e28355155504f60998c0102422fc406786cd027a5144291413d8d9e178436390d722b504ce5f78005076a04f45f680fd181214440f4813317d606b4249836a8267144400283b502422fc40298057019e4d0c8c1848b06d60f9c0d787f917fa1e5c16d813317ea0d3c81a8bf883d3144400283b507c604845f8819d06d61c340db8bea827b2fbc100813d1806035c0fc8bea827b07e45f580d517ee30241ef8c0b17d60f8c32d86610d9a177c2f084930a5212d45b88b730c3e2dd2090c05701b2034c17a813d178e2fac1ef80cb18162fd42448c010c0e04840f48bee8403144460441e9800a122460083b503f22fb460481a30a220d8c436412181b204f417a8bc707be302c0698beb01962fd42448c010c0e048400285df0bc200f44b485eb17e504f617a80e104061e84642804b0196335c65081e90bca177c8718c8b176204f462041e981c2080c00285e505ea177c8718c8b040217ac68087a1019632840f4804b0072020485180fb00a6015406785e10f460fb462d92f1069e21ec662420181c2179417a85df21c6080c64587a1019632840f4804b0072020485180fb06f2338c10087a307a20fb462d43d180a60154067835525e108060f48055040209fc9aa437985ea080c3d080cf0ef1080e17a8c8d01a60de410184cb183a001417a83df185217942ef90e3182217ac02b80551826181c1e885250c5a21443d294e704fe21f2292c25f0bca177c87186cf0d8e1c2c41f927e87a3308c61485df0bc21b1c3948c1704531c3c5f0420381a60de42658c1d000a0bd41ef8c290bca177c8718c110bd600e406785e10856080c6068c8d1826181c4b58f4b182e0d3c55b42038856149400280d306f2132c60e83b505ea0f7c61485e50bbe438c60885eb0072033c02681631e9601ec60b82531826181c10187eb07a211449c2420383d2015c02a87b30f521f9c114820306c218b2292c3790996196c33084b486d7014c02b836a8997001417a83df01a60de461485e50bbe438c60885eb019e06f420f92e1184e014461285c307da00e436685df181a148c7a58c17191a304c1a78ab286f30de4244c4a309110de617a879f000a012c5d886cd07da00e404090a301f6032c1ef85e50bbe438c2f0852909964ddc1bc81871856311c6178c31187e17ac3038511177d0de662f8d0903460de2265c2f5009600e404090a302e6439a264c005079232243038c80891317842f1848887bf10b4283436b86d604c2097d423025d0de6093805300ae001424584a3099233dc09883b506d71e4c3f983e685eb037c0708c930fb232c404082f5027632da17ac0df0fb2324c0258187176230ca051c5df0bc20de2002c005209e00142ef85e326f2028a08bcc0303063102051c0a309960bd408b43678bbe179465d90e31105045e051862504860d9c265811729e230c40c18bf485eb0bd42ef85e521c653c465d43678146132c9fc82f5a9e2220a051c4cb27b60bd400280a30bbe178c62183df08f60dac60242f586ce00142ef85e329ee00140519397022e1f740518005272e4a0426587ad05ea14943d893db187d1ec69cb93db188212346234525814600149cb928109961eb43d8811702b2177c2f1803300ba20241b58bc1000a4e5c6018c012216302217ac7b1022e05641ae8005272e177c2f1939907be01dc23d8bc705ea017440484c51806060c29242f5806600d401882f517d9)) (q (ReplayFast.packedGroup 6 0x114e0ba809700ce01ac182803d214d04ce057827f012e00e401e803f05fa231c484867703fa04cc79a8d531e6e10cc3a28453108505d60ba89208913046470f4379807a00fc2ff417586f205d41fe8489117505d636a86e10dbe05d449c448992260c9417788d106f2244c3368691007200fc3a683a5112a1454420856125ea1ada20ec3a508390ff604b8067007200f4035868904e20c141564379864a0de41fe89130936122446988df211a45da244c3fd0912145c489449b87fa122448986911252235c2c4877489131b5c370893e87fb01a4033806b00da0ff4897838d09121b84476448992261a447bf88d087fb122489a848907fa1b8c489866d007a3eac864851510fe236c46b81e1227a423c46c86bf079a1cea244c9131252234c20ec6e10a2d0ff648988c311961b848864379874a2342192c097117d0bd618583d085e7526c42342298ada1b8433c918b108d05967108e6d0ba239ca04bc41d012e059404b841d06f2234411482f305ea2484897838d0e06019c0358913060e43f41d3889f02f6422447e91c311cd0bd604b82dd08390bce37286e1121202bc4904175807a00fc3408602817b1a4435a4097845210741bc806900ce00f401f806b00da231c374809702ea242405786ed0c02180c340862f1242244c18386530cb2238c4868583017a0e848164175917607f4179892102ea08a4033803d007e01b447183cd1202136417a891285e722ec0fe85db04520de41c89139110e221443f91270f96190446886e90e5a1c0c18586c509e20c920bac1fd04520de41fe88fd1202158c2cc817503fa00ec01e838f02321d147134175807a3d1a04bc8c7083a0de401c8019007a09b448982f31212025c471868924220ab41c682ed091205d449044898cd61a4401c803f2272221c42086b7096e12042418561087a110447390b911f90bce01e803f05e5025e4898229007600fc1e684891242025c08c85850e8a3982244c5db04521ba41bc872d213e45dc89288e7110a187430f890d2482234447a8703247911c63e9891a883b107448d43fd8d0a00e401f83fc883b1f4c1bc43fd8882162c24343df808a461a1e9c6bf20f50b96172848687a3176c88843cf8cda1ce21e0cecb063e3bba1bcd0dd12490dae2d0933486c719b414742f589823d0a179c6ed23d10b9621e84d685bb0e64897429382ae391a147c59d202d09e637c862721f508a6034806700d601b447641758736025a0b2c397225d04ce2ed90bd0f6a452a065c3ff0a510306a5a8196817b19b486440af8de24c8a04bc26d0d0e2992046c08d115216d4452408d8b7216ec496408b883a46ca020c0431b56011c74c92e518c2010403980eb1d82022c16b82db05ba02f40608eb90cce255c8a88ec90f8e025c54d8979074e22ba045c0431b5601040758ec101ca34fc0748ea100e2011c74c92e5046208dc3b281f10c223a441568ec9050a025c45e4041808636ac0238e9925ca3184020808b095207c40468230812f025c3588ea0811b4b940238e99011a184476480431b56010404584a31d82094c75086b11229023697280471d3201040218dab0116318499b84a881170324012802301160234309941f07fd01060218dab008e3a649728c6105ae0b3416e827909523a8433380c712ae3b2405792e5078210cc020889b1262032c0998fff045e05cc01641338086011c02483f5076225c44bc86990935032e44d83c122a20ff41178173261102be0218dab25ca1ac4760841f07a5025e0238e99008636ac1668253288d015e0388075276240da02ad2630dde44a2029c293239d003e09080531896003c06780050792198432a805718b6035c60688b7172e11fc02a81e480af04840298c4b001e015c23a80af24b9015e0298c5f001e033c100807d0669014e0078053019e0cd2029c053019e451c099807d0196015c029800f0d9e177c2f286c7275606f40b282011a0633dc238809721c60f7c19e87291a162d3c17a8b90812f014c03e813304020594065805702ea025a100c6610d9a06fe2af938882eb195433182ab0d9e1b1c04a833f0b79059602b93ab037a04cc002807d00a6003c14e813d271232dc6818cf701aa11c461288b708a2059427b8095188905960028b8f171a1fd42cb8d08827b1b34330855e826701f400781d900ad032e02980cf25b1025e65b80d51849015e0078057019e00141e486610caa11fc9534057801e033c9538053019e07940078053019e0cd402ac061007201f404f858f214605d40ef4053801e048400283c90bbe17842f2805718ea01540808053009e014460780d518d2438c1ef94e329f225aa02ac12100ae31d4007810300aa303c06a809718d101560028121001e015c63a879f18f2040c61684f90d9a0154330848918e631f42af85290a2215d45c640978f3e31e429e8c2c80af003c09080cf00ad01560078121019e015463a805781ae038c6078c690ef21f0a02ac00f019e0cd403e8121000a0f2436785df0d8e1e7c63c8057020630b427c8055175e064c63682a329c60b941a0937d14d1015e09085e10202014c032804f00a225d460794f901aa141c6344055800a31dc9d584f3037a2e642868c7280a700e42f285e3051d003e09980db027a08049d581bd001e32bc62880db196a14340688c1503f2036c0688c15024231a406780050792) (q (ReplayFast.packedGroup 6 0x23ac370857924bd1f4e39c87c387260e54462918d117115b6370856d0a0220447d547bb84b60dc23dad321101517c633585f0820b041498747b1806a00dc20447ad8dca1c222f8c035006e187c2f8445d89821172280c4df0a011ea62ba873920e616a200ac01517d11e9600a94e08f47005499447a1802a5162226c01508991e5e00a94888f2b005498445fd802a17f23c5c01511191e0e00a92728c8b005432245f7802a17da188c01506211c7e00a871e8863005421844c3802a130a3bcc01526ed05e600a81788eeb0054982475d802a4a5a39dc01524e91cd600a91588e6700548aa4727802a42aa38ec01521d91c3e00a90a88e1b005486646fb802a42c2016c015005901ee00a807a8c5b1a7c316444f8122113a2a9c6cd0d92154a37cc6ab0d4608ca36fc015085643ca36bc45129851b56372871c89a7105c26946c58e5e471a1bcc1a706f10c060b583008403158410046bf861a46b233bc6d12565190637094a28c7f1b94a54462d8e02219a314c6e1282d1896370949c892f15ec24b42f7885a0bda311c7490e4d184e371894e8c2317846534609887a4ea2253c6ad094d17fe37090768b7b139466345598dde47b219ec6ef06790d0e3778342867f1bbc19f453d8dde4a42257c72b095d149637c928a8a2f03b43c545158dde390a283c6e924ad140e397942889fb1b7498d44f98dde4c321bac59906e913ce2fc83bf26f113c60d6814901fa144400693e089a7171401c44cb8996269c2d28ae28997169c2d1899289930e541c989e689670e6c23c449b8d0a414224bc6e924c111c600a945c88cb1bac3a34453834a06ac74241e383c60d021fec39908f10f9e0ac81570e290ee6390918487231434159437980a201340cf83699d7a123c760434180a2012c7908dc1091e3c62192c5cb1e410c86377834086034f740f142fd85fa20bc58d852d139d0bf64e289c30a62271a16ec48b0e4e2e242cb89da801b1e0c3f980b7001a0f9a15cc03101a21dba15bc60910061252147c0c30d5a0eac8d2415d8e3607ea02ac16900a904d633586fb0a624c2a099c99713421a4c4c88435097619bc09989a70e5a16d48c490a1133e22544028841051e04d4353898320aa11940ae899c851f26844c8866f09761a4c4d390a1112a2104359861d0ffe10d44d1875d238a267433f86f1230a411c1e4845b0ac211e41cd809912f904ce4d08997051e04cc4cd428f932e266c41b9075132904ce2ce866f0265057633784bb086a1bb4349815d134e1cb42da91892142267c44a8891026a1ffc40288410ece194c32f882320aa411c17682ef10a6024c4be86bb055e0e6c1c694bb134905763378759133626941478994826720140998873133d04d63498841100a12ec435413389822014420929f291610d4349849482630224785409784820d3c1b48795026901b615f82bd1ec901ae6ec8dcb057637ba034c67104ce0bbc1454067802a1b445ea8cc7005900fe0a78130807b140c35e84fc807736cc76a82bd1dc100e60aa8509035a0574891886c805f3dd48b785588033194c32f82b0802b04cc4928015005e1bbc01d803d2032025c1cb88bf11760bbc4894015802a00bc03380690dde00ec01e901903b6025c1cb82fd117e234444f89010746073c1bf8ee4802b00bc0358097003208c4377803b007a40641cb82fd00ce00e400a806d26760ebc064939309ae240445f88e7122612fc01f8d5f03063b9a057cdb105823b4a01fcd871c560b0471b402f815e025c00c806b05ba00bc01f861d056e25dc495837912da187c2298972856f00bc47183fd1176025c45f88c7007e18741bc89130f76242201fc913064a00bc46380af0d2a248447186e30cda0ff445d839105de3242017c02f11ce00fc19241d189263e2a01fc913060212ec337806700da00bc22884d3118e00ec01e803f0e561b8c0e887350e660adc22c8f43063e397215bc03b007200f4696831f1aa9074625d866f0d4210d4033806d005e114426982dd002a025c064801900d6221c43f880510821adc359861d03a2125c60f83e32906512c15b82331b91074625d866f012e006403582b9057a520c1188c9e81ff0bbc91a402f8266249404b88bf005e244c1778015012e019c99d80c505da1aa403688bb07fa0c8426c87e8805f244c18088c70dc643dc19286950cda1aa404b806900ce005400c806b00da0c14480933b018a227c0f1823111a20c2c01788fd26ba12dc35b885d11da1d9c427402f91321a5433683a10e5600ec017803f0ace166c39992931dda221c442861d03a21f0442094030d6e243411192090c523d3471583b901fe004a19dc6dd27c90c8601c803d226d0c0649080af86420b74057809700ce00e401e806b0eb20cec18282a900d601b431f8097117e242446388bb1236244c315830086430b74057809700d2019c035806d06420e7417e87590e8a18fc23888bf121222ec48d891311da18ac177857b1f3911c649b896488a708c4a01432180d6114c16e80af012e0064036839b0c7e08c4a01891b1212243446388d111761b74310830b06c20c82229c75905b90c0604b8067007a01ac13f82ef03fa0c0479c42dd826624920bac7451ded04ce192817508e2244c34f872d08a622ec13382ef05ba02bc484809700ce01ac182803d118e07f4099838f1e6904ce1c687430265) (ReplayFast.packedGroup 6 0x3c1a480c19f0346376a47ec1570296381247dc04b01ca01ea463d0c720d63752461c8c71186360a47acdb11cf606b477648eb81b2034c68942279c5638cc71b88eb044d04ce099899291db268c315899c91d738ac1608d8685cb0b9426c4409881227aa472c2ef144d204e12588e5029a204a0aac15102a9239e25d8ad691cb489417846e5945a1b9451748e381aa36ea470c63d12be01ea46fc0431b45236e06a80db1a212366392876291af0ec406448d393ee0bbc51048d1834e067c76448cf834e067c70648cb833e34fa0aac15502923a1a464c14b02b23822463c19f034a381a1bdc5e50caa1b3c5fd832082830dec0a048c593ea0bbc50f442581d61092461c1a11b1522fe0e190d08d071a0c45ec6ed0bf522ee0b692ae9173166c5bf48af8b2e168c58948a58caa19842414243914a090c126823f1eb1090e4528f4904863dba452c241049e092c7a9489fa6b6154a086c2470219226e129823091331ac4327904a8de31bc433f92b92309223618a86769107137c05a4009857a0022278c49309e122064c481cf14a5025e0a6809690fb20ec8a348518926214243dc1f50e6520862cb8531104216a2429c50127051aee33d82670e5610e435086bb10a6209c44391610d7a484a35dc6c30d764cf2439c433092921c631a8423204e4a8a212c42509b121ae27091970b5121a600a91de8d6719bc42087ff08b64a3c35948678dd24932432c6ef28ed1d36905874c90bb040c92c485181a213c2424c25905320c1a162c24f0066054c16240b782aa05640ad8e128003011417480b700021dba423c47b254d21162868c3b25d23372421c16d0a8920de37791e0905b15eca30922124bd208e29694610b3e404a40fc52d28c2167ca4a47fd8d5a1ff240ecdbb1db20af4773481382a6055c70148118e061bfc3808aac9013130482447b581d201ea2d6c7e70f6a27845de85ad17a517e62fc931c900f20c42ea48038c3e2d8a400c30b0e064e0a3fec0c323351fde0e79487281a20aa2aad0b50aa91fd634a86930d1e28da3f9c18f031238823f8c6570ca6012c02884b48f6b1ed4a3689d28f6b16cc8f1456d8ada351c77d818f1c2d15b63da81850ad91b9651e84bb146917be37285ee8fd735c472981831e0517ae7e48e5309ee3f62143c2870bd627da3f4c6910fb91f9e3f385a70b42166c5dc47e78fce276c2ca89d08fcf167c2cc89ca8fb31f6450583a9130d1f661d283a712fd1f4e2cc884a8f8740ac0fa4623a262169c2d1859f136512765bc849c8457188c2cc85a7136901e603c822a893b12745cf8bd285b30b6489f86668e6352e419e46438c861af4398855088531ba4214455d8aba06023dacd6b1c99155621b85548f631b1441246fd8afe1bf23c8c5d711021ce23a9c1670dde01d412d9129067d1d3e03783708e2b0cd424147118206060237ec4370982192e2cd81cf212e1552323c59b243d17c6729831d1e8115b670b81891a4d144e0c78d42898f01dc8f7426384ba098c19043538cde130440942978d2e1a44520427984be096c154405b81e20a5c042805a807f053c29d9123007d04d63158a1f026a523413c8a1d06a6131c50d427984f22862263d493142a424c50c43538b2a168450e817b130504d6385876306a604d450b43539432287c315882f212609e465f8a15143a28ac342843d0b1643dc354838724d104d650f862b026a286c50c909304f22854a498a1c84f3287c512870b0ec2131c289827906a6285ca2184bf2041144e2b18870898f166c2cb89832676285a1a9c70b0ec21aa451183530b360c0c4c143538e16131c51287630a6a158c26f8513142a0d4c42392031441144e38587610d521d8c2b1868520a215b450d8513104a48c22b6d0c507f607c48af44c78dfa283a1f3c0e10e2a1c441f384c68a03192c323948488132b241778a14825f177c37686d2816b10242cc91bc80171a0c40f4009847e1e443c080b50012002c09744b9888e40343cf901c88bf096419e445d8e06102441485990e5a158c26f85510c9619343a98869112110262cc88970e9e166444b949f2485022e0458b5107c214821e3c2ef26d10cb63979410851b10fc1e340579f9a3f7201ec90b11fe24643f3803d11f60a3448f88ff0eb2248c2cc90e9112242d491888ea807b0a3448f80570f6a23cc47f80370066162c47588e1065a241c488868f0cde117426087fd1002203c432803d0a561acc30e9185257a4caa196c5f112210a3647f8911006e00d420489070cda00c401988eb0f86213c741888880af1ed447988ff00ae23ec146891f122215b4475428d92220a34470845d0ff607843ac89230fb243a2146c031006a1a142328759071a248c3ec90e9112a224c44887b9101e42d4475850109be1ba42a888c50c9e190c5ab828c80af1ed447988ff006e0014806845f123e1baca098f7111ca23fc48884bf006200d401988e1099e17c47a28d7b1cd6241c0f7832d08f20a8c02b821488bf40344728031006e3dc447087b1086a19e425c890708be1ffc44387d28fcf15ec47547d98b32168c47d900d11c917c62f8884508b91ed647f87d9123e1ed43ac89228f6b1ed4475428d851a22e222ec031006e11723eec437235d1ed62cf852d0f6a00dc019857b00791f663ec88fe8fa719e42be87d28fb31f6444288eb0de624423ecc033101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6439287210062001c35490f700b2430c1db81bd27f6258a02cc6a9087a475403c80a1228a4fec02c4007927e25dc03c87190e4a00c400380db0eaa016486e907e821725bc440851080b328dc03c8689076e07ec02c92bf20a5016634480590536473437d40db927e001c4bb80a1255601e43ac87190e4200c43ab865f0cba1aac83f8789021611ec2c7855b20c2036a085c10b084e0f7401587728537086495b80590056009ca5786d2800f24fc4bb80a12556451c51b80790e321c94390809f00621a0c00583d508f611ac822829b041a475401686ab0eaa24ac82b8006863f25d418f831b1e6515f62be8ac3264e2af22bec57d163a160c574457d8aee15f45794a3780ca01842a24977927e20ec953493f97ce150c3928079107600c44bb842b16d24aac2a2893f060a409497c840b269524fe018883b12ee2da403c893f255610f40c99094946b0d3c0044977806220ec03c893f12ee1a2451a84410906413c9364a359076150c8a380310eb2163c4e249778a8600c43ac883b228e25ce2c989c4927f1aac18289c68063284401845118bc231f46358c731896319ca7c8511069e2ab246fc04511bd21960d18e00878b483c1cb8218877f1aac3aa86a928c500c641d85430e421c643ac803105464a9c504865d0d524aac913813302160bc62ad858e8267109c1df809a8063437401881330d52430a099c0311076150c38c8759255604cc50442959abe060c71c4133a5a6163c2ad8a20806301e441d8543060a1c640fd872116d200c435490f7052a2eac34184b126ba0f12018c37f10762da403c854300aa451c38c87250e421f1c15282f112ee518c8c1875904fe164c3e383050292518c11b91411aea04cc01842f1884e472491340319aea090c01880d905e10f164b983c510c924ae0f586f8920306446a4429192021202124c29f0521091649582451e6609247b7486590ca036a1f0c93f1e3d0a5621383e107b2002c1de8294945f386c0c78d48945b4eec6b981831ca9288e0c281891a5928869138a118cb628261bf8756940f0c744404a039a7a060c70549699a92064478f47c580da01aa3b9d06104310bc64b48f0f13521dcc3e282f113fb0aec15f8dae93c3267c30f899c93b734b40c58e6a93a7060c0c38d7893533bac4d48e108217027c050810a93a32204875896b07261ac44ba49cf882221467c98e391baa357c7c588511d3904ce0d48132931f055c833498d86aa263448381cf152926364c7861f131926de1299004936b26d473b81831b0112ee0e78f1e844f2d0c5c08b4309762d820c9c6550cc60aba05cc10b0149001e4e78193000e06140c682270d6239aa003c243000e1ac405c4193939e24a44e88193136d273e4e789d3030a063473b49d39fba061c72a49d19dc61ac477e49cf9e0a388c0c98f2c9397195c8ff49c78ca651fa4e2c9cb138a271c68e81951c3d272e4e58189030a063469749cb9ade061c0c58d24938f064c9f68d4c938b35149f68e1493870ebc0e448fd9e0a388c0c78d50829323f40a442a58842100a14ac295054926de121893f103926d60c3818b1a6526ce0c181871a3126a60c88d40930f06446a8497f8bb617745f14979826a2882472c8e513f925d679a8f6d063a38d2153ca110982284a02cc2a700b125ce32b94248c0f292c25f8a52817325a47e08fd51eb63e847e98fcb1c9e379415d8153081e181c249803301aa02e240ec96912523c8c40e8ef31e2a36ec4ba88e31db200cc0a9840f0c0e02e21e0c3c11c1e384c18c8e1492d725cc4b58e4f063a3cfa4bbc163245125d67908dbb09263c524b9c96b06360c6471449718b92173c7ed496d8cda4cc437194ba92d73cec722831f1f4125a602480470086371a4b2c25925360bfa498c29905fd00c60198037006234a206dd2e7256e24c206cc0d901b525760d0819f1bd9237e02488de82930524701814d1c2525064a08a7f1649256e200947c9257091449549598bc218d45aa40d981be036206dc0d901c6036c6a44035806600d40188d1e92af0e14369495393060bbc4be490188560b9247ac90111e9253e25f84c115750d561aa8fa91d6a0d3c7b1435586aa3a941a58e9486ab0d341aa8f5492930d341aa8f5692870d341aa8ed4921324246dd49418c562cb246bc0e50102235c94e493f9dd61ac47964925808a249212ec63d0c6a0974a2449119222266a229cda508a63ad2463c0df118d24a64948e1a927329cc17f4937869639e2471c8e3118d247e87b87c7123d23f60a888fc923f409c2944901923e24040d38ea0921b0df436948e381c6238a122c24d048a092c20c8f3c88231044486492b883224aa498c5e50da5106611d93650485104620884191f1124ae123824f1e7124a670886b11c451df615c877d221d249602380431b2d200e4018b609233011448c4923809e094c03d43c187820c6c18e8ecc924337740d08d9a923f24046cc491b8b9217447cc49198086365248acd93058238c2149c0b7052505260a98151029239f23dac04b0f69244e027807a921b3e5420a8f8692171c843b140dda1ee1d7a06cc0dd01b203846af40dd9a82037477348eb8e1a408a068c8eb1b6203446a040d79216035c4864911898212fc4d44907920e36ea06bc0dd01ae3442486cd4901a236ea485c0d901c2034c68a49099d0a06b4790490788a6) (ReplayFast.packedGroup 6 0x3ac4b0806b201a0dfc2a081ed0916077c47192270a3614640a4897510a202ea064c8e300d609140fd81330192022480681808267091403581df11c604cc3af837f244e41f487b87c70a364e2496590dd046e128e02c8975130504ce122806b03be238c3a18133087a489c1cd91df0a3625d447e41338e860914471854103da14fc03584d72596017c18e920f244e0e6c38782150266121a20ccdd11dc901ae035816f29d21c94035440f83924b34084802c863b40347b884ce85732c7c56b85af160d0a460c58c0a848b413c1db4235a5864164272852883ff03d426b41ed8e42029a064c0eb255501ae0358089038a06dc5f381ed21ee0ec446b80c901d625a488441ed80d61d6c3b0875f0e421d0c29f8be7038206dc0f6839b172e0f820f6c089009603ac95584d9148a128c1488529273204cc39981ed093d01ae20c905b02f610640b6914700e6153403892c10f0e06e40da819d03fe43dc1d887590f8e1d5c9c4823725a601aa0ffc41902da451c039854d0e42238c3af83810f0e08941cc81fe844b12b42f687cc83ff06e40b680730a9a1c2c067807125821e1c0da85a305c2089436984e50a3246dc2079033046a0f640f3824511ce273c42882b91d7e3d147f08e6b1af6054c1a6831d03fd21464d987158ad215fc2bd8b468b4714ac0e581b503721e1c02f807125820674457839b0a32168c11b87650c2a04cc96988e7139e13c438a8ff68b47214451d80590b46231451a8a128b4712fc2d18a3122fe28ca51dcff915a212fc574485190a2090c51cc8c50ad22f7a4b4c72107c110661bf8968848b1064122496991be238e39f87190ec5237e0e4804d0a3622be1c087a50da5064668881911b090d2e457834a8b47237c2d185991465237e51d859714711df657a8563162513c646294750b322f7a207c2e1236e466c836903b11c600ac04d434ba3822b8a15ccea91bbe39247df8fb105723ef2162c34d06963a5a15cc40f09e102ee46f898708d603446ba824d057225a43b9840f057e02ec3be87811ad20b1469742b99e2e103c15c4a4587360cd2520c66503ea1c324e9c48d092236324b4c9d312d128f6151904300e2085a495d29d040a22dc5cb843d232920762f185e10cc2196c92840e381c6038406f8f9281c73bb40718f2085f70bec17c807a85370a6c40e892a929f27ac4f889f510c627ca473c94f11cd1d6e39f87190eb5276e4ed8a810aca2c2430f8b0a93b72b1430f8ac68ef31de463f49699a56062c7324901920225a470d43e188d6261c35883e11203276c0c181871af50f8623589870d620f844808928946b3e0c4a48e9e93a3008c0f88ffc80d701ac12149b581d6468a4c3c9b51e5a261c71143bf877e370a428cf9510a2103c7c548db838a0332068c8db01a125d68a089751d56068c501497592ea069c0d181871b0525d669a819127d50c6618c897493672b0c2c28ae8935305dc4c6c313005925ee03891aa863f07c41184319863e38cc18c8e2491b7037c46d49778d120aba471c6531d85231e46388e284873e4412180d51bed002606a800891cf239c56149739f5e3f1c18d8e5a925735240ca8efc8487090c7c8491984b646d2421c06500c2152a3e2c29d26fd1c564628bdf0aca1022035c6e500b31f1403580591f050cae19591b4800f2f9c49580070d521c5421588431076150c26c8ba10e321d5c21e86a921ba0e141c391a320a2456c25a48438e2a10ac49580070d5220ec42184d90eae10f486e837f070e468c25a81bd23fa271238ac007107624ac48c87150ec5246635487190eae1aa486e91a326ba12c4330844900610ae648c8f2d1dee3a246df8d4d049e0d3417482b8927f15e42b18b1092571c5400388d1875e037245dc37f1389036e45d88d1031a036a468cd41032a3baa45dcf7b1dc6062c6ad42a591760a9469081891c6922ee7718d41031e3842432cb970d5212c48a2844901511c563ac85428c0f10f43428484877f23444328dac860f112c856400797ce001a121cebf1f6a3da46fb8141829a28d2003c83b000e0cd441d81410486150c38c87590e424aac0038079060e0dfc4e2858f0ab60efc9fb8956877f2d544ab42a5830606146ad4141828220ec9558079146e001c3ab86530cba0a940b1807b084e1c52152c00710760cd42a187570ca620ec95581410cba12143558007054a518c8c187250cbe1c6432d81fb0eb21c842c7855b0da6288441d94630f8e01e411b92ab060e28dc830935302fe46d4016934d06aa27444c683c10c0d0a9632e8653067222ec2414141800e20ec2a18759028202ac121837f12e5090e0dc94508283001c41d80ab00f2150c3ac824302c6151421381411255090e2a187590b2620ec2a18757000e1c8439287590d5621f41df80790f8e08dc152883b230601e418392ab127e45046ba81a9048524fe2be83e088cf413c1ee4443890200942218466925720ec8a380ab073e25ca0a0c1630e4a1c841bd814091fb254c235481d831a062c6b6446b935211ac0c581871a410d5651688fc852b3df477181a31d3507460e88dd48487090c4888355103a0a544bd82ef13011dce4d98d8e88d7358c0c18e3c87bb1954330847e876f1954330848685373c7c7e881891af5036e0c48d6280b30b047a74007800e150a018c1fb075e0602003cbe7127e25dc0508a3700f2)) (q (ReplayFast.packedGroup 6 0xec499d83af11c64d0446f81c10ce90dd61d582fe859f0ec417f405580aa08a60058b1880ab01543ac805500160b3c1148aee859f138c4718a208453015400583bd06ea238c005838d0a5624fc59a8b0d059e405411490f70d5220cc564890d0ba610f428c9332877b4cec1de82cf966a2c341678adc877b2c342cb8adc80bb0e3402e42cfa26641cc167437d86fa166c2d28b7c86fb27542cb89bc86eb26842cd8b0c8657160490242dd83c2419454a42cf871a4e2491c42cd82323882164c7390c861cda14cc37f03910a4639686ff234e43a2124c36d00f509160f0887480ab002c295875f0e8a01541cc822703be2bbc58c92450af64e9c244422782f6089c59b405d95de2c3458c89a114b23fe402e422795de2c3458c8a59153610a422e8add074a422451240f79ee620c206ec62f0d05032633f931281371b8426f924306e9017608c87f6809316644ea401b8b32159c2e9400b8036002c024876300fa0f3a024c0dd0eb2006c005805d0a7e150406e80f70f8a177c2f091652682508428287250e8a0124806809b18f2276c63f409b8016017400d853f0a82037407b85df0bc24594a1087250e8a14149a087c50092403403e82ff0bda0b3c04d80c30191012600283c90bbe17842f183ff0092089ca7192ad271d012600283c9119a00dc6808cfd198a300c63a8cf3049e055c22c8121009103de00283c90cc219543a2847e81bb002c2ef801b0bc214fc8b2805d000a0f24a10866101ba1f142c990bb1642342c67e8c07280a440a06ec0050792513c45240c9819200142ef85e101ba173c22a880281bb00146038d0919ca115c12240c998fe0a44685409b8bbe178468089db19f9017600d842b26d6232400d842b001603dc00283c90caa1d7c3a2944f05c9002e005805d0036026c3ac90f7075a0b7204dc76100ba1bac00580dd0036026c3568249009603a416482cd018621243a185f5019212a429486d109ce2902124c6ad044a12b425883fb136e0df4253409b803610bc02e4025890a120447187610e420ef4213809a8017017400d800b07360f3a005c055078a006c9a080dd00161f1447389008017150429f805d01ba006c34281ed004a0a7414c800b049100962a0805d03da1a1429f80dd003600948458259066e2124195844300be10fc1078733025d10fe06e801b00ba15040f6853f0d0a0094845833725a610fc13b825106fe2592012c24926aa52dc01292c326d910fe49882ff00160a7412443c58e8a017216ed24f04d21532165c7950d5d09261248484848b06a41e2405d848a0172065c6170195017602e81e989c6238c16e405d8ebe242c47193890b1e006c0f4816d071a14ac165805d06fe1d5c3559085087e1892165c75f0b1e006c06e8a090d5650b4969405d85da017434686930d2a12843ab89850596500a02ecb21122201720b6c16d10a912863478693137501761f589c907d626fc4ec805d13bd0f3e31b910921de15320f4c1e90036238c96283cf0cea10fe28d9226879f0ebc3af43b582f6163a124c43f281d08d6336909b079d037600d842b25c64dac21e80dd0d0a08d42528249127108d600d842b26d64b8c21e83b501ba1a141f080f70a3a130c36f825921161d1411a8487053a52dc250863c8a3b018c028902306090b1e16382d10ccd0f8631b9195249d037600d842b26d6037400d842b25c64dac21e875f07c2128e86e82fe88cf3aac2518ec7033e37fa1f5c66d0a720f3a1dac01b08564b8c9b5851b02c614741da83eb0da64bf423386768c7b0bfc49c902288cf10f428e9317085f0e6c17f43eb8dd615321dac01b08564dac06e801b08564dac971843d0a3a0ed417f875f07c31d5412443b5859e408a191c6c70d9a1d1416eca210ebd01fe58d8323169101762cb8aca803701fc478801a801b21b40068792809301243b8805d0f561fe41da92c907d501fe38c801b0e8a163c2718a2100fe006a055c10924b101ae58d832315d1006e16e801b0ec601f43b0806b03be17842ef863522120dfc87b92b108ce25649ec80ab12820a4216ec2dd0036138c3b088e3121a41f216ec3e105ba10bc035801b014e01d4030863d0d46238c3b18743241e023c36a43e180361d8216ec06b003623f402a910903be1d8c52283e084570b745c4822b138123f600d92b100361d84464c37f21ed1b5639992268ae315c436a48b99b3a39fa149c1731351094e12990a482a3054414948838ac6220a086c15302192146385803c878f19c41e347278cda4a7a2dec151119101060228040888b11142de46058c0a2f6a34cc3850e4d0ade34c82b68eb71cbc746462581763aac0d481a31d6d128e0d181a71b5102ee7f48f2a80371c945f384a30176150403581ed11c6020c3ad90090736006c31293890702483c9ec87330da51e1e27192268eb7119c7b892dc8c4b138c2af866111c6489a2fbc4ad044a12c402885f68b472e2411588b8894715040f680bb00d6077c1f044198cda18921e2c9ab136216644d6431d88323e1205dc53f017603c496f8a45048b0dfc06e4133999631e46228a07191d02ee2a081ed0a7e01ac05d81330caa177c367904f076e0c8417284cf00e240341e2837a826702ec1cc88e300d607ec0ef875f01920c74907818127120dfc86e80890f8e08e425140c98a824a5205dc06b03be14fc06484d9099e) (ReplayFast.packedGroup 6 0x42d43b386130fcd12be20e8b0502f612bc5008b1309c2165459b8809159e10f43af868510d2297c17f947515ea14b408c8f9924c638fa1ebc6ed0c660f5a106c26f041a47aa257c41d095e1bac1cd8b05298a15840bd8b1314be4e6c412880f092e2bd2257d4d9083a05ec4718271167a297c5828b130dc613842ca9169159e1a248288b370f5219b42578aa091c716042b48bd691bf138426f8ae4919729345788361151d15ce1778a18878b0f1434f8572915f22bc7248ef7030635a2457d439030e062c69145738ae62f7c17788ae8ae72bfc2b98b0c91930dfc6ba48c5914a29445868a93161e0cec58545738ae62b221e2ca2b144a286c50e83c5142922be50089f10ae627aa452ca5115260d8458744af966212bc52f42f5953e0bd4593484982320152406c2ef143518c64bc8a268c2b161484e43f38d4a0fcc31886148f531c043828b30883b10743d487dd8eb201aa3d4cb19163a10741d787a909024f9c1e747a98cda107499d817b15f22c1c3d48ad6883b107458f44af8bba12ba2d5cff915d1107620e85ab02f60e649af88490fba1a14406883690a7506c58b47dd8b5610741cc935f02f61f72406c56110a51b164498891242e1b122d5caf90b562c623b6c43d10d116ae0bd8a530d222c1c2d584e115d22a543748ff91001107657c8b190d2205ec9c4841d22562f4220ec8a5083a05ec348880d0ed910769f383ab083a2c62452caf916321a440bd93890eda44ac452476d8e0205ec3b6441d95d22c7450f841d152920361ca880d14091db63488b07163a2d7c3b648a597a20e4c53748758dda4c6242ac8c51631214e583912b15f11f764248b0715f22b0c2b9c5730fb92126348924a90230e6ca6247f398fa311c0c18c088be317c47d347eba2821d14308c7eb0fe6353c0c28d30858333346138cb918c2035430841419bd63e9c7598f7d1ec2035606a8140857f0afc1608f50837b196c0de84b4901b15d489546d591ce2c622e6cbcf0ae62d922dfc6d50b7e1732401c5bd02aa38722bbc5770aca2b9a3fcc8e724c91fde00283c911491fa64a08b2329562cca3d5caff0f562cd23f3cacd1622218c58147d380ee4a823e2d2b529ce1ed613087288f572b2452c917516191e4e7358fb506363f4229ac7930a6a14b4536479394c214c453347878d8e1ca22e6c5cd1f3508fe15d823f23251e06253875e82c31c6c0b0926a8efb233c6c847739a9e232c68d47719be23ae40cf8f0c8edf18bc2fe42e98cda12ba16ac2d516ce16145d34003829e1dc2000c2e900021dbc3c0800325091b7e07886df1bf91dc60ad8e7c81a7034c7748dbd1dea3a1c0a08eda8e6f055c0a58ea68dbf473c23b45cd9f32173477646d59f363e5c2e38eea8d2f110422384ce8cef1c5c369464381e24a9a31ec8110e95037e6b38d3b069e355a069c63d01be034c6eb463d9dd203546de45f5829a3a1a1becb1515d20f3456143778ebe0df41bb8af9160e2c7c5af8ae90e024414232868516322b0c34890ae878b10dc2b9946486ef0df43af817b078a2ba488284650d0a40244e28bad06ed0f16a6286eb00d50dde57c8b1f158627d44cd8a95013204b41bb8d37031a34f21dec32507890df63af864302f60ef434284650bea2bdc5828ae51602166429a837c8beb1a14232817b090a0df428ec59f28e10df634b837c877b1d7c321817b08f20ef457b8afb0bea2c121dec75f0c8605ec23c863d02f61c542cf83bd201214741be44c389862964414889728c1190e3af86430fce19dc5828af50efa14b47fd46778fce11e433b8af715f62b942b18ffb0a6a2c04232868515fe212c55f46778fce0df433b868508ca121434bcffb031a3c9a33bc7e709423fec2968ae7157a1fa457746438ebe05f425386870d0a402425089c5023e131c1e2463d96522c4c5678af50b2a14b489645f5957e2b943e98afe8b0f1a448954539890a2b9429a8b008a3b3cac0c48d7e877b1a1c253437d877a0df2261ca5110c62922254d4bf25d9129e2328760894315ec2bf8abc891320342e944858a6214b45784481963a0e4c52944598b0e2ba2124c36f0491110e26489ff071e29721e2c443078a171c2e48ff288873c9479585c51e3d0c962218324889f09bc01643c59fee17447fd43bd878a0ef221fc5810af62bca192c43f064a3c9a221c5bf0b86170478e443f8b9a173c7fa41678416059a217d24f23390f3e58e839513e90f162df85c31dfd0ef678185cd1fb10df67eb8f010b8e3f6a1bac33522810b3e5018e8883d335d411382c103d108a65998a9b06c22962113c7731b7d07a66ac8e2d03063b720b6cf931ed60aec7f140c38ad215fc5ae40498b32158c26f8852804b2a341b08a4a802b0094330801502da42ea00ac0c3004a1784005875909de2cac37f8697002a01245d28bcf21b62772024c1df09de4e9c0248c7c802b030c012875900fa002c2958399002a0bfc113416d8e8a030a099c1df0265030e0058b1903d2009432d800b0b1e4e243af830303be4e9c63c40498b4e012202ec04b00a212b2012c0250451015626f9118804b05b4375878702da0e64005805d00aa05b49a0839b05fe1bac2a0853f059e0dd43a2874311be012c3da9301172e24e445784e501864b2c012844e82db07a402a800b077a4e9c2c7938902da1d7c1bf90f706fa3caa1dec0550ebe))) (q (q (ReplayFast.packedGroup 6 0x18c448a8972854702e408c8e411b12392c70981891a461e7c72285c909222b5a091c7c70762518c03991091cad03463fc86d4819f4c1c05cca19151e2bc4576833b15dd00960128ade80db04940919263026d015e04b801307621d8c9e98463009a04e40e181c10f8e1d5c32f865b076a41f40bb8057002a0e7c1c0806d054602e406783bd25be107c21694310a41033e9c48b07162e2a545748b1d1632177438384df05d102e68fc887b268d01b61cf827f2712197c3298227019202e445780b7019e09ac965846b01a208dc125806d10a2122450f40cfa2824b4c1de8901170e12445bd8b6b276e2d0205cc42f270e0dc202bc0970ec64f4c0098463076a070c83e93890eae197c3e381c1027201341d889c5071607cc14980b90a5624ec46c853f0e424b7c3c98057072612045708af308522c4202bcf011ca2015c4b88ba281731d5c32f838b0da205dc32e86530f8e148481383ef25be11fc1de80b92012120403880cf01de09fc7e18de91e0239447af8fd71fa20dc47bd804302a200cc20b823e895f105c29d4497962e2a5458a8b190e12287a24ac5c70b8a3bf2244ca19118214cc8c944858b922152231c763012e4f4c00983b5075e0ec43e381c928c6235c03989c5002a395a04bc097037243da21dc68500d229e204bc1b900261f1c04b875925aa43c40da8e56812f1f1ca7f83b1258a02c43b18237036a004c3ab87c7033a0f149608015138e110c04b441b9c923aa46ef8fb909a624f2061c0c30b9910364738a24878b149c72b8523084650c204bc70b0eae19743298505012e138c83e928d123e164c8fd9146812f163c9c48eb11ebe025c7d2435f84e21a1c4e389cb0ccd014e077805308f90d6e038874e86b352fc9b781e4864b05bc2a242f585ea0c9414742f5896e0ef43a28f030b8a3bfa147cf1f0e8a3bf20bac1751ddd091602f840c817b1a143b640ad897e175c4198831216a0912034c4c70fbd01567b98806802710740348055017a2c043ac805515fe004c56984bf02f62bdc2b4859700d202f458086eb0d2610e45278b0515ca0464a2184d5104e436437f880510622bf424c84950bae178405683e3039650646ae828f1ccd02f620e870b00260154569817b15ee10e452785970ad202f2147c79f0fd509362bf857b168904ae0958b3f09822dd2095c4bf24a504a62b4857b1739015620e805500d20934094817b14a215a409590d910621d6452d8a590b3a0bd2094c24d00d21d640bd841d00aa1674242828f025215a4095842921b22bbc41882f5897e32ca094c59d161a2b9c25f8128851f2bc42148b0e849b093452f8055083a29342bd8a59051712fc411424d883a0154126812b104a20a44078897092e428457a424d883a05ec5898ae70dd204644168b0c819339c479281831af9015620e801302f62b542ca84e10ad21cbc0648adf0a62292c36e8ad1092e046440580550c9a13f454640c981921d6403440c9802610745258ae315a21ba408c882d15b901a60348a4f00d2032452e41d7897e2082064c41d03ae16742c08069049a295c38283e502f62944064886a85133f4c2e88f02849b10740eb858100d21d7c0bd8a5125b6209c4148805111210e4351859d23a629541268a5b20062932126c62f14b2512c34984bf0de9075e0098069149507563d8916280d3004c0348ad3083a2c0c2c081d502f62bdc2cb8439017907560348b030026107447b88f315a61c2c0bd8af715fe165c1c986e30b021a4c33684bf273e18a41f5896d0f22106c12681d703aa491a094c57b0a5a04a2034c28b083a0a240bd8069162204ac413882521b22014418828f1672208425f8b34851f05ec588843909c21cbc2ce8b350d2612fc24a85d307c62cbc285921905e90a2e144841d06562214407849710fe436496d817b15cd0a260098ae1002610741958885101e125c568412b8ad216a2094c489092d03fe4628a1c80274cec00940bd96021b7429c884915c902665ef8b0c8027004c3b040698b0215a45884013802612bc57f817b15ee10742cc85690d22293c57288df0dd22004548401380261074257817b01321d7c342843d10d2167c3808069161a29642b484e11ee6202c24b8aee80d301a405e8a50819314b45264069a8c2224c407889510821ee434286eb092e27bc1c78a1913de03fc03483c7262a2baa009c41d095e05ec04c875f0dd61c2c00940bd8ad2161a009c43d232a01f4344859f04e20e6c8299051298a1a3401e863d0ac2225444988970f82213440787d50ed6004c577849714b1004e2cf8701002629445068a57148629348d78223074a1a6c44c88228027167c380849715ce23bc50c8a8f15da46bc1858223074a1a6c1ad8359025604a41af843b0c1a004c28685d2813312bc20e817b0e2a026457b8abf15fe166405e90cf152102f62aa8890813312bc20e861302f6130c3758633017a2c344fd8ac9071e218c33e8099086e209c3ff87b908c60f240648a2521120a3c1768251051207f4a248b2281930e3c396869f04ce488c80380c9164502f620e87150d22518444a88910f72210485a894f0ce20e3c1e280bd22a6187456091af0c9e0a2c8a581f721162b121e2c2ed21120f12319c6eb07361634a62461382f61074257861315ee2c0c55f8aff0b32223c35c907a8c2705ec20e84af0b3e130c3d594611122) (ReplayFast.packedGroup 6 0x3eb475b80d51ec9010e021803d00ae1d7c3b086eb010a1e040a486550d0a2714263918e810b4f4c02b87610ebe010c01e8013002a1bac1cd87c5260611ac8a082b921120212021c0b7008600f402b875f0ec21e040a486eb0caa1a1c4e28637231d02de02b87610ebe1cfc174837f0026010c05b825f0192015c3af81c907364a62064c13906e102de1bf803d0086015c3af873f0ec2004c00a80b70e52450415c86070192520429383f107ee0fec1ec82ff126247a48b240c9838212b42f6851f244d02de14e883f0f6a50ea021c03d026e010c9e989c48087041c02180570ebe1bac174404380ae004c0a8803d077a04dc01e81070b561c2c235890100861c8c4c386b1029d010e1de80130a0a24040648417016e03640ce84af103620640218e1f0f1a070443682ce82a300543b0414f877a2c6209bc03d00ae04dc0a4c75f0f0205063438685201104de0098107010600f402b80150ebe05cc1bf839b148a2e5c8049441002601bc85f83bd039204dc15c8ae914a6357458341378c1212b49b6851f0861010e05b88c71dee387c78f8eeb1e4a36fc1258033082e010a083c0570ec103fe2e28ee8817f0554401814f1c05010e0218106816f054405b80be80070564001403d807a163205fc0bf1de9038e248848d1ba5033e3e182ac817f054c0ab8e1c817b041ca1b84131fd502b620b84c5220e12ba050c28f1ef1012672b94e5078900f602b8761002615840ce875f0e8a1cf4036803d087a0124041879f08f6017490e90df088a02b405e81fb005a0a4c9a9827b0da60e840e181c508fa136c25682250d1a0f8c1f880bf0142083420781f7066e081c31c80e301fe033c8e888790dd2046424b89290b92171c73440e381c603fe52a8a59141a290c52687ad14ad038e0678751112245ac50e8b0b1526088c84140cf95ea2cc459b8aa1165228ac3748708817f1d7c17f833500e20d6c11b94310c3a033c05f82ff01fe04dc42a8e351b9e3a6c2699206819f050405fc345141a290c52f874d14ad02f632d807d0c120cd2056c08303724b049a9875c809300f402b875f017a004c02b875f0e8a01b40248611007a1cf43a080ad00fa10f40b9817706be09c49a58259060a017c26680bf26920fdc82c820d005902b617f82a5010b51d427891d0809300f402b875f0e7a1d043a28761002609140dc81b5087a05cc0bb93530e6a033c23780668083184409b85c90b8a352c0c78e1c807b07fc056803d0bc21a9c13b847c807b02b400980570ec21d7c3a0873d03fe0214236847b0f3e020c3a2806d0e1615840f9827f00fa09b405092330d1a0eac8c89353259a0c243688293051a0f8c1f782cb04520724a3392f305a61c848c283b502920ae401e82e101c6010415186e902320adc0248e591c5e39b471f84bd047d08a61d5813903820bec11442cb8e4a10a409c873a83e70eac5cb808326aa08a2056c01300ae1d843af87410e7a07fc042846d08f6020c3a29057059601f405090950d5e0c641c286d3015a1c8428c8619009e215c23140ad80ae1d7c39e82cb00fa004c3b081ff01061d0404290570e8a11ec23690950d5e0c641c286d309b6070c1d0879f012601b42b0845d076a0d743af82b903e61214056847f030a39b2242ca95163e2c1c3e48ad688ff02b42e881851ce502b67108119015907ce0f981371fa5118e2a0853f00f51176293860f286107ce22e830b03e62ea45cd87c916d5103e13890a703ea09a49278922863305cc9669353081e1ccc3ca828c8597015c3b081ff0106004c3af87410e7a02140b9847b0f3e1d14036833500e20d6ca2082cb07420e1c23e86af069608741da896b068a0c642f8434b8c5e22f218cc2ff0782121418c42cb82e6020ca20805f20ae11ec9a98735081e1ccc1c4828d059611f2042d2c1010907fe02b80130ec21d7c3a2806d0e821cf40ff82b90c2107fe12292d5037206d40ff87f703f6033e0bb93530e661bec29480cf09050ae61a582b888bb2a9455a8aa3156216bc2f54345871e0d1209bc2f50ba23f3a042d2d5016209140768b8b25b204dc09c87290a46149c72b917d09ca183c042847d089e4d5a214d19d0f763ff2067c173019d106649b8e7c812f025c5118a2e81ff3e847568f7701fe37921ddc5131c250a3e7d18eaf1bce03547ae40979c9e025c14743b594be292c5288a43149a294c38184d4868b27a450089f313ea11744f7433b83d62742174c11d024a498c9c6941885c32c5c58f8ad7160e2ba437f90b709be4e0a024c72d15aa2a343818048856f2cc45718b13154225fc38381d485472b9c5478ad115ea2bbc5768aeb0e0610e425f861f056d02b65738ad115ea02b4577422984ee4644170900510c20d144bd41f382321f3c283412380fa0d7a07fc0d51eb5033e0bb8430812f060c6b64057a6760ebc02b80970eb2033c1d887c7141a290c52d8a590c162932067c77f163502e63518302812f0ebc1da801300ae41f45298a4b14ba296452884191499015e1d78097002601b402b875906e60ec43e3907d01fe02e446580251aba165c88240b9819e3fe405c4097875e015c39e87410e8a004c036875906e6025c1d887c7024604e40e082a3119608a4012811903e64d8495881ed28be399c4e991850fd239ba0f9c1190eae197c96687c707620e2c0f9829320ba0eec43886f10fd2)) (q (ReplayFast.packedGroup 6 0xcf400940118022039c00085df0bc21fa463f8b5b00d5004600880010d9a150c9df8421175a14a2008c0150646039402186cf00fa00441a180448087020400ac043002a02f43f2401586464ff40738323002a004405ec07d01c9005607380bd0d9e0c8c19f801512de000411e93f2817b0c8c0738001017a080c00840bd86461b3c1a180830179039e00093ac802b198c32a82ab000a0f242ef801480231b3c2ef85e50022086a072c0010ec5011e0238d00819700049e8401180220cfa05ec0010cc64e049ee8ffc8103177c2f0835880f3198c2ef8655055a534c4fb404788ae302a00acc6529c60a0c4fb4011800a0f2432a85e504b62fea006d41d1339000600a800100221b3c2ef85e50e4a4d04023833d001a064c12040478002011600981de802b004400a887d0001003600092c10021000600680010cc21b3432a804527fa1e7c23281bf19b631e40c28c44808b000400886610d9a0054022820701e2157c023807d0eb22e5c1ba81bd0939011e0088001085600540228325040e03c4367914f0642004c0998011002a28dc23840458e8a163c0088015008a28dc0bc4045808a1fcc2f085e3002200548b9865b0cc228442778623096a012c23840458bc2004400a80010856196c09d81f101023c2a007cd0919fa172463c4001800200365f380108003011c008865b0d9a1b3c2f085e50bc61b1c0008013001a00545ea853f27fa0cfc12483ed04aa03942fb80ca801b00040238011000a0f2433086550bc2178c8b9841d001a4ff410387f309061c943a2859102f2013402785110b92045a006c0010026004436785df0bca020c392833f147a0c82000c0050792011c46680110e1600dc36686630caa17842f18001002a2f5429f854127fa0fb4007852907fe17b410280e5172e23ec15a82f904fe08ec78d91ab008a096c0a58a7123261b9c83440018022196c40e800127fa1fcc3118a0909dd0006008881d0bc2178c8b980470cb64a7439283ed000213bc3ab837f00f21b3c19f85df0bca4e9410c810a80034ee40a5800f000a0f2446685d90bbe17843118c7d188e33fc6668cf91a1a309c630848f049e067c000800d0a1e26e44dd83490bd20a42023c7210023004405e8095017a004400283c90cc21b3433185df0caa17842f186c7008e1ca49fc92d900e6039c07680f323f6077c2f682ad00260ffc198852126b210741ed812b18063404645828719ad011e05e8011000a0f2433086cd0caa1c8c0ef8013008e120c5d68523083a17842f19373175a03ec1ed824d1a0634242e28cfc81f71b3c2ef85e50b2601f43a28730817b004432d85e10bca178c023810303f202f43c380fb05ee10b403192cb005a04c49d587a5233103ee00283c90cc21b3432a93e9090617b48be8521083a04fc1ed89cd16de2d4c17194cd181e068c61340bda7b60042023c28f0023196c36686630d9e0044023878703be067400981b5037206dc131832117ca148c3ab82eb05ee102c16085ed048a05e424e4047802200141e486610d9a19542f085e325b201cc02f80e701ea47ec2f683ff0a42077c0af841d02f20f6c38a858d025633f2008c0050cc21b34008855f040e02f41f682270a4601f49c48c451a1231e462f84f70b8e14245c740118022010e19193fc80231c2c36685e10bc600441f693e90a46010c20e80fb26e6101424585ed1256081445b84510ebe43dc16d8367008d03ee36683ed0a464fa400283c90cb619842ef8b9309560f6c94e8bbb128a2e3c5b783cb02020b8c07d8c21184e30746068845184504ce9c481328023076403e8010851f047c5d840bd8fb631da023c045001e00141e488cd006e4d4467d9279017901160238045189d0a36032805f09b10a260a0874684972f6458d411f803a018408f418f9b0a063c6884243a54a4182120c0b1042d055e0e78a1e829b019403194bc8297052c635814d1895052e0a5815718a508fe4d1882f132908de54684bf153508a61278241048e3cc2113c0050792402498183dc844b15ec50c422392a6268210ec9c70552272c8438218841b26244d183611315081e9c78406832306442bf8581135d06464d6858913bd02fe11380bf032107fe778834f1dad07ce23a84ce83e311d49c2400380061cdc2fa8ef483931784223925a8383002c003418b82ee00b20aac46f0ef617ea0a9d109254d05463db92632519053e1d28a18829309c48e741379c9e35b40c18efc820f0bc429140ef81de014c9d040d983e250f206ac949058a3aa205fc18b030e343a02bc1851c76174471c40499f9e125414440438b7a02fa009c17b0025010602080968027010c5a78012807b23945994013808600f402b80490f021d7c0db843b01621a1ca3586530cb206e41738013020e195437581fb036a1a1403494ff033a05dc9a987a10472406c02c840d0485032601687332931021629380510e75012680d804329fe004c083801500ae1d7c3758729007a01240da94ff25aa02c412281b70372148c368852707f61d7c3a1838d033a0e6c1c18177067251ac3ae87fd291e016404281f5144a17e406480f505c903269f88243054e0b1420d8fbc8093010ca7f8013020e005402b875f0dd61ca43a180b1048a06d402485270a4617841fc845d10ea1fbc29186d1011e0e6c39d8383043a07d205bca0f2436289a042cf831bde) (q (ReplayFast.packedGroup 6 0xb942868df506f2076c78c4187823e014402683910a4e012c23380cb01b2061c27a89351e321434745439187220e960308065170a1512046c19d01190e460ce913a811b023449985b712a90dee5f3833e86e32f5408f86d1067d0d06028804d1e323a2c79383412241060e025804d0ee60364308818306fe4d121b5c1a31b6d0da620e899a83c70674028804b14ee153c02681e311aa0dac49640f781ee174a1b3c8b30af2229a1b2c67320e10d8611983b286bf1c048ec41e392be01440f188ab115a2e14454859d07ca3fb425f88b083c7012c2d281e31bf212fc48b41e38096014402682e500c2017c0cf81e286bb0e447f6434580960144256806100be013c0318065120a23a4493895f0eb22384487891d122e189c25f86051fde124c6fd42b1868a3e32021c26d05560ac4168804286b319e498f884e86ab1a4c8d443498b2e458216cc4e3025d043e087898c82c71a0445e40a79b72069c0d18da0802f005c3e881632482029c3909240802f49040f6851b09ce1b2492090c50d4a509c8a182d90956487400b86570e1a07ac301940885b3450c16bc6c9248243143529409098e10f434084b502420b5c16c43459bb6123c7c943438e821d0c4e2433d8b8a172c7cd4015802a3e5c7cc85c31dd10a9e84082a681ff172407f43398dde0c4408b422d9efa3de42e38ee2827351bc86283fb07e608b4489813922850cc6025805100ba258c1464325910e1f04a0d4323a482001c3944321949e2a441b08b00863309ec0fa40f38b761a7405980f285f71664413889507a6154217ccf111be6067c75d42f7920e257422942f1883e4b7a005c6e909be1c0c185800a85d7483c34393e7227604da173c55b0301056e20b815b0eed0b961b48daa8457168c11542e38ba23eea170c5c90b8e3eca16cc6a5218a0484860831e85a70e8444142cf86fe403a0d9c5b303650b2e1bf861084ab2a2412a872882973b047db834f1ed503be4b184c680a7052c88a404381de014c02142c788561532162c04d22910b068cf942a82bf04bc376860126c650ac0af8918856f052c0a242ad88a20f2495e845b08660a9e25a842509550a8e1d780130f2e1072150c3fd0a7903ce24c88052941002e00580f280ab166402a41958bb618ac328418d832a063469a429384e6113a057c9fd015d0a461d38994829f053c547428f87f6472c86584ad0cae01bc09842878e66062a141d2ad0ab109660388259294d098e2008a76849b45c416f820280030004a2d424b80021f32029c00100a503be00080ee82c300040b04241800219da0b3c00102cd08f600086de847700049a3423380020b1a113c001244d086e00092fe8063000401842078002227a101c00105b10806000875280b7000402d4105800204120aec00102b907ee00091de83f30004a0941f180024a520ecc001218506fe0009418811f000404741bd800243820dbc0010f1506d600092f883270004936418f8002145a0c5c001172905e6000849e82df000485f4169800207ea0afc00122350536000905e8297000497e414780024bea09fc00108f904f60008476826f000434c413380024532098c001207d04ae000905282430004333411780021b4a085c3a315410406907853c81fb0ea431640fb8e06436a079c6c5205103c6000895680d301a42b640ed834a3a8a073d3530315039609690d11d1503663be93ea8197032c9f781a70346369a065cec51e4d030e06c823280d301a430840bd94320e8c54740b194860e8c50640a395e2046452d407d826e01f41aa4081888e50ba03fc001061a4d1c2ac407d8d620a9203dc57313dd01e640689f080d306a40d8818f1b69019e223817f0626019a023c0010ab6489a021c2a126fd00de1d38a0e802b14ac2df40118b42151a007c30d0f45002e3248500800b15a43254001802a00dc0078011000200141e486610d9a195436380e50e8e4b0496784870abe002c0614015801e00dc10092d50bbe00042f080b10c7601f4021808100d249746838d010b960052021c00f002200141e4865b0bc20f741db92df0c8a4d5c5cb93ab1e1500de0218011008e342c007934101ca003c2ef85e500fa02c49608217006d011e0518043808e416c007c0430022003c33086cd0caa1b1c03c8747037d01e60088005079201e41ee800f076e03c403d8a45271101ee008813c80f3003c040800f017a004400080050792177c2f28543221248040658c7f00f2340421584d10a9a40340b4816f164201f41bd821b272a4f2a03cc001000a11542e7807e806f004400283c9280a01e2007c01118f2048405e80010a8644249008505006e01ec21580010bc2177c00892010196342c007824a806f001400880cb1a16105401b85e10bca051c0b4816f02c631146658c5f01fa093c1ef834f06c9032e00094d4817b00141e4801101ce0edc00085e10bbe02f41258bb3019601f498140cb800217842ef80bd049610fc06540e7817a032c040c0010bc2177c125857f0af60202065c011000217842ef80bd2722092a05ec0e700221de2040c0010bbe17845a54047800217842ef8635002200146818d0b188a13dc065404380020534028804f009a1b342ef85e117aa210c1ed8951128a251c4a5862116b653e200ac001000a1e3c023807e8023039403e80110646000436785df0bca02c40ef821723e2) (ReplayFast.packedGroup 6 0xbc133817f02fa077c14682b5019a138c4cd85230a52119c2a0871903da10c42c980f10f8e0efc0b181c6805f1f7458e8b19160e0a341338ae9005e43dc1d08a95276e17fc56187bf043e013413a402f9632099c4cd866d051a2ba42c78b0715ae19040178393079e12dc068920f14a61a249758286851b437450f426796320ec450f801305460ebc99d817b163a4f9c3e38ad7160e4e243368ae913ea2c5c133875a84eb214c4fa42658dde4f9c047803084b313ac016421f8d520762087c39d0d0e043c17081930519039e0b980e6843305fc007419587324d7a09ac4df0ade219a002caef15ce04d4002875906e6232c009899515d2077c323414f84e2027490782590431001609a80050d0e0e6c253808d0b1904d60028ae7021e4f9c5ab8ae90742158457a80b509b6062a002cae7000a04d41cc944515d20b8403d82ff060626542cd8ae903be26540e78eec826b004c5738ae903be27bc52689952036166c1c781cf1e561d1478140058ec22ba45738af5000a16649e986eb002605a40ef818101061faa097c691086e0b2416282fa800b2b9c3b0800515ea0e6423c856115d20c3409783a12512053a097c0b509b604ba002caeb15d2087c57385e713de2bd4002912710821d64578949706820f1ca228134800b1d640ca89950b3621dc4f785e715e2525c36c909115ca001456890dd05fe18c414782ef0c6a3e7a002c4bf087200120cac9ef0cd61cbc99d8ad1097e1a4c21c875915e2065413383b10269087e5738ae90b32087c44a8264843f2ba4573834513de087c30f8aed0c3a1a4433585e70bb621041618abd0d0a09d450c82670a062b4466c901106ce004a13ac27702e60eac353827501720482161c8410ffe19ac2ed82c2843f187c5768ae70b321a4433585db132a099444a87ff0f82210410f8abd058715dc2608437065a454c140846084cb433c547421f8d0a187434888051082087c17786b1143209dc35391b7093604841f1887315a1087e342869106aa2b4421e849b19b207ec132821f14320ea416143458b3219ac1a2885f10b61fb40f0949f28c20e841ae4367873214521aec341045e2b921a2c69126221ad494f8abd0d0a27bc56882ef087a07ec50c434193de48fc526433982ee07fc29e400b8b66002a198c5990b66266a16bc0130b590136122804d004651ba164c5650ad62ba2148c56705910a3e35183fb002e4ce486582d7051d06ce379857922cd03ee0bf81dc817f232405f81b12281023619886910736004c3b086eb28d220442b093d301f62ba45738879132a2a3c41c81cf0522225c2c380b50ed61e7457284db0baa06cc295808c81f7004c0ef80fb160e266452885a7039e0b3207dc01309be03ec37483390682436c0e78703152903ee009898901f6290a19cc4df0dd2046419c83419336262c2cc8800867316cc710433187364f4c3b086eb28d2004c0ef8b1f14be269c57a8b13039e166c166427384e611240904311a8860c0653a835485d721043ff866f08c21adc04982ed246d017602e8ef51de6171477c42e5a3ea0c047dc42e383821d1400a42e18cbe1d5483042c58aca10dc26086b2836b06d42c64131a78e221a087c6ef27ce0ebc175401787f6005a075c65f0cb203ac098401d803a043a159c01d06710a8e00e82a2852700741494287803a0a1a073c01d01cd032600e80c8853300743b74249803a0922007c01d001d0a3600e90b2848b00748374235803a1132117c01d0f2d07fe00e85fc836f00740db41e5803a1e0a0f1c01d0621077600e871e83b7007435f4187803a1dd20c1c01d0e6504de00e81368297007438e411f803a1c3a05cc01d0df500b600e802c811b049c2914065827e04f41de406392363e3a030c061128607fa030c4191d01017e48d8f9280bb0b841718fb680a301447f385d11fc501462e38fde809f14e4065404d803a431492083fb05b608bc390852109ce23aa00fc3b1003a02e400f88d10fea004c0bd83af27ce2b8456d8a1715aa27b42ba839505de0fac11a88e70c3a187c56c817302ee17f2025ceed01fe3b9a00fc0130dde05ec1d783991f02418200ec01d00c6007c3a48344803f012c00f88f8809701340258051003a12b4474404d924e245c2da801f003a01740308051009e01340328369097e017c7f6854b0e4a1c841f2814b0c322372031c01f00ba0da448b875f003e23e40258051003a12b4031859d11d1018e00f80070096014400e84ad11d2017e00e80510096013425f835d05c9007e025804d048a007c0468013058a0a643928370803f1d845c28245009601344e1913a803b0174451801d00c2017c0f292cc803b017c03284d706621d7c02f8063051a019426b843d00a2060c98b830506fe012c25a87f10662004c00e801f106e4b843b0846f023e13e44e385590e462fea0c1c28d00be019426b84b700ba0184028804b009a018c458913b13360dfc53b88b5074a30d41b388a70a4e208c454408d914601760ed808d00ba0674030805f03ba047c0c3879f0305076e0468051009a0e44293833103b616e42d0896683b725142d38954811b014402683910a4e0674030805f00ca077426b913b03b602341598945039e078a159c5b70b4224ba0edc05f00ca135c030819d03ba014402683910a4e0d040e78945125e0e440ce806100be0144025804d0566))))) (q (q (q (ReplayFast.packedGroup 6 0x21fc86c88870ffe022c07b812f1326060ca21854920ea0f244cc899d132e0d2c2718657068d04be4ca8017134a266c4d086f3000207b44c884c101ee1a8c44387ff0cf20ab4097899d0ae217cc4cc83e9132d04be351808b0dda18bc9b386830c020c8c128832f065251343b240f78116265400b89a513362684379888710821ffc0008991098219e40f6899f06a61a3c30e89e122a603dc4c986a921ee0ab434183ad12a503de4cd80011322265400b89a50de6221c420899f0d1e454c1a989e10c3a1ffc04586790e5607b40c18435203e50541e482810d0625f2045c0170ec50156a398998802f266c0008991132a161400b89970a5a01544cc858d0b2a44b47fd899d0a861c641dc8479084e47241134055932a005c4cb852d000226442c289a10cde130440f89a7000e1b5c4c9875921ee268c8bd8525133a267c33f83870391005e0ef8001132226542c289a1098201544c48119002e01b404589990b1a35747358e1f0eb2131c2e382c71ce1022e04584cf0d2e1aa480690f70e82052a045ce1b1cd6022c2e387590e8a39a40a98096811739b43f584cf0d5212e200bc99500aa262408c800113222684260866f03be269c00b899902a2022c33f80f70996133c73640f787d2111c4cf852513460b6418480f703f6260a07bc4e3129a262a045c995023200044c889a1098216144ce917b079a1da44d1897d0dd61a1c0458e5d1cc2398c70c84cf0e8a171c2228e5f02d21e7c53e8293055d005e0008991132a04bc198801680ab00044c889a1098219bc4ca8055134614944cf87610dde03dc3e384e301e101563ac89a70262266419880548263138c0c540f78002155a02ac001132226544cc89a1025e005e425899c800326544cd80170002269c02a86850b1620dc9e9857b131204647b88e750b3e265a02ac75f000301544d28995002e00044c9899b01ee19a434489a121ba1bcc4a9813081ef266c4ca8055134a15e400b8001132611040de89830d4203dc4d0866d0de60d8c25f88871112265c42087991ee2138c39386b703160bb44a989890726064c08c86a30336278404986ed008e14ba07bc76300ab265400b80011326266ca49858b0eb2265c17e85430b3a15ec7fd400188821aa402a8685000230d202ac99b134a1b842bc821f12fa1aa4220875721ba26841d0838713061a544a9885902424a4c34089e0802f266c4ca89990ac6068c02a80f703ae264c21e875921ee087c86e89a50742005c4be89831342262c370899f064a484a0ebc99513362664a2188291112075c4d286f31341075e4ca80550eb203de4cc84df1336158c4d3833101ee1c0c4c540f79342269c83d916b112101560d189951332137c4cd856308a2228444e89a3047e1b6c0eb89a70662475c37b805501ee3dcc4d284d5101621bc27d83e721f60f2430e918511d9075e4cd89a31342514c4c9843d21ee005c10f90dd0742267c4be89830f7a262a0d1c9951332266c2b189970a5a16544d081a31346150c0eb89930ec2087c86e82ff12a63e620d1c9a1133626644cb85630346161c4d341a38346264c4cd8999132e165410f897d0ce21d64a1989a48347266c4cb89990ac60d8c14589a50eb2269a0b5c5cb09ea2ba206fd3530439034e0b587ba8143083401285b111490026091800d0ebd000e00180d30142062406f8d611a76345c0048d5683234d7c3b2418d82fe07742ad844a82f3468c06689b500e6256a006c123001a1d8a082c467031a22e2006c2710552271c09189770eae0ebc1d0800d04f204fc0ef859302f100364e38757075e077c29789c7024609c44bb82a903ee43743b28757075e272c1c2820b0c2e090430d81050b261c5c0b4861d001a08cc59081810112119a006c191001903669f588cf1b06068c06c400d801a2692105c9c704e20aa4297812312ee1d5c1c283af04ae156410591990b261bbc0b481df060e0dec0168729011212a41374257938e1d5c1d781df138e09c4091897704ad09be1de899b0afa119a12bc5930eae0e849e98178846705f40bf817b0b26112c2af802d0d92082c0df81df138901460288f0913c63c32103d353089600b2101d1b9066907b64d28583132107a611982fe83c73d9c7c282bd1be102b62e880ac838f01e457f41838b060d620bcc8c91389003e1cb800e802f4904862825707f6005c35284b505b608c4865806f0fc5033e13780ce82ab194c0aa41058d92081a02dc05b0479038638c810481ab189406a81e91301035606a80e082c7078c15981670305056696c833e81d7129410180eb02f103867b280d51d6e0d3c7d640ad82b203840568536828f02e4a1a413f866646c2056c82f0159049e4618e1680fb01f409381a3034e34e40a38d9e824f1dc40a38d7680fb3c347408d47035a051c6db404d95f216e458f402f80d600bc3ee804d0ac23dc416a404d8fba01340178b1904ce43dc80681df07d21aa43ee84e3265a062c1c3837f05b209040a884810b262a0409f8a2d1e090136133828d056a00bc0668ae909c6266c0ef818b02fa05fc0a8804d024e1d54078837f0dda1c5c889806f249e1f4c58c848102c601f43d0833b0c2d049e0be84e303160ad40668ae913361d5c3e3865f024e2884376871702c72c6456b8a53150202cc08c8d92824f049c4cd838b06124b1c160861d152a2c5c1d187d6809b) (ReplayFast.packedGroup 6 0x168410640398eb21aa40d180170b16111c3778399288a043c04e8039054e09748c2853d005605e4131409d8d52005c3e381690e82045200bc09d201a002c0bd801703be0134051888114a629342bd8f2a81471d841cc830d03060dda04ed00d0d521d6480590f700d6150c364933b03be0ef41d6881106fe08f417f89b521a200540828222811b160439c400b8016028c3b0400b862e028c005808d002600040e781df013a001406ed3d3059902762cd85a71625023618b80130002002c0e786eb014602340fc81bf02fe027400e888d07ee132a04ec3170026077c00083850356388478683a702322a3a046c01300020134375808d013a4f4c06e407b80f62bba06ec1df0fd60dd4981883b0779027600993d30b16077c80487ea811b004c0ef8687102209c42c593d30fd64a9c3cf817d01fe20ec01b400b862e004c00086eb01462c7c58c872d0d22002c1c6838f13ea20440468561013a2ba49e986e9023204d40268af90e0213743a58893101e219c1e4837d01ba06e458b4135963e004c0ef80010dd607e454a83a7070a15b472c8e171256069c6c5409d81462c6418b800b071e27d404686328017028c58c8b1f0d2223fc4818317002600040ba809d160e16cc002901b0dd2046491884df0016436c412882b0d82203c3e5879b026a13fc283922f032e104c12381cd20f102760518b1f062e004c00086eb013a07e454a83a715d204640df81bb0e8a0e1472641bb86260c542718234813b027457480a3163e2c5c18b801300020134874889315f21cb437484dd0373495454a409d81462c6458f8691062e004c000809d009a2be4380874b11262ba426e81b906162a520dcc7cb163e1cb491781f707a22c547f8908a813b028c58f83170026000437581f907d20c2454a8ad70e064b4444987cb15d2028c58c8317245e07dc89e8b1503fa27d4343839b04e2023404e404d809a16842d38b0483570c5c00981df0002028c58f81cf059a2bd2051c759035600040dc8175062e2c6c0e7854f03be0dcc05193d31c42384c2d285a1004906e63ee81ab03be00040ba83170372166c3ac81cf27a6028c71041b98eb22c3a0d5c317002505d618b80130e1605d4035419ba926068c26780d11e4103b60768e7d1b6606ac778418985ca3bda0bac0010e160c5c1b981890b4216942cd819b039e1c2c18b949102ea00964528321004a068e996900d0e7a07e20bac1df062e05d41c690dd27a6384c1dd83c1023224ac3b28337007628620c4c1cf03be0c5c0c481cf03be1c2c1b988cb1df1066e0e781df0e160c5c2b0857b0ad215fc0cd8ae7157a4f4c7b88c352282150c1c6839b26060bd20cdc5a10afe15a42bd856115ce2af47b88ae4831f1c4c5864189862e04644178e2124c63c9a0c2c013000104061cc920f0541039e408839907fa0a2408080e71389038e15880e303a1057e46d88f481b70dfc06d8083070a004c0c18015083a148c272814d02c64a0a00cc6ab2456006205bc0a1016e04be09781e2803f007c56e413f865e47e40fa413d863a04f40d881a91b6104f66ed81a51dd903b6490819f01d904e609e864282171bbc193811680bf017c77640ad82d20b9c0c54037815a00040e78037007e014201bc0010cbe0ef439e87450ac20e84830935307160c243b0810b006e1ab435384cb04aa31ec76f8f2101a208dca3483a706ae00145898a5f03aa2b8a085c3a9021500de01b8a2a815b0ef43a286a90eb20b8486e837300ba03341068025264a02da01fc0ad077a1cf43a287410eaa0ef41d983850d5a05a408b855b215a060411580830596466401f84ec822b0e1c07fc08f0aba0482056c7550ec100fe0fc852300da483c856858d0a2a4f6c08f94311906120a01cc07724ee0a0a001c3af0742004c9af817b00060264a3a885511060012001c3af0ec2004c9af82ff038a070c0bb830d02f6067404a800306d20a1c574858d0a2a057c10782090316060c228852720b200e42ac9431255a01bc9b78139057100e63858723027e0a949818411007e39ec6d88ee90072384201fc3690a0a03fc0568185022a3a6c01f8f78815b361c71d8491015903fe7bb81851c71000e1d7876100264d7c17f81c5038605dc186817b012a14540c8815f01160a1c1048183045a03fc001813f054a0cd498180572061000e293815f01fe004c0c5851502ee0a1c107935f033a1564a1892ad00de4dbc19a81390006479c2e38ee683071c941bd415f9dda3df40c481851aca080c71f41599dda06246b2409583be004c04a80e7837211a204ac1bb03be004c186809502f641849a993e702e6039c32f8665031e051e29e858d07aa051a0a9d39b06a220920a8c6ad011d03d625b81650b92171470e404f809e005a04ac0f5012a05620a5c467000104be15f8dcd0576376a07bc27b04e20ce2045c51d15ee1664582405584be117a00dc687073612cc0a740019336005c4d28001132226544d086f3110e1ffc00d852d132e0154045899d0ae2152493889988117015404589951336006c29689970a56005c4d289a10de621fc86c80010c5e49043af89932896510c95e83f5133243e40af4055802e03dc3af401b932a005c4d2899b13421bcc444876b10fe07840008991098207b42e9812f134e132ca30801b00aa265a097c995002e26944cd89a10de622243b580011322)) (q (ReplayFast.packedGroup 6 0x5a40c080890096054417f804f0e8a0a9411194750b4e2152027c01b05fe00ec00981df094e11ac05f8222809700ec00981df068500ee00980170106060401d87610dd605a201dc01b066a01cc0098017010606049819009215a077c3ac806b0076012c32e91dd02d1012e88480648077006c19a80710026005c907875927ba4c0c4328215015621743f28b9703be019c1c18277063e0e1c1e080b700c200ec505400b801649ba022c399012900de00d800b13cd00ae26783bc804b012c02f85c700c50076075824c803700dc0158017008a00940008013061a006c57b80971609006e00e80250002004c8c6804500361bac408856104e200dc3438017009e2a4c5898b0d1612518444a884d241a2c2c2c6800520a20a2c56a404f803a0094000801327ce0e848c6830d073605cc022801b0dd620442b080370056005c9cd835f104e2a8459b8b29224e2134906866b1662045c27c8005078607dc0c885ef0c3a186200ec0250002004c9f383a100361bac4088561003a00dc0158017145628741af8a1a804b009400b8037005601140058a4f15ee2c141868096804b005c015819d008a073c1cd8095004a03945498045002e13848c0852d0009011600d86eb1022158400e80370056005c1b48b1f143e2c1c07e8af8804b00dc01580170b5a022c20e401d803a0eac00e802500361bac343801706fe20440ae8181022a020c1689236803b009401b802b002e010c0ef90ad0b5a0e6c9f39457023a0074041861080874f9c0094025804a004c0ca80258086011401b802b002e16b49f390d100ce3be47458f0d069a0092021c68700360e6c232826d0dd60eac021816901fd010e015839b002e0eac45f8687003611940218045056a1c2c13f82d1138e0b7c027885d001600044638de1102623d2022c045032a077a027c68703e61ab402d40378eb2006e01b804f002600dc00b858d003500de03e876102ea043c01b407d80fa005c0358129021e4f9c04e83a1161e0d7c59d409d80d600ac00b8bb7021e0c3404b8bcc80fb002c52d40378026019c0ef802b002e01ac2a185351e4e16b410f837301423bd2015c02b002600dc36580170da2089c856801d010602241c281df005601b40348000806f0e6c03e802b013a004c01b920122121a1c00b920f21ba09c48ed8305026e05c4155403780fa00ac009802f0d0e005c01b80a30d5209cc042d20f03020424042403783be1a1c00b8037077a1d5c39e920f026d028e0ef84cf21ba09c48ed826b0eaa0194006409f8016296204ec75900fb01f427380910056004c035806703be005c1b9809d1df208ac4eb839b23b6001441783b30af606d40c4409d80d6005c452809729bd01f6015801300f9025e00b839b23b60b4c00240918dd6045a03ec687002e0604048839b23b6020c1b094a480571a1c00b86ef16ae0e7403e830d021e00ac08b858d09ce139404b80b9030e0d841214097873a2d5c00b84e709ca00ac016809f0b1901f61ce802b02ee0a1a015c02b0046058a027cb57002e1632026d1650c7208443c44041861e059a01cc33d1f2e17047cc401782f6005c0008041009a00e426580d1099e077c0e78f208073005c01c80010082013458f8ae9009e158456b869d158610d40058a5301a22c6403e89f50d0e0e7486980f3112a0bac50f407d802e00e40008041009a2c7c574804f0ac22b5c5618c3905ba1fea027cad70b762b0c0058a5316ae2c644fa949f112a1ffc30a404d8eb2013c035807d0a72150c026407d80d6013c3b081df0002073c0cd404f80d6000400580170b4216945698131149501360ef91f3000101062c586850002002c01c8017106e077c0338a531496169461a837f1e1900e602683a126a6063401c818b0eb24f4c03590dd02fa4d4c0c6823503be005c61a84cf00821d5c01b910924024a9c18280de8083158400b8c35099e40243f5809711ce1c4a01cc041009e00e4000404f809a0e849a9818d0315010602683a126a606340c58040809b01341cc809d009a077c1d0807d00d6005c3a287430abe41f40de85530a860334027407d809a0e8403e409d800200e4a6f407d8cba1d5c3b0406780162202026c3990eb2000401c80418016297a01cc3a7004b002c5214017802e1d14012876100721bac02682e8807300e4020804d8dd6005c0bd817f015901060bd81df00ce00e4375817b0082014c00b858b125605fc0be813b015202940a09179095a09c441d82ab049607bc06440418082005c2c58039098e1bac0bd81df03e21e7c308855b0a4605ec012804d0001019e308817b004a002c0008a530b4e297a020c0250ec2010400b858b0dd607e40b4932b257a019a020c17b03be0094005807d12561844020899b013a29ec2dc8a6a813b005c040c55b0315010600b817b03be1584020407d80fa05ec03581df088e00dc258407d810201f40bd802507661bac00b81df0b16111c17f83e103e202748bc856c813b1a1c0bd80250766077c005844726a64f9c095889b11021f648ce803700c22ad203ec17b004a0ecc00b858b001601f404e900927ce1f6452f409d82f6077c09182a500d2088a03ec01702f6077c2c5807d254e15b203ec6eb02f6077c03780f903e2024c0ef805100fa266a01cc761004b4cec0d187590a8601ac005848b0a9e077c01c88810a6a3c9c1b98ef5004a) (ReplayFast.packedGroup 6 0x44000933b02f62b7458685970c5219ec02189fa80232c64008859b031d00460088aff008e0104377830d006627ec7f281f9161900ce0198a25008e2c642bc86e127ce46341d083ad16462a6c1b28b3680832c640ce93a703be037452c4033808e2c642bc8033161a166c0208add288618fc35d8829164627ec444918d06562962020cb1900662c342cd8047202a224491d8b3705e62b2410f8fe513f500ce0088aff033a2c6402384e300662b74806804503be001403386a921ee087c0c5813301e20dfc26484730e320122019c2b5091602cc389819d163203340ef93a71b81004658c819d274e011c58c852d0b4215e42ea8835102e004454d40198032010c0004019a7ce00bc0ce8067009a1c84a7590f70eae00643e3870b0d56197c32980e1071652b496386d1124a03b406c83bf014a247c1278033117a010420a808900c22a5c54d861f148d02260e9898e80ff06c47978edf02363c6202ec05d014e37ac0d28fc480bb3bec6da81b11e05006646b8018809b1d5c355865f21ee00bc02683bd04d6133c4bb80ad05e21482026c7c70eae019c87b804500ae4cac026802d00fe2eb43558109005e05ec9a787d30092014402e80ab00020c6c058404d8cbe1bbc109808908460132056c6d123b502ae0b280f51cd2171c70d4019803203a44e340a78352378a052c8b91bc20c6c06c40a39d260af46cf40a18f8e43dc72b409f877a01f2010c021018902760ef8efd1fa600040d481a71f8220f46f240999056222c148403b831600ea004d0dd08ce08143f08008812f159c85a87670f5e0d2204acecf1d1e067c6e240198032271a048c37f0209023e2d0933e80870ebc021408b87462a42044c02d0e5102060d6836a8083029c17c402d8e3600b40408169043200b404080410ab6042a020c397089601040bf80888103022c040802c8117021c016836d06de1c6c392800502f607c40a6808b1176112c3ab87c70cbe1974355855f0da203ec09f906081170014a1d8b9726060ef443290dd133621540af813c81130964159408782f6077a016c17b0059000e001848080ff000c083407d80060f3a039c003088501b6001915c80d7000c875406780061d8a031c00313fd017e0018a9e80b7000c51440578006163a027c003147d012e0018ae0808f000c59a40458006164a01bc0030d1500b6016837f00060d6c01b91a321ba1d7a01bc003005a0d6c81a871b29ca089c2718161008e021c3928001071a00dc06580d90ebe43dc26b816b05ed00b6001871b005a1d7c1ad804504b61c8c2ad823b21ba07bc8da842f25ce211c10e402d8e3605a40bf820702f6468402280d329ca0d6c38d872502d205fc3918385047607e4274802d03d60884025800302f6468c1d98a7709ae0ef44cd84811171012e00183ad0ebd011638d835b009605a40278057070a094c022823a80af05fc103404f809604741ad817b206a015c1c3804e80af05ec81a871b02d205fc9a9802d09d208ec1c4804fa3562712025c00306b61d7c0bd903529ca05fc38d87250ab603c408e823b21ee1d5c86e838909ae031c329842f24ce46ac034803f807e266a022c6d109d613a40bf8319005900f63798815002100ee001839e806f0b3c312401b80062c4200bc5671f56221c42088050cda165c25f933d20aa1b0c281400b800610fa002c75f0007000c01b800b061a1bbc00d8017007600f41d080050b1a01147fc876101ce06540e1809105fe036c26d9475013202d442a40458006002c00d80170b1a040201ec00b0006005c2c684688077002c00180170aad000e00583990dde005c342800305c200ec047803120c100ee00d800b0732000c86e82ff0d0a20dc01b801704f609f429e803d00760a9408192ad0e2200b499d87d3028d00ee13d800b0732006c29e803d00061d64035803b0a72006c00583990006437417f9303066a46e401d87590a8601ac01b8ee900ae3de201ec00b0dde000c3ac806b21ba00ec34288370ac2005c002801b038e02640a9803c807f088c0124003800609f4005830d07321d84022824100fe005c08180f70e21000e001800b061a0e643b08045048201fc0c1803b0d0a20dc2b08017000a00dc00d9061074214f40818339230a02e408a83b308de07ec01f8bb50909000e00583990d0a20dc00d8017241e000c9a94045808a09ec005839906ce0c34100801b042e006c022827705fe09f4005830d07321bbc3b081830076005c0b49249053207fc20e87230ab24ab4045806f0292012c01d800b0d0a20dc2b0801b002e071ca3a8099052e44aa025c03700160e640ac822c808b002c1cc803b0d0a20dc00d801720c2000c924403b80161a1441b8399031608bc088803b022a01141708760808b002c18686ef0732006c00b8685106e00ec907853d03160444117811509ca0d9c1008183008a11bc0aa8bfb069640e42ac8bad0a4d0116005830d0dde0e6400d80170d0a20dc01d920f0a7a0f5c0c1822f0316047c0f480ad010602241b38037090603e427982490e5100ee0058399045e006c0014037808a002e00d8037094600dc86e801b001600dc009875900d6077c01d82e3013d00ee009803b03be4f4c15240378ec2004c00b920f0076077c033801b0096049403680750c6e0b5c10a8eed1a9e3b44142803680971bac00b80130076077c00d87eb0456))) (q (q (ReplayFast.packedGroup 5 0x84006885500da27a43368387004610f4090868111a6002c4f9859b286601ea005c00105de0ad40bf800b13de474c01e888700f22134122920d13f1008e03680110812008c4f981e5006e27bc16c803d13e1008e37e8010801b005c1bf801b002e1d541d78067056a0034102808303b209c41d7813914f24d7401882650dda053a010c385002d006e00b8385002e0ebc00082b5019a008c00d8af915ae2a5409680b30b6e43446d5401b8022008c0038017075e0ad400a837f019a00043aa802104e2003409c80650035008e00b83af056a00541bf80cd0002019c3aa802f004209c400680830272007404281810e3205a200ec1f903261c6400dc0450779005e87b801b0022005415a801702f60334000802127ce00741c6802315ae292c56880490016073c08c80c0804700043ab86530f8e43dc011802f21a1008e05982b50022002c25f85a51bf204bc05d81f32596030a010c01105de0ad442a932513d9005e3ab90f70022005417782b50042215403689f313da19b400b86bd0dc64794937838d05c10086021901b241e1f1c15a80390472015c02c401d8032434200dc011003a4d4c0e0802300360ad487b800102f6270c3c28267003f015c1de401d803600743ab90f70022005417782b5000205eca5894630f0a01c4133801f0df212fc0b68597008627ca00ec01b1386000200dc015056a006c00e80210f8e08e2010c0670e16067400882ef056a079c9a981eb0382483c87b802d251a03b401093e727a600941d180bd01162a54546836300bd009604a8127021a1e9c8ab402190aa00ec4f489f10016156c047401d8036005400e80a3008204ba00ec0af0342069415d8d9680370ad40ce8038802b006c0ce81df002a006c0ce82b511ea081406689b521ee0dfc1c28067052a0034039807d0306009200ac01b033a0ad40ef80290eaa019c025801d004e00bc01280210029009e0ce80670096009a010c04508e604cc02b401d804200bc0128015003a11cc022404b8e32014a014c19d007204f2013c067056a0adc0a181450e2e01dc03a806f0052009c1188221009603bc26b404b895a00940718ad6807343dc06640218286051403780208037006c00080110d2a4cec0bd83af04ce004c2c0804b075e05ec0ed8057071a070401c83ea80974f9c2c0866d00960e544f989ed062227ba025c66d0d2a02341f5887f097e436456a939b15a5006e0008267075e05ec99d80110026062c9f384db0096006c9da80630b2e458433883008093012c3798ad0808f073c0004041835e0202019c397043100465778011000200cc0bd8b0c8067011c0198b3701362c62019c0471632) (ReplayFast.packedGroup 4 0x73c4f2839501321e6c0cc81970126044c16590f6803f002c50f401d8016006c50f800b143a0044336800b142e165c3148a188037002c02d40198016437400bc22508b2013a00ac01927ce005400587570d56005c02d83931419006686e800b13ca016c1ca800b002a1d5c00bc011143e067435480cd142e01742d284bf21ea3f4a00ac18527c64182006d33b0001002e00582b5001a4cec1358267075e05ec962924f05fe004433a80150d960e0400c821a802b09c41c581c1003d003600582b5258a493c17f806700221f84006875506fe0e148898017003600544cd88b90122000c02a907e803709a417f826b03b24b8a00ac3bd002a001a00bc0450326015a00ac01d2036015c0a5400d80160ad496287e105fe003414e8067249e4f9c0b7829f21ee09ac06b87c7126200d41c08011038209a4889842f2056033c0508403002a06dc38b86ed0002249407682f701960efc114815b0f662a040e780510b8a018403f8dc0802b406c02b80d4801b002c15a924f00ce0bfc9f3816f0fc209c41c5842f258a0bfc0088019000e50ac130800120fe01a2005c00b001a010c0ef400d8016021c0088015056a01b433688550016072c1778a3913e6003499d89ed097e165c04b90d4801b077c005c011002a0bbc15a8017075e1d5403380010036)) (q (ReplayFast.packedGroup 3 0x77c1bf8001008a05f40bf829b015200cc00184a10975001e00583ad06fe0ebc006801103be011400c900b09c6434400b8007002a00042338009136a027a00cc019000100560ef8f0102ae0002009d0f70036077c009800d002a011400881c1099e43741de80cd007e215409e401ba67605ec86e801c802700541cb8013001a005402280110382002c0ef90dd21ee00ac50f4019943e287437e8a14801b4374006817b003e011c00f800b001a006c0bd80190022000450c86f30366222450d879909c6062c8dd8a0c801b002c02d8019003a1aa40ec800b001a008450e400d801a0072010c01f003a4cec0ef800b0b36) (q (ReplayFast.packedGroup 2 0x43740038009249e05f417f817f001e04940bd93bd00161f84134800d00224b8c3728013013a00040019113039e2422009c29d008a2402003c00721ed0026009800706fe0eb41d7800d0016004426786e5002a002400c401583be3bf403580450002530450f40098026001c1d6800d0016004437284cf075e) (ReplayFast.packedGroup 0 0x1400490dd05fe010c86e8001001a002c00c80108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29921 : (runProg 6 (evenMask 217) (s29921,get4 s29921 0) p29921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h32 h64 h77 h78 h91 h93 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R (R Z5126 u32 32) u96 96),Z887,Z887⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨Z2610,(R Z7034 u111 111),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨Z1972,Z6350,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z7193,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1231 u120 120),(R (R Z5622 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2161,Z6666,Z2161,Z2161⟩,⟨(R u57 Z3011 57),Z7449,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R Z4922 u91 91),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R u93 (R u77 Z1479 77) 93),(R Z5732 u112 112),(R u93 (R u77 Z1479 77) 93),(R u93 (R u77 Z1479 77) 93)⟩,⟨(R u14 Z2364 14),Z6879,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3385,Z7655,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z5241 u32 32) u96 96),Z926,Z926⟩,⟨(R u68 Z1853 68),Z6078,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z7079 u111 111),Z2668,Z2668⟩⟩,⟨⟨Z270,(R (R Z4071 u32 32) u96 96),Z270,Z270⟩,⟨Z1118,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨Z2009,Z6426,Z2009,Z2009⟩,⟨(R u53 Z2822 53),(R Z7235 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4462 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1310,(R (R Z5638 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R Z2236 u111 111) u123 123),Z6736,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u128 Z3095 128),(R Z7476 u111 111),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z711,(R (R (R Z4987 u32 32) u96 96) u120 120),Z711,Z711⟩,⟨Z1553,(R (R Z5768 u106 106) u112 112),Z1553,Z1553⟩,⟨Z2408,Z6909,Z2408,Z2408⟩,⟨Z3471,Z7691,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨(R u4 Z978 4),(R Z5303 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6146,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),Z7118,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z317,(R (R Z4203 u32 32) u96 96),Z317,Z317⟩,⟨Z1146,(R (R Z5590 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2044,Z6498,Z2044,Z2044⟩,⟨(R u57 Z2922 57),(R Z7280 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4592,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R Z5656 u112 112),Z1338,Z1338⟩,⟨Z2278,Z6781,Z2278,Z2278⟩,⟨(R u128 Z3198 128),(R Z7528 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u77 Z742 77),Z5011,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u65 Z1698 65),(R Z5803 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2456,(R Z6943 u111 111),Z2456,Z2456⟩,⟨Z3540,Z7735,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z5373 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1948,(R Z6222 u111 111),Z1948,Z1948⟩,⟨(R u117 Z2747 117),Z7148,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4421 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1176,(R (R Z5606 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2952 57),Z7423,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4659 u112 112) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,(R Z5687 u112 112),Z1398,Z1398⟩,⟨Z2348,Z6824,Z2348,Z2348⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R Z7594 u111 111),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5041 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1764 u106 106),Z5854,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6989 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3613,Z7783,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z892,(R Z5183 u120 120),Z892,Z892⟩,⟨(R u4 Z1822 4),(R Z6018 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z7048,Z2634,Z2634⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3878,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1097,Z5411,Z1097,Z1097⟩,⟨Z1976,Z6374,Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z7198,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4446 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1235,(R (R Z5626 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2196,(R Z6690 u111 111),Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z7456,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4939 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u93 (R u77 Z1490 77) 93),(R Z5737 u112 112),(R u93 (R u77 Z1490 77) 93),(R u93 (R u77 Z1490 77) 93)⟩,⟨(R u14 Z2368 14),Z6890,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3417,Z7665,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5245 u32 32) u96 96),Z941,Z941⟩,⟨(R u68 Z1860 68),Z6094,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z7089,Z2673,Z2673⟩⟩,⟨⟨(R Z279 u78 78),Z4088,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,(R (R Z5468 u91 91) u106 106),Z1123,Z1123⟩,⟨Z2022,Z6442,Z2022,Z2022⟩,⟨(R u117 Z2846 117),Z7244,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z503,(R Z4474 u106 106),Z503,Z503⟩,⟨Z1316,(R (R Z5642 u32 32) u96 96),Z1316,Z1316⟩,⟨(R (R Z2241 u111 111) u123 123),Z6740,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R Z3102 u123 123),Z7481,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z715,Z4991,Z715,Z715⟩,⟨Z1573,(R (R Z5773 u106 106) u112 112),Z1573,Z1573⟩,⟨Z2412,Z6913,Z2412,Z2412⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5340 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2727 53),Z7124,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z330,(R (R Z4263 u32 32) u96 96),Z330,Z330⟩,⟨Z1158,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1158,Z1158⟩,⟨Z2055,Z6514,Z2055,Z2055⟩,⟨(R u121 Z2933 121),(R Z7290 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4602,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1344,(R (R Z5665 u106 106) u112 112),Z1344,Z1344⟩,⟨(R Z2292 u106 106),Z6787,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3211,Z7567,Z3211,Z3211⟩⟩,⟨⟨(R Z756 u111 111),(R Z5019 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1712,Z5808,Z1712,Z1712⟩,⟨Z2463,Z6965,Z2463,Z2463⟩,⟨Z3563,(R Z7745 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),(R Z5380 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1955,Z6302,Z1955,Z1955⟩,⟨Z2753,Z7158,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4428 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1180,Z1180⟩,⟨(R u121 Z2126 121),Z6606,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),Z7429,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4674,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R Z5708 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u14 Z2352 14),Z6835,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5899,Z1788,Z1788⟩,⟨Z2574,Z6997,Z2574,Z2574⟩,⟨Z3637,(R Z7791 u111 111),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,(R Z5210 u91 91),Z901,Z901⟩,⟨(R u4 Z1831 4),Z6046,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,Z7070,Z2649,Z2649⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3882,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1104,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1104,Z1104⟩,⟨Z1986,Z6394,Z1986,Z1986⟩,⟨(R u53 Z2808 53),(R Z7212 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1271 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6716,Z2207,Z2207⟩,⟨(R Z3073 u64 64),(R Z7465 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4979 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1518,(R Z5755 u106 106),Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6898 u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3425,Z7674,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3758,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R Z5258 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1865,Z6118,Z1865,Z1865⟩,⟨Z2700,Z7105,Z2700,Z2700⟩⟩,⟨⟨Z290,(R Z4108 u120 120),Z290,Z290⟩,⟨Z1127,(R (R Z5481 u91 91) u112 112),Z1127,Z1127⟩,⟨(R Z2027 u111 111),Z6470,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2878,Z7253,Z2878,Z2878⟩⟩,⟨⟨Z515,(R Z4539 u120 120),Z515,Z515⟩,⟨Z1326,(R (R Z5646 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2248,(R Z6745 u111 111),Z2248,Z2248⟩,⟨Z3175,Z7499,Z3175,Z3175⟩⟩,⟨⟨Z725,Z5001,Z725,Z725⟩,⟨Z1599,(R Z5780 u106 106),Z1599,Z1599⟩,⟨Z2416,Z6934,Z2416,Z2416⟩,⟨Z3503,Z7714,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3794,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5344 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6186,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z7133,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1164,Z1164⟩,⟨(R Z2078 u112 112),Z6534,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2944 121),(R Z7408 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4612,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1352,(R Z5670 u106 106),Z1352,Z1352⟩,⟨Z2316,Z6791,Z2316,Z2316⟩,⟨(R Z3235 u64 64),(R Z7575 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z765,Z5028,Z765,Z765⟩,⟨Z1735,(R Z5821 u112 112),Z1735,Z1735⟩,⟨Z2472,Z6973,Z2472,Z2472⟩,⟨Z3570,Z7755,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z5391,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨(R u53 Z2757 53),Z7163,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2145,Z6622,Z2145,Z2145⟩,⟨(R u121 Z2977 121),Z7435,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,(R Z4695 u120 120),Z595,Z595⟩,⟨(R (R Z1441 u91 91) u96 96),Z5719,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2356,(R Z6845 u111 111),Z2356,Z2356⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5118 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨Z2583,(R Z7006 u111 111),Z2583,Z2583⟩,⟨Z3644,(R Z7824 u111 111),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R (R (R Z5237 u32 32) u96 96) u106 106),Z914,Z914⟩,⟨(R u4 Z1837 4),Z6062,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2663 u123 123),Z7074,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u14 Z248 14),(R (R Z3923 u32 32) u96 96),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1113,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1113,Z1113⟩,⟨Z2001,Z6414,Z2001,Z2001⟩,⟨(R u53 Z2818 53),(R Z7224 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4457 u32 32) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1299,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1299,Z1299⟩,⟨Z2217,Z6727,Z2217,Z2217⟩,⟨(R u128 Z3090 128),(R Z7471 u111 111),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R (R Z4983 u32 32) u96 96),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R u93 Z1533 93),(R Z5759 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2404,Z6905,Z2404,Z2404⟩,⟨Z3456,(R Z7679 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3762,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),Z5267,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1885 53),Z6127,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2715 u120 120),Z7112,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z304,(R (R Z4137 u32 32) u96 96),Z304,Z304⟩,⟨Z1132,(R Z5500 u91 91),Z1132,Z1132⟩,⟨Z2032,(R Z6482 u111 111),Z2032,Z2032⟩,⟨(R u57 Z2914 57),(R Z7262 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z526,(R Z4566 u106 106),Z526,Z526⟩,⟨Z1334,(R (R Z5650 u32 32) u96 96),Z1334,Z1334⟩,⟨Z2266,Z6755,Z2266,Z2266⟩,⟨(R Z3182 u64 64),Z7510,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u77 Z734 77),Z5006,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u1 Z1668 1),Z5795,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2420,Z6938,Z2420,Z2420⟩,⟨Z3531,Z7723,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3823,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6206,Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R Z7142 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4346 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,(R (R Z5602 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R Z2082 u112 112) u120 120),Z6550,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 Z2948 57),Z7417,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4655 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1363,(R Z5676 u120 120),Z1363,Z1363⟩,⟨(R Z2321 u13 13),Z6814,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u128 Z3291 128),Z7586,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z783 u32 32),Z5034,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1760 u106 106),(R Z5838 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2507,Z6978,Z2507,Z2507⟩,⟨Z3581,(R Z7760 u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3864,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z5400 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1967,Z6334,Z1967,Z1967⟩,⟨(R u53 Z2761 53),Z7189,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z384,(R (R Z4436 u32 32) u96 96),Z384,Z384⟩,⟨Z1209,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨Z2154,(R Z6642 u111 111),Z2154,Z2154⟩,⟨(R u57 Z3001 57),(R Z7441 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u77 Z640 77),(R Z4719 u120 120),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5724,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2360,Z6865,Z2360,Z2360⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩,⟨⟨Z877,(R (R Z5122 u32 32) u96 96),Z877,Z877⟩,⟨Z1805,Z5986,Z1805,Z1805⟩,⟨Z2602,(R Z7024 u111 111),Z2602,Z2602⟩,⟨Z3651,(R Z7840 u111 111),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,(R Z5158 u112 112),Z888,Z888⟩,⟨Z1816,Z6006,Z1816,Z1816⟩,⟨Z2611,Z7038,Z2611,Z2611⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3875,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1087,Z5407,Z1087,Z1087⟩,⟨Z1973,Z6358,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z7194,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5623 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2162,Z6674,Z2162,Z2162⟩,⟨(R u57 Z3012 57),(R Z7450 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4924 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u93 (R u77 Z1481 77) 93),(R Z5733 u112 112),(R u93 (R u77 Z1481 77) 93),(R u93 (R u77 Z1481 77) 93)⟩,⟨Z2365,Z6884,Z2365,Z2365⟩,⟨Z3386,Z7656,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5242 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1854 68),Z6082,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,Z7080,Z2669,Z2669⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4072 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1119,(R (R Z5457 u91 91) u112 112),Z1119,Z1119⟩,⟨Z2010,Z6430,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z7239,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4465 u32 32) u96 96),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1311,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1311,Z1311⟩,⟨(R (R Z2238 u111 111) u123 123),Z6737,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u128 Z3096 128),Z7477,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z712,(R (R Z4988 u32 32) u96 96),Z712,Z712⟩,⟨Z1570,(R (R Z5769 u106 106) u112 112),Z1570,Z1570⟩,⟨Z2409,Z6910,Z2409,Z2409⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6150,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z7119,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z327,(R Z4254 u91 91),Z327,Z327⟩,⟨Z1151,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1151,Z1151⟩,⟨Z2050,Z6502,Z2050,Z2050⟩,⟨(R u57 Z2926 57),Z7283,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4593 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1339,Z5657,Z1339,Z1339⟩,⟨(R (R Z2289 u106 106) u112 112),Z6782,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3199 128),Z7540,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u77 Z743 77),(R Z5012 u106 106),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u65 Z1700 65),Z5804,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2458,Z6944,Z2458,Z2458⟩,⟨Z3546,Z7737,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R (R Z5375 u106 106) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1949,Z6226,Z1949,Z1949⟩,⟨(R u117 Z2748 117),(R Z7149 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4422 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1177,(R (R Z5607 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2953 57),Z7424,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4660 u112 112) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,(R Z5688 u112 112),Z1409,Z1409⟩,⟨Z2349,Z6825,Z2349,Z2349⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z7599,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5055,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6992,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R Z7784 u111 111),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,(R Z5193 u91 91),Z895,Z895⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2635,Z7049,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R Z5412 u120 120),Z1098,Z1098⟩,⟨Z1977,Z6378,Z1977,Z1977⟩,⟨(R Z2805 u120 120),(R Z7199 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4449 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R (R Z5627 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2197,Z6694,Z2197,Z2197⟩,⟨Z3052,Z7457,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5743 u120 120),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2382,Z6892,Z2382,Z2382⟩,⟨Z3420,Z7667,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R Z5246 u32 32) u96 96),Z942,Z942⟩,⟨(R u68 Z1862 68),Z6102,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2677,Z7095,Z2677,Z2677⟩⟩,⟨⟨(R Z280 u78 78),Z4092,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,(R (R Z5474 u91 91) u112 112),Z1124,Z1124⟩,⟨(R Z2024 u111 111),Z6454,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2847 117),(R Z7245 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z509,Z4506,Z509,Z509⟩,⟨Z1319,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1319,Z1319⟩,⟨Z2242,Z6741,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7483 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z722,Z4994,Z722,Z722⟩,⟨(R u93 Z1593 93),(R Z5774 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2413,(R Z6914 u111 111),Z2413,Z2413⟩,⟨Z3498,Z7700,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5341 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2728 53),(R Z7125 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z332,(R Z4274 u106 106),Z332,Z332⟩,⟨Z1160,(R (R Z5595 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2056,Z6518,Z2056,Z2056⟩,⟨(R u121 Z2934 121),Z7400,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4604,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,(R Z5666 u106 106),Z1346,Z1346⟩,⟨(R Z2293 u112 112),Z6788,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3232 u64 64),Z7568,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,Z5021,Z758,Z758⟩,⟨Z1720,Z5809,Z1720,Z1720⟩,⟨Z2465,Z6967,Z2465,Z2465⟩,⟨Z3566,Z7748,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1039 53),(R Z5383 u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1957,Z6306,Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z7159,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1181,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1181,Z1181⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z7430,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4676,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R (R Z5710 u106 106) u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2353,Z6839,Z2353,Z2353⟩,⟨Z3337,(R Z7620 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5115 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z5954,Z1789,Z1789⟩,⟨Z2576,(R Z6998 u111 111),Z2576,Z2576⟩,⟨Z3639,Z7806,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z908,(R (R Z5215 u91 91) u112 112),Z908,Z908⟩,⟨(R u4 Z1833 4),Z6050,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2658,Z7071,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3883,Z228,Z228⟩,⟨Z1105,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1105,Z1105⟩,⟨Z1995,Z6402,Z1995,Z1995⟩,⟨(R u53 Z2809 53),Z7218,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R (R Z4454 u32 32) u96 96) u120 120),Z440,Z440⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5631 u32 32) u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2210,Z6719,Z2210,Z2210⟩,⟨(R Z3074 u64 64),Z7466,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4980 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1519 14),(R Z5756 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6899,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3427,(R Z7675 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3759,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z5260,Z966,Z966⟩,⟨Z1871,Z6122,Z1871,Z1871⟩,⟨Z2706,Z7107,Z2706,Z2706⟩⟩,⟨⟨Z301,Z4116,Z301,Z301⟩,⟨Z1128,(R (R Z5488 u91 91) u112 112),Z1128,Z1128⟩,⟨(R Z2028 u111 111),Z6473,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2880 u64 64),(R Z7254 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨Z1328,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1328,Z1328⟩,⟨Z2253,Z6746,Z2253,Z2253⟩,⟨(R Z3179 u64 64),Z7501,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z728 u13 13),Z5003,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5783 u106 106) u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2417,Z6935,Z2417,Z2417⟩,⟨Z3505,Z7718,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3799,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨(R u117 Z2737 117),(R Z7134 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4322 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,(R (R Z5599 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z2079 u120 120),Z6538,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),Z7411,(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u4 Z560 4),Z4613,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1353,(R Z5673 u112 112),Z1353,Z1353⟩,⟨(R Z2318 u13 13),Z6794,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3237,Z7576,Z3237,Z3237⟩⟩,⟨⟨Z767,(R Z5029 u112 112),Z767,Z767⟩,⟨Z1736,(R Z5822 u112 112),Z1736,Z1736⟩,⟨(R Z2475 u64 64),Z6975,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,(R Z7756 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z5397 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1964,Z6322,Z1964,Z1964⟩,⟨(R u53 Z2758 53),(R Z7164 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4433 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1205,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1205,Z1205⟩,⟨Z2147,Z6630,Z2147,Z2147⟩,⟨(R u121 Z2979 121),Z7438,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u93 (R u77 Z637 77) 93),Z4702,(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5720,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u14 Z2357 14),Z6846,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3353,Z7644,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5119 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨Z2585,(R Z7013 u111 111),Z2585,Z2585⟩,⟨Z3645,Z7833,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,(R (R Z5238 u32 32) u96 96),Z915,Z915⟩,⟨(R u4 Z1838 4),Z6070,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2665 u123 123),Z7076,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z251,(R Z3959 u120 120),Z251,Z251⟩,⟨Z1114,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1114,Z1114⟩,⟨Z2003,Z6418,Z2003,Z2003⟩,⟨(R u53 Z2819 53),Z7228,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R (R Z4458 u32 32) u96 96),Z464,Z464⟩,⟨Z1300,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1300,Z1300⟩,⟨Z2219,(R Z6728 u111 111),Z2219,Z2219⟩,⟨(R u128 Z3091 128),Z7472,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R u93 Z1535 93),(R (R Z5761 u106 106) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2405,Z6906,Z2405,Z2405⟩,⟨Z3458,(R Z7682 u111 111),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3763,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z5291,Z970,Z970⟩,⟨(R u53 Z1888 53),Z6130,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2716,Z7113,Z2716,Z2716⟩⟩,⟨⟨Z306,(R (R Z4138 u32 32) u96 96),Z306,Z306⟩,⟨Z1134,(R (R Z5587 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2033,Z6486,Z2033,Z2033⟩,⟨(R u57 Z2916 57),(R Z7269 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z532,(R (R Z4574 u106 106) u120 120),Z532,Z532⟩,⟨Z1335,(R (R Z5651 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2267,Z6759,Z2267,Z2267⟩,⟨Z3183,Z7516,Z3183,Z3183⟩⟩,⟨⟨Z736,Z5007,Z736,Z736⟩,⟨(R u65 Z1689 65),(R Z5796 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2421,Z6940,Z2421,Z2421⟩,⟨Z3534,(R Z7724 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3826,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1010 68),(R (R Z5349 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨(R u117 Z2742 117),Z7143,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4350 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1172,(R (R Z5603 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2083,Z6554,Z2083,Z2083⟩,⟨(R u57 Z2949 57),Z7418,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4656 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,Z5679,Z1367,Z1367⟩,⟨(R u77 Z2328 77),Z6819,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),Z7591,(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5035,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1761,(R (R Z5839 u112 112) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6979 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3583,(R Z7763 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3866,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5402 u112 112),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨Z1968,(R Z6337 u111 111),Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z7190,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R (R Z4437 u32 32) u96 96),Z387,Z387⟩,⟨Z1211,(R (R Z5619 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2157,Z6654,Z2157,Z2157⟩,⟨(R u57 Z3002 57),Z7444,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z4906 u91 91),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R Z1446 u96 96),(R Z5725 u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u14 Z2361 14),Z6870,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3375,Z7648,Z3375,Z3375⟩⟩,⟨⟨Z879,(R (R (R Z5123 u32 32) u96 96) u120 120),Z879,Z879⟩,⟨Z1808,Z5990,Z1808,Z1808⟩,⟨Z2607,Z7025,Z2607,Z2607⟩,⟨Z3671,(R Z7843 u111 111),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z890,(R Z5165 u112 112),Z890,Z890⟩,⟨Z1817,Z6010,Z1817,Z1817⟩,⟨Z2613,Z7042,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z5408 u120 120),Z1088,Z1088⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z7196,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5624 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,(R Z6678 u111 111),Z2189,Z2189⟩,⟨(R u57 Z3013 57),Z7451,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4926,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u93 (R u77 Z1485 77) 93),(R (R Z5734 u112 112) u120 120),(R u93 (R u77 Z1485 77) 93),(R u93 (R u77 Z1485 77) 93)⟩,⟨(R u14 Z2366 14),Z6886,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3412,(R Z7657 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R (R Z5243 u32 32) u96 96) u120 120),Z938,Z938⟩,⟨(R u68 Z1857 68),Z6086,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2670,Z7083,Z2670,Z2670⟩⟩,⟨⟨(R Z276 u78 78),Z4080,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1120,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1120,Z1120⟩,⟨Z2013,Z6434,Z2013,Z2013⟩,⟨(R u117 Z2844 117),Z7242,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4466 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1313,(R (R Z5640 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2239 u123 123),Z6738,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 Z3097 128),Z7479,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z713,(R (R Z4989 u32 32) u96 96),Z713,Z713⟩,⟨Z1571,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1571,Z1571⟩,⟨Z2410,Z6911,Z2410,Z2410⟩,⟨Z3489,Z7693,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5317 u91 91) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6154,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z7122,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z328,(R (R Z4261 u32 32) u96 96),Z328,Z328⟩,⟨Z1154,(R (R Z5592 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2052,Z6510,Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R Z7284 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4596 u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1340,(R Z5663 u106 106),Z1340,Z1340⟩,⟨(R (R Z2290 u106 106) u112 112),Z6783,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u128 Z3200 128),Z7553,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u77 Z745 77),(R (R Z5014 u106 106) u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u65 Z1703 65),Z5805,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6950,Z2459,Z2459⟩,⟨Z3547,(R Z7738 u111 111),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3831,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,(R Z5376 u106 106),Z1023,Z1023⟩,⟨Z1950,Z6294,Z1950,Z1950⟩,⟨(R u117 Z2751 117),Z7154,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4425 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1178,Z1178⟩,⟨(R u121 Z2123 121),Z6586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2954 57),Z7425,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4662 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R Z5689 u112 112) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2350,(R Z6826 u111 111),Z2350,Z2350⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z5060 u32 32) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R Z5865 u120 120),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6995,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3632,Z7787,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R Z5195 u32 32) u96 96),Z897,Z897⟩,⟨(R u4 Z1827 4),Z6034,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2639,(R Z7050 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1101,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1101,Z1101⟩,⟨Z1982,Z6382,Z1982,Z1982⟩,⟨Z2806,Z7200,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4450 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2198,(R Z6702 u111 111),Z2198,Z2198⟩,⟨Z3067,(R Z7458 u111 111),Z3067,Z3067⟩⟩,⟨⟨(R u14 Z668 14),(R Z4960 u91 91),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1500,(R Z5753 u106 106),Z1500,Z1500⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6894,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3422,(R Z7670 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z947,Z5247,Z947,Z947⟩,⟨(R u68 Z1863 68),Z6110,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z7103,Z2690,Z2690⟩⟩,⟨⟨Z281,Z4104,Z281,Z281⟩,⟨Z1125,(R Z5476 u91 91),Z1125,Z1125⟩,⟨(R Z2025 u111 111),Z6462,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2848 117),Z7251,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1322,(R (R Z5644 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2243,Z6742,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7484,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z723,(R Z4995 u112 112),Z723,Z723⟩,⟨(R u93 Z1594 93),(R Z5776 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2414,Z6915,Z2414,Z2414⟩,⟨Z3500,Z7701,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z6178,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z7128,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z333,Z4291,Z333,Z333⟩,⟨Z1161,(R (R Z5596 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2060,(R Z6522 u111 111),Z2060,Z2060⟩,⟨(R u121 Z2942 121),Z7401,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4606 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,(R Z5667 u106 106),Z1347,Z1347⟩,⟨(R (R Z2294 u106 106) u112 112),Z6789,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3233 u64 64),Z7570,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z760 14),(R Z5022 u112 112),(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1729,Z5815,Z1729,Z1729⟩,⟨Z2467,(R Z6968 u111 111),Z2467,Z2467⟩,⟨Z3568,Z7750,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z5387,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,Z6310,Z1959,Z1959⟩,⟨(R u53 Z2755 53),(R Z7160 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨(R Z2131 u106 106),Z6614,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2974 121),(R Z7431 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,Z5717,Z1435,Z1435⟩,⟨Z2354,Z6842,Z2354,Z2354⟩,⟨Z3341,Z7633,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5116 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1790,Z5958,Z1790,Z1790⟩,⟨Z2581,Z7003,Z2581,Z2581⟩,⟨Z3641,(R Z7820 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z911,(R (R Z5235 u32 32) u96 96),Z911,Z911⟩,⟨(R u4 Z1834 4),Z6054,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u123 123),Z7072,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u14 Z242 14),Z3884,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1107,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1107,Z1107⟩,⟨Z1998,Z6406,Z1998,Z1998⟩,⟨(R u53 Z2810 53),Z7221,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z447 14),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2212,Z6725,Z2212,Z2212⟩,⟨(R Z3075 u64 64),Z7468,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1520 14),(R (R Z5757 u106 106) u120 120),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2402,Z6902,Z2402,Z2402⟩,⟨Z3428,Z7676,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3760,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R Z5261 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),Z6125,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2713 u120 120),Z7108,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z302,Z4118,Z302,Z302⟩,⟨Z1129,(R (R Z5493 u91 91) u112 112),Z1129,Z1129⟩,⟨(R Z2029 u111 111),Z6474,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z7259,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z518,(R Z4556 u106 106),Z518,Z518⟩,⟨Z1329,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1329,Z1329⟩,⟨Z2254,Z6749,Z2254,Z2254⟩,⟨(R Z3180 u64 64),Z7502,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u77 Z732 77),Z5004,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u1 Z1663 1),(R Z5789 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6936,Z2418,Z2418⟩,⟨Z3527,Z7719,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3801,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z5346 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1935,Z6194,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z7135,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4328 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1166,(R (R Z5600 u32 32) u96 96),Z1166,Z1166⟩,⟨(R (R Z2080 u112 112) u120 120),Z6542,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z2946,Z7412,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4620,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z5674,Z1358,Z1358⟩,⟨(R Z2319 u13 13),Z6800,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u128 Z3246 128),Z7582,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u14 Z771 14),(R Z5032 u120 120),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,Z5836,Z1744,Z1744⟩,⟨(R Z2477 u64 64),Z6976,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z7757,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R Z5398 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,Z6326,Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R Z7167 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4434 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2149,Z6634,Z2149,Z2149⟩,⟨(R u121 Z2981 121),Z7439,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u77 Z638 77),Z4704,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5721 u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u14 Z2358 14),Z6852,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3355,Z7645,Z3355,Z3355⟩⟩,⟨⟨Z859,(R (R (R Z5120 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨Z1799,Z5978,Z1799,Z1799⟩,⟨Z2600,(R Z7019 u111 111),Z2600,Z2600⟩,⟨Z3647,(R Z7834 u111 111),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,(R (R Z5239 u32 32) u96 96),Z916,Z916⟩,⟨(R u68 Z1848 68),Z6074,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,Z7077,Z2666,Z2666⟩⟩,⟨⟨Z257,(R (R Z4069 u32 32) u96 96),Z257,Z257⟩,⟨Z1116,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1116,Z1116⟩,⟨Z2004,Z6422,Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z7232,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4460 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1302,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1302,Z1302⟩,⟨Z2224,Z6733,Z2224,Z2224⟩,⟨Z3092,Z7474,Z3092,Z3092⟩⟩,⟨⟨Z705,(R (R Z4985 u32 32) u96 96),Z705,Z705⟩,⟨Z1544,(R Z5765 u106 106),Z1544,Z1544⟩,⟨Z2406,Z6907,Z2406,Z2406⟩,⟨Z3465,Z7683,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5294 u112 112) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z6138,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2717 u120 120),Z7114,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z315,(R Z4175 u120 120),Z315,Z315⟩,⟨Z1135,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2035,Z6494,Z2035,Z2035⟩,⟨(R u57 Z2917 57),(R Z7275 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4576 u106 106) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1336,(R (R Z5652 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2268,Z6760,Z2268,Z2268⟩,⟨(R u128 Z3196 128),Z7520,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z737,(R Z5008 u120 120),Z737,Z737⟩,⟨(R u65 Z1692 65),(R Z5801 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2423,Z6941,Z2423,Z2423⟩,⟨Z3536,(R Z7727 u111 111),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3827,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R (R Z5350 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,Z6214,Z1946,Z1946⟩,⟨(R u117 Z2744 117),Z7146,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4352 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1174,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1174,Z1174⟩,⟨(R u57 Z2086 57),(R Z6558 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2950 57),Z7419,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4657 u112 112) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5683 u120 120),Z1394,Z1394⟩,⟨(R u77 Z2330 77),Z6820,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),Z7592,(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5038 u112 112) u120 120),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1762 u106 106),(R (R Z5843 u112 112) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6983,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3585,Z7764,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z175,Z3868,Z175,Z175⟩,⟨(R u117 (R u93 Z1069 93) 117),Z5403,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1970,(R Z6338 u111 111),Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z7191,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4438 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R (R Z5620 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2158,Z6658,Z2158,Z2158⟩,⟨(R u57 Z3003 57),Z7447,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R (R Z4908 u32 32) u96 96),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R u93 Z1474 93),(R Z5728 u120 120),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2362,Z6874,Z2362,Z2362⟩,⟨Z3382,(R Z7649 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z882,(R (R Z5124 u32 32) u96 96),Z882,Z882⟩,⟨Z1813,Z5994,Z1813,Z1813⟩,⟨Z2608,(R Z7028 u111 111),Z2608,Z2608⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z891,(R Z5179 u120 120),Z891,Z891⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨Z2623,Z7044,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1093,Z5409,Z1093,Z1093⟩,⟨Z1975,Z6370,Z1975,Z1975⟩,⟨(R u117 Z2788 117),Z7197,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4445 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2194,Z6682,Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z7455,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4937 u91 91),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u93 (R u77 Z1487 77) 93),(R Z5736 u112 112),(R u93 (R u77 Z1487 77) 93),(R u93 (R u77 Z1487 77) 93)⟩,⟨(R u14 Z2367 14),Z6889,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5244 u32 32) u96 96),Z940,Z940⟩,⟨(R u68 Z1859 68),(R Z6090 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z7085,Z2671,Z2671⟩⟩,⟨⟨Z277,(R Z4084 u106 106),Z277,Z277⟩,⟨Z1121,(R (R Z5467 u91 91) u106 106),Z1121,Z1121⟩,⟨Z2016,(R Z6438 u111 111),Z2016,Z2016⟩,⟨(R u117 Z2845 117),Z7243,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,(R (R Z4468 u32 32) u96 96),Z493,Z493⟩,⟨Z1315,(R (R Z5641 u32 32) u96 96),Z1315,Z1315⟩,⟨(R (R Z2240 u111 111) u123 123),Z6739,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3098,(R Z7480 u111 111),Z3098,Z3098⟩⟩,⟨⟨Z714,(R (R Z4990 u32 32) u96 96),Z714,Z714⟩,⟨Z1572,(R (R Z5772 u106 106) u112 112),Z1572,Z1572⟩,⟨Z2411,Z6912,Z2411,Z2411⟩,⟨Z3493,(R Z7694 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z5322 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R Z6158 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2726 53),Z7123,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z329,(R (R Z4262 u32 32) u96 96),Z329,Z329⟩,⟨Z1157,(R (R Z5593 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2053,Z6513,Z2053,Z2053⟩,⟨(R u121 Z2932 121),(R Z7287 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨Z1342,(R Z5664 u106 106),Z1342,Z1342⟩,⟨(R (R Z2291 u106 106) u112 112),Z6784,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3209 u125 125),(R Z7561 u111 111),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z748,(R Z5018 u106 106),Z748,Z748⟩,⟨Z1706,(R Z5807 u120 120),Z1706,Z1706⟩,⟨Z2461,Z6964,Z2461,Z2461⟩,⟨Z3550,Z7739,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z5379 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7155 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4426 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨(R u121 Z2125 121),Z6602,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2955 57),Z7428,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4672 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1418,(R Z5691 u112 112),Z1418,Z1418⟩,⟨Z2351,Z6834,Z2351,Z2351⟩,⟨Z3331,(R Z7602 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z811,(R (R Z5075 u32 32) u96 96),Z811,Z811⟩,⟨Z1787,Z5895,Z1787,Z1787⟩,⟨Z2560,Z6996,Z2560,Z2560⟩,⟨Z3633,(R Z7788 u111 111),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,(R (R (R Z5209 u32 32) u91 91) u96 96),Z899,Z899⟩,⟨(R u4 Z1828 4),Z6042,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z7068,Z2645,Z2645⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3881,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1102,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1102,Z1102⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z7206,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4452 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1270 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,⟨Z3072,Z7461,Z3072,Z3072⟩⟩,⟨⟨(R u14 Z669 14),(R Z4961 u91 91),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u14 Z1517 14),(R (R Z5754 u106 106) u112 112),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6897,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3424,Z7673,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨Z956,(R Z5251 u112 112),Z956,Z956⟩,⟨(R u68 Z1864 68),Z6114,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,(R Z7104 u111 111),Z2694,Z2694⟩⟩,⟨⟨Z289,(R Z4107 u120 120),Z289,Z289⟩,⟨Z1126,(R Z5478 u91 91),Z1126,Z1126⟩,⟨Z2026,Z6466,Z2026,Z2026⟩,⟨(R Z2857 u120 120),Z7252,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z514,(R Z4528 u112 112),Z514,Z514⟩,⟨Z1325,(R (R Z5645 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2245,Z6744,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7486 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z724,Z5000,Z724,Z724⟩,⟨(R u93 Z1595 93),(R Z5777 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2415,Z6933,Z2415,Z2415⟩,⟨Z3501,Z7703,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3792,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5343 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,Z6182,Z1919,Z1919⟩,⟨(R u53 Z2735 53),Z7131,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,Z4309,Z334,Z334⟩,⟨Z1163,(R (R Z5597 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R Z2077 u112 112) u120 120),Z6526,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z2943 121),Z7402,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4608 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R Z5669 u106 106),Z1349,Z1349⟩,⟨Z2295,(R Z6790 u111 111),Z2295,Z2295⟩,⟨(R Z3234 u64 64),Z7574,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z762 14),Z5026,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1734,(R (R Z5819 u112 112) u120 120),Z1734,Z1734⟩,⟨Z2469,Z6972,Z2469,Z2469⟩,⟨Z3569,Z7754,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z5390 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,Z6314,Z1961,Z1961⟩,⟨(R u53 Z2756 53),Z7161,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1186,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1186,Z1186⟩,⟨Z2137,(R Z6618 u111 111),Z2137,Z2137⟩,⟨(R u121 Z2976 121),Z7434,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4693 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,(R Z5718 u112 112),Z1436,Z1436⟩,⟨(R u14 Z2355 14),Z6844,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨Z3351,Z7641,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1793,Z5962,Z1793,Z1793⟩,⟨Z2582,Z7005,Z2582,Z2582⟩,⟨Z3642,Z7821,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R (R Z5236 u32 32) u96 96),Z913,Z913⟩,⟨(R u4 Z1836 4),Z6058,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u123 123),Z7073,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u14 Z243 14),Z3885,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1108,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1108,Z1108⟩,⟨Z2000,Z6410,Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z7223,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1288,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨Z2213,Z6726,Z2213,Z2213⟩,⟨(R u128 Z3089 128),Z7470,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R (R Z4982 u32 32) u96 96),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨(R u93 Z1531 93),(R Z5758 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2403,Z6904,Z2403,Z2403⟩,⟨Z3430,Z7678,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3761,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),Z5263,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z6126,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2714 u120 120),Z7109,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z303,Z4120,Z303,Z303⟩,⟨Z1130,(R Z5494 u91 91),Z1130,Z1130⟩,⟨Z2030,Z6478,Z2030,Z2030⟩,⟨(R Z2883 u64 64),Z7261,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z523,(R (R Z4562 u106 106) u112 112),Z523,Z523⟩,⟨Z1330,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1330,Z1330⟩,⟨Z2264,Z6754,Z2264,Z2264⟩,⟨(R Z3181 u64 64),Z7504,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u77 Z733 77),(R Z5005 u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u1 Z1666 1),Z5793,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2419,Z6937,Z2419,Z2419⟩,⟨Z3530,(R Z7720 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3806,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R (R Z5347 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1937,Z6202,Z1937,Z1937⟩,⟨(R u117 Z2740 117),Z7141,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4330 u91 91) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1167,Z1167⟩,⟨(R (R Z2081 u112 112) u120 120),Z6546,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 Z2947 57),Z7414,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4651 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1359,Z5675,Z1359,Z1359⟩,⟨(R Z2320 u13 13),Z6813,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R (R (R Z3263 u111 111) u123 123) u125 125),Z7584,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨(R u14 Z773 14),Z5033,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1750,Z5837,Z1750,Z1750⟩,⟨(R Z2478 u64 64),Z6977,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,Z7759,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R Z5399 u112 112) u120 120),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1966,Z6330,Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z7168,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4435 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),(R (R Z5617 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨(R u57 Z3000 57),Z7440,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u93 (R u77 Z639 77) 93),(R Z4714 u120 120),(R u93 (R u77 Z639 77) 93),(R u93 (R u77 Z639 77) 93)⟩,⟨(R Z1444 u91 91),Z5723,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2359,(R Z6853 u111 111),Z2359,Z2359⟩,⟨Z3357,Z7646,Z3357,Z3357⟩⟩,⟨⟨Z864,(R (R Z5121 u32 32) u96 96),Z864,Z864⟩,⟨Z1802,Z5982,Z1802,Z1802⟩,⟨Z2601,Z7023,Z2601,Z2601⟩,⟨Z3649,(R Z7837 u111 111),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R (R Z5240 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨(R u68 Z1851 68),Z6077,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,Z7078,Z2667,Z2667⟩⟩,⟨⟨Z264,(R (R Z4070 u32 32) u96 96),Z264,Z264⟩,⟨Z1117,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1117,Z1117⟩,⟨Z2007,Z6425,Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z7234,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4461 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1305,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨Z2230,Z6734,Z2230,Z2230⟩,⟨Z3093,Z7475,Z3093,Z3093⟩⟩,⟨⟨Z710,(R (R Z4986 u32 32) u96 96),Z710,Z710⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5766 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2407,Z6908,Z2407,Z2407⟩,⟨Z3469,(R Z7685 u111 111),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R Z5296 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z6142,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2718 u120 120),(R Z7115 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z316,(R (R Z4202 u32 32) u96 96),Z316,Z316⟩,⟨Z1137,(R (R Z5589 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2038,Z6497,Z2038,Z2038⟩,⟨(R u57 Z2921 57),Z7279,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z541,(R Z4578 u106 106),Z541,Z541⟩,⟨Z1337,Z5654,Z1337,Z1337⟩,⟨Z2276,(R Z6761 u111 111),Z2276,Z2276⟩,⟨(R u128 Z3197 128),Z7525,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z739,Z5010,Z739,Z739⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,Z6942,Z2455,Z2455⟩,⟨Z3538,Z7728,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R (R Z5351 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6218,Z1947,Z1947⟩,⟨(R u117 Z2745 117),Z7147,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4358 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1175,(R (R Z5605 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u57 Z2089 57),Z6562,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2951 57),(R Z7420 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4658 u112 112) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,Z5685,Z1396,Z1396⟩,⟨(R (R Z2342 u111 111) u125 125),Z6823,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z7593,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5040 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1763 u106 106),(R (R Z5848 u112 112) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6988,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3586,Z7782,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3873,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1076,(R Z5404 u120 120),Z1076,Z1076⟩,⟨Z1971,Z6342,Z1971,Z1971⟩,⟨(R u117 Z2784 117),Z7192,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5621 u32 32) u96 96) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2159,(R Z6662 u111 111),Z2159,Z2159⟩,⟨(R u57 Z3010 57),Z7448,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u93 (R u77 Z645 77) 93),Z4921,(R u93 (R u77 Z645 77) 93),(R u93 (R u77 Z645 77) 93)⟩,⟨(R u93 (R u77 Z1476 77) 93),Z5731,(R u93 (R u77 Z1476 77) 93),(R u93 (R u77 Z1476 77) 93)⟩,⟨(R u14 Z2363 14),(R Z6878 u111 111),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3384,Z7650,Z3384,Z3384⟩⟩,⟨⟨Z885,(R (R Z5125 u32 32) u96 96),Z885,Z885⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨Z2609,(R Z7031 u111 111),Z2609,Z2609⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29921 ok29921)
