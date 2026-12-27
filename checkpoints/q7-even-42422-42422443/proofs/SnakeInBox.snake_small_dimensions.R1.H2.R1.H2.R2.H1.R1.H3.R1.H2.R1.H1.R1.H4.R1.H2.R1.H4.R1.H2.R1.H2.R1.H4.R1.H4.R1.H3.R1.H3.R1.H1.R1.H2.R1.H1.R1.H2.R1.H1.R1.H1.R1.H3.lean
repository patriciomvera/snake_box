import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s16624 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 112155958018092) (lf 155659) (lf 155659)) (node (lf 33538393350181) (lf 120958628094008) (lf 33538393350181) (lf 33538393350181)) (lf 66528037642313) (lf 98964972814388)) (node (node (lf 81000833945388945089052676) (lf 98963563135028) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548349) (lf 990910674807488526) (lf 1548349) (lf 1548349)) (lf 3416479) (lf 1134993975837704220)) (node (node (lf 1253401) (lf 123152148201526) (lf 1253401) (lf 1253401)) (node (lf 14564270277) (lf 118757591285786) (lf 14564270277) (lf 14564270277)) (lf 3350935) (lf 6040485916)) (node (node (lf 2080563215) (lf 138546787516494) (lf 2080563215) (lf 2080563215)) (node (lf 103972048106303450790821912) (lf 108864805060676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3424633) (lf 837756397344473118))) (node (node (node (lf 1597587) (lf 1135030259721961516) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 84671790792716) (lf 3691421747) (lf 3691421747)) (lf 8389533805) (lf 112159112200268)) (node (node (lf 2214731791) (lf 98962087002164) (lf 2214731791) (lf 2214731791)) (node (lf 34638576148527) (lf 103364025614356) (lf 34638576148527) (lf 34638576148527)) (lf 3260687) (lf 112155286683676)) (node (node (lf 14563877013) (lf 102260621869114) (lf 14563877013) (lf 14563877013)) (node (lf 120960239378628) (lf 8560181053094384680996) (lf 120960239378628) (lf 120960239378628)) (lf 3244369) (lf 123152148201500)) (node (node (lf 10625756950164884619280) (lf 6845841494) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 6510305311) (lf 9060073500) (lf 86867459080222))) (node (node (node (lf 1237127) (lf 112155958018094) (lf 1237127) (lf 1237127)) (node (lf 103366442524820) (lf 5903633721598635327502) (lf 103366442524820) (lf 103366442524820)) (lf 13651140117477859147826) (lf 8926462036)) (node (node (lf 11879587985) (lf 918836583665713206) (lf 11879587985) (lf 11879587985)) (node (lf 55531042086981) (lf 6789122477532624715798) (lf 55531042086981) (lf 55531042086981)) (lf 3490077) (lf 1135006070465789980)) (node (node (lf 102265185853578) (lf 9298167921729048674362) (lf 102265185853578) (lf 102265185853578)) (node (lf 101553310987325458780586000) (lf 990899681972748336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277151) (lf 86867190317086)) (node (node (lf 810740302977712260) (lf 1026943867054456922) (lf 810740302977712260) (lf 810740302977712260)) (lf 123709890896033) (lf 86870479028254) (lf 1134993975838294046))) (node (node (node (lf 1253521) (lf 138546787303470) (lf 1253521) (lf 1253521)) (node (lf 11511025036863824265240) (lf 8560036925811680657422) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1024123) (lf 8926396518)) (node (node (lf 810731505810817156) (lf 8053702710) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1646665) (lf 114359276273686) (lf 1646665) (lf 1646665)) (lf 3375413) (lf 102262098051100)) (node (node (lf 18144022454287) (lf 6845792334) (lf 18144022454287) (lf 18144022454287)) (node (lf 12544308436063486623812) (lf 12616974396) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3391851) (lf 810734797969588254)) (node (node (lf 3825606697) (lf 1135032458745266276) (lf 3825606697) (lf 3825606697)) (lf 15571132580) (lf 9060335662) (lf 112155286749228)))) (node (node (node (node (lf 1138821) (lf 138546787237932) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 811070) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15638233256) (lf 9060335670)) (node (node (lf 112159649513604) (lf 837768492777685044) (lf 112159649513604) (lf 112159649513604)) (node (lf 33539064438813) (lf 990874391325884436) (lf 33539064438813) (lf 33539064438813)) (lf 3383707) (lf 102258474057756)) (node (node (lf 5972893719) (lf 138546787582006) (lf 5972893719) (lf 5972893719)) (node (lf 15638143177) (lf 990895282852429856) (lf 15638143177) (lf 15638143177)) (lf 3227973) (lf 8053751836)) (node (node (lf 88521357582479) (lf 6845808724) (lf 88521357582479) (lf 88521357582479)) (node (lf 15034163352) (lf 114362497499206) (lf 15034163352) (lf 15034163352)) (lf 3219847) (lf 837756399626174494))) (node (node (node (lf 172037) (lf 1008905279020367918) (lf 172037) (lf 172037)) (node (lf 33538930286629) (lf 8560036924712169029644) (lf 33538930286629) (lf 33538930286629)) (lf 7315693645) (lf 9060401230)) (node (node (lf 3288473613) (lf 98963563397172) (lf 3288473613) (lf 3288473613)) (node (lf 12685090993) (lf 8560181044298291658772) (lf 12685090993) (lf 12685090993)) (lf 3227925) (lf 6040174620)) (node (node (lf 1269787) (lf 102261427191866) (lf 1269787) (lf 1269787)) (node (lf 44535523106831) (lf 96768163708966) (lf 44535523106831) (lf 44535523106831)) (lf 3424597) (lf 125351842578460)) (node (node (lf 123705863954577) (lf 1026943867054456918) (lf 123705863954577) (lf 123705863954577)) (lf 6107619407) (lf 8926167068) (lf 86869472346142))) (node (node (node (lf 204817) (lf 6040436782) (lf 204817) (lf 204817)) (node (lf 34638441930791) (lf 82472901722126) (lf 34638441930791) (lf 34638441930791)) (lf 8121131061) (lf 9060532310)) (node (node (lf 1543675923) (lf 102260621656118) (lf 1543675923) (lf 1543675923)) (node (lf 918844288368394372) (lf 91269531746326) (lf 918844288368394372) (lf 918844288368394372)) (lf 3277089) (lf 5771804700)) (node (node (lf 33537319477275) (lf 112155823816780) (lf 33537319477275) (lf 33537319477275)) (node (lf 123709085556881) (lf 990910677089189936) (lf 123709085556881) (lf 123709085556881)) (lf 3514795) (lf 86869472018462)) (node (node (lf 88858040197222780681601030) (lf 1135030259721961562) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709823778976) (lf 112159112134700) (lf 8053440556))) (node (node (node (lf 1646745) (lf 8053801006) (lf 1646745) (lf 1646745)) (node (lf 1531963) (lf 8560117990604973473806) (lf 1531963) (lf 1531963)) (lf 1711436586065756268) (lf 86864371630108)) (node (node (lf 98966248267908) (lf 123151745450038) (lf 98966248267908) (lf 98966248267908)) (node (lf 7047028807) (lf 720660606935629850) (lf 7047028807) (lf 7047028807)) (lf 3424567) (lf 112155823800348)) (node (node (lf 34636831121431) (lf 6845808718) (lf 34636831121431) (lf 34636831121431)) (node (lf 5973401671) (lf 114361826410556) (lf 5973401671) (lf 5973401671)) (lf 3375473) (lf 9297969747952281223198)) (node (node (lf 11879653543) (lf 138546787516518) (lf 11879653543) (lf 11879653543)) (lf 1612345848116297798) (lf 125353251864622) (lf 123151745204268)))) (node (node (node (node (lf 1138823) (lf 8053751852) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 1802339) (lf 34637904994319) (lf 34637904994319)) (lf 128108407095464) (lf 8926462006)) (node (node (lf 81604190059559036492267526) (lf 918833285802065972) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 68723570810925) (lf 87970862596116) (lf 68723570810925) (lf 68723570810925)) (lf 3260681) (lf 123151745122332)) (node (node (lf 3825475609) (lf 102260353384506) (lf 3825475609) (lf 3825475609)) (node (lf 1679437) (lf 114359947362336) (lf 1679437) (lf 1679437)) (lf 3211591) (lf 6845808668)) (node (node (lf 87971601793166) (lf 7516930132) (lf 87971601793166) (lf 87971601793166)) (node (lf 12765696388194831515674) (lf 118761215164496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3441021) (lf 918821193455861790))) (node (node (node (lf 1220741) (lf 123151745204270) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337380) (lf 990895281510252556) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 62129454063665) (lf 9060614222)) (node (node (lf 5436219409) (lf 1008905279423381556) (lf 5436219409) (lf 5436219409)) (node (lf 12617973936) (lf 1044956069761974292) (lf 12617973936) (lf 12617973936)) (lf 3227927) (lf 8053440540)) (node (node (lf 50031738724379) (lf 1008908577555562554) (lf 50031738724379) (lf 50031738724379)) (node (lf 1712209) (lf 11140579366) (lf 1712209) (lf 1712209)) (lf 3211609) (lf 138546787581980)) (node (node (lf 1335331) (lf 125351842578518) (lf 1335331) (lf 1335331)) (lf 1576312651909808158) (lf 125353251864604) (lf 86868935491614))) (node (node (node (lf 1187975) (lf 138546787237934) (lf 1187975) (lf 1187975)) (node (lf 11437260579666835947558) (lf 84671925010446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7852564565) (lf 125353251864666)) (node (node (lf 10403094675) (lf 112155958018102) (lf 10403094675) (lf 10403094675)) (node (lf 98531217785703672605851654) (lf 7305757412386998288406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3309863) (lf 7516635164)) (node (node (lf 18143888187405) (lf 112157702914124) (lf 18143888187405) (lf 18143888187405)) (node (lf 123159329734800) (lf 127555160834096) (lf 123159329734800) (lf 123159329734800)) (lf 3506533) (lf 86866653462558)) (node (node (lf 1384489) (lf 138546787434586) (lf 1384489) (lf 1384489)) (lf 843875) (lf 125353251864620) (lf 98961684070444))) (node (node (node (lf 1812045835) (lf 1135030259721961518) (lf 1812045835) (lf 1812045835)) (node (lf 94905178124558541550665754) (lf 8560136005003482988558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14020088513050675347516) (lf 86866653331484)) (node (node (lf 84023517438318590189256710) (lf 7516897334) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5973352521) (lf 91269800181786) (lf 5973352521) (lf 5973352521)) (lf 3227961) (lf 5772001308)) (node (node (lf 4228128799) (lf 6845841486) (lf 4228128799) (lf 4228128799)) (node (lf 5839052823) (lf 13288128574) (lf 5839052823) (lf 5839052823)) (lf 3359091) (lf 86867056181278)) (node (node (lf 12416524453) (lf 120956211978260) (lf 12416524453) (lf 12416524453)) (lf 62129454243941) (lf 138547391594542) (lf 102259816349740)))) (node (node (node (node (lf 1204363) (lf 8053768236) (lf 1204363) (lf 1204363)) (node (lf 11142112669538808283150) (lf 990874390789013516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 811051) (lf 1008908580038639674)) (node (node (lf 86871083442310) (lf 98962086936628) (lf 86871083442310) (lf 86871083442310)) (node (lf 16980091067) (lf 8560081965106489327636) (lf 16980091067) (lf 16980091067)) (lf 3244301) (lf 138546786959388)) (node (node (lf 12416393367) (lf 102262098214970) (lf 12416393367) (lf 12416393367)) (node (lf 121510062301381) (lf 990888686051000356) (lf 121510062301381) (lf 121510062301381)) (lf 3457357) (lf 6845841436)) (node (node (lf 53328528793629) (lf 123152819290196) (lf 53328528793629) (lf 53328528793629)) (node (lf 16913244364) (lf 14765719640) (lf 16913244364) (lf 16913244364)) (lf 3383707) (lf 86868935426078))) (node (node (node (lf 188423) (lf 102260621656110) (lf 188423) (lf 188423)) (node (lf 101716973625493) (lf 14765096972) (lf 101716973625493) (lf 101716973625493)) (lf 958563) (lf 123154228576340)) (node (node (lf 14026940559) (lf 1026919678603984948) (lf 14026940559) (lf 14026940559)) (node (lf 4765294659) (lf 6936669408524805292054) (lf 4765294659) (lf 4765294659)) (lf 3162395) (lf 98961684070428)) (node (node (lf 102815008776339) (lf 102262635184186) (lf 102815008776339) (lf 102815008776339)) (node (lf 62128917192783) (lf 101166881374256) (lf 62128917192783) (lf 62128917192783)) (lf 3440987) (lf 837756396002181150)) (node (node (lf 1351717) (lf 138546787434582) (lf 1351717) (lf 1351717)) (lf 6510223393) (lf 8926461980) (lf 86868935524382))) (node (node (node (lf 1187973) (lf 123151745466414) (lf 1187973) (lf 1187973)) (node (lf 66524279136309) (lf 8560009904213916385294) (lf 66524279136309) (lf 66524279136309)) (lf 1693419988130267224) (lf 125353251962980)) (node (node (lf 46732801187861) (lf 6040436790) (lf 46732801187861) (lf 46732801187861)) (node (lf 109964519030918) (lf 1044917583901868054) (lf 109964519030918) (lf 109964519030918)) (lf 3408175) (lf 102259816349724)) (node (node (lf 10478020867438799962132) (lf 112158239801420) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6107603027) (lf 114361557975096) (lf 6107603027) (lf 6107603027)) (lf 3457383) (lf 86868264075294)) (node (node (lf 7046766631) (lf 1026943867859796064) (lf 7046766631) (lf 7046766631)) (lf 57731139018789) (lf 8925921326) (lf 98963563118636))) (node (node (node (lf 10403045515) (lf 918833285130797108) (lf 10403045515) (lf 10403045515)) (node (lf 1540283) (lf 107761669537806) (lf 1540283) (lf 1540283)) (lf 16980345020) (lf 1008893184392282140)) (node (node (lf 711652314142883974) (lf 6845841462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14027399367) (lf 990895282449776666) (lf 14027399367) (lf 14027399367)) (lf 3440955) (lf 7516831772)) (node (node (lf 34636696870927) (lf 123153356161102) (lf 34636696870927) (lf 34636696870927)) (node (lf 66526426882133) (lf 14496235582) (lf 66526426882133) (lf 66526426882133)) (lf 3506547) (lf 86868935229470)) (node (node (lf 15637881001) (lf 11140882470) (lf 15637881001) (lf 15637881001)) (lf 62129454243881) (lf 98964972666932) (lf 102262098051116))))) (node (node (node (node (node (lf 548875) (lf 112158239719468) (lf 548875) (lf 548875)) (node (lf 26941055082509) (lf 12348842040) (lf 26941055082509) (lf 26941055082509)) (lf 66528037642281) (lf 98964972896308)) (node (node (lf 81000834017453136398098436) (lf 7527109350565335220276) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33539064504365) (lf 118756785979406) (lf 33539064504365) (lf 33539064504365)) (lf 3482023) (lf 3087368220)) (node (node (lf 1677910037) (lf 123152819290166) (lf 1677910037) (lf 1677910037)) (node (lf 15638012101) (lf 14765211674) (lf 15638012101) (lf 15638012101)) (lf 3547567) (lf 123151745450012)) (node (node (lf 4228112407) (lf 138546787582030) (lf 4228112407) (lf 4228112407)) (node (lf 103972048137830297584074776) (lf 8560262135479863541828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3449251) (lf 837756397747126302))) (node (node (node (lf 1597603) (lf 125351842578476) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 990879888347234316) (lf 3959857203) (lf 3959857203)) (lf 7584194637) (lf 112159112216652)) (node (node (lf 3288473615) (lf 1008905279020646452) (lf 3288473615) (lf 3288473615)) (node (lf 34638576148511) (lf 9932619796) (lf 34638576148511) (lf 34638576148511)) (lf 3326223) (lf 5234868252)) (node (node (lf 12416458905) (lf 102262098264122) (lf 12416458905) (lf 12416458905)) (node (lf 114362968211596) (lf 118758262374436) (lf 114362968211596) (lf 114362968211596)) (lf 3260753) (lf 123152819290140)) (node (node (lf 10625756950164750401552) (lf 7516930134) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 6510272591) (lf 98964972404764) (lf 1008893184392724510))) (node (node (node (lf 1368199) (lf 1026932871938015278) (lf 1368199) (lf 1368199)) (node (lf 101167217803412) (lf 6789077437138304417806) (lf 101167217803412) (lf 101167217803412)) (lf 8389599349) (lf 8926216278)) (node (node (lf 14027071633) (lf 102259816349750) (lf 14027071633) (lf 14027071633)) (node (lf 97926090784102505085681668) (lf 990879889018322966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3178785) (lf 102258474139676)) (node (node (lf 102264984453258) (lf 102262635364410) (lf 102264984453258) (lf 102264984453258)) (node (lf 101553901350691461298454544) (lf 107763951239216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3318163) (lf 86867458752542)) (node (node (lf 1026913085091496068) (lf 123152148201562) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 123709622460577) (lf 86870479126558) (lf 1134993975838375966))) (node (node (node (lf 1384593) (lf 123151745499182) (lf 1384593) (lf 1384593)) (node (lf 11511308765289750265880) (lf 91268994875406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1007707) (lf 8926462054)) (node (node (lf 83572884127876) (lf 138546787237942) (lf 83572884127876) (lf 83572884127876)) (node (lf 4899528773) (lf 118757322850326) (lf 4899528773) (lf 4899528773)) (lf 3424565) (lf 102262634922012)) (node (node (lf 34636831121435) (lf 8053751886) (lf 34636831121435) (lf 34636831121435)) (node (lf 12544308436063486623764) (lf 107764756545596) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3457387) (lf 6862999530218191224862)) (node (node (lf 7046832169) (lf 1135032458745348196) (lf 7046832169) (lf 7046832169)) (lf 127558718357668) (lf 8926167086) (lf 5637586988)))) (node (node (node (node (lf 1204357) (lf 5772050476) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 13959454800) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 128108407095464) (lf 125353251864630)) (node (node (lf 112159850864772) (lf 8264979113515059462196) (lf 112159850864772) (lf 112159850864772)) (node (lf 68723570860077) (lf 82473304375316) (lf 68723570860077) (lf 68723570860077)) (lf 3178761) (lf 5234851868)) (node (node (lf 2214797333) (lf 918836584336949306) (lf 2214797333) (lf 2214797333)) (node (lf 5302231115) (lf 103364830920736) (lf 5302231115) (lf 5302231115)) (lf 3293509) (lf 6040502300)) (node (node (lf 87421577519247) (lf 7516897364) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564262040) (lf 118760544075846) (lf 14564262040) (lf 14564262040)) (lf 3375485) (lf 837756400163045406))) (node (node (node (lf 303109) (lf 5234933806) (lf 303109) (lf 303109)) (node (lf 33538930286613) (lf 7231916387398939181068) (lf 33538930286613) (lf 33538930286613)) (lf 7315693613) (lf 9060433998)) (node (node (lf 5435957261) (lf 98964100268084) (lf 5435957261) (lf 5435957261)) (node (lf 12685090977) (lf 114359142055956) (lf 12685090977) (lf 12685090977)) (lf 3277077) (lf 123151745138716)) (node (node (lf 32437673631771) (lf 102262098280506) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436465167) (lf 101166210285606) (lf 5436465167) (lf 5436465167)) (lf 3490133) (lf 7517028380)) (node (node (lf 15100813471) (lf 123152819290198) (lf 15100813471) (lf 15100813471)) (lf 6107619359) (lf 8926183452) (lf 1134993975838146590))) (node (node (node (lf 335889) (lf 123151745400878) (lf 335889) (lf 335889)) (node (lf 34638441930775) (lf 5903651735997144842254) (lf 34638441930775) (lf 34638441930775)) (lf 8389566565) (lf 8926396502)) (node (node (lf 1812111379) (lf 1008908577555300406) (lf 1812111379) (lf 1812111379)) (node (lf 1026930679425286276) (lf 96767089967126) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 3326241) (lf 6040240156)) (node (node (lf 15944730714125) (lf 112157031776332) (lf 15944730714125) (lf 15944730714125)) (node (lf 123159329734856) (lf 118759067680816) (lf 123159329734856) (lf 123159329734856)) (lf 3375461) (lf 1134993975837818910)) (node (node (lf 92370185240710) (lf 125351171489882) (lf 92370185240710) (lf 92370185240710)) (lf 123709555343520) (lf 9060335660) (lf 98959670804524))) (node (node (node (lf 1646761) (lf 138546787336238) (lf 1646761) (lf 1646761)) (node (lf 34638710399003) (lf 101164599672846) (lf 34638710399003) (lf 34638710399003)) (lf 14020088513050675347516) (lf 86864505847836)) (node (node (lf 1237015) (lf 6040502326) (lf 1237015) (lf 1237015)) (node (lf 5436416069) (lf 990879889286758426) (lf 5436416069) (lf 5436416069)) (lf 3473719) (lf 1008918473160097820)) (node (node (lf 2214846487) (lf 7516897358) (lf 2214846487) (lf 2214846487)) (node (lf 5973401623) (lf 118759872987196) (lf 5973401623) (lf 5973401623)) (lf 3408241) (lf 837756396002263070)) (node (node (lf 12416524455) (lf 138546787582054) (lf 12416524455) (lf 12416524455)) (lf 1612345848116297766) (lf 8926314542) (lf 7516635180)))) (node (node (node (node (lf 1204359) (lf 123151745466412) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 78074720927756) (lf 34637770711055) (lf 34637770711055)) (lf 893027) (lf 138547391594550)) (node (node (lf 81605370651179753903570950) (lf 918833288083767348) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570810909) (lf 7969732111551181389844) (lf 68723570810909) (lf 68723570810909)) (lf 3293449) (lf 125351036813340)) (node (node (lf 5973155865) (lf 102260621819962) (lf 5973155865) (lf 5973155865)) (node (lf 44535388872717) (lf 14765260832) (lf 44535388872717) (lf 44535388872717)) (lf 3227975) (lf 7516897308)) (node (node (lf 87971601760398) (lf 8053801044) (lf 87971601760398) (lf 87971601760398)) (node (lf 139103322218701) (lf 14765654096) (lf 139103322218701) (lf 139103322218701)) (lf 3473789) (lf 86867190595614))) (node (node (node (lf 1351813) (lf 102259816349742) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337364) (lf 103363488743436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1657386792527921232) (lf 9060679758)) (node (node (lf 9731956877) (lf 1008905280094470196) (lf 9731956877) (lf 9731956877)) (node (lf 12617973920) (lf 14765162516) (lf 12617973920) (lf 12617973920)) (lf 3277079) (lf 138546786975772)) (node (node (lf 50031738740763) (lf 1026922976333479994) (lf 50031738740763) (lf 50031738740763)) (node (lf 53331750412365) (lf 108862791794726) (lf 53331750412365) (lf 53331750412365)) (lf 3227993) (lf 86864505962526)) (node (node (lf 2617548835) (lf 125352379449430) (lf 2617548835) (lf 2617548835)) (lf 1843297) (lf 9060532252) (lf 86869472362526))) (node (node (node (lf 1253511) (lf 5772050478) (lf 1253511) (lf 1253511)) (node (lf 11437260579666835947542) (lf 6789122473134578204686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7852564533) (lf 8926396506)) (node (node (lf 10403111059) (lf 112156226453558) (lf 10403111059) (lf 10403111059)) (node (lf 98531217821732469624815622) (lf 7969840199041750106134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3375405) (lf 8053506076)) (node (node (lf 33537319477269) (lf 112158239785036) (lf 33537319477269) (lf 33537319477269)) (node (lf 123159329702032) (lf 846777889176649784) (lf 123159329702032) (lf 123159329702032)) (lf 3359079) (lf 86867056115742)) (node (node (lf 2751782949) (lf 138546787516506) (lf 2751782949) (lf 2751782949)) (lf 811075) (lf 8926461996) (lf 98961818288172))) (node (node (node (lf 1812062219) (lf 138546787434542) (lf 1812062219) (lf 1812062219)) (node (lf 94905178124558541550600218) (lf 103363622961166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1711436585663037500) (lf 86867055984668)) (node (node (lf 84023517546404981246148614) (lf 8053768246) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7047094345) (lf 96767358402586) (lf 7047094345) (lf 7047094345)) (lf 3309881) (lf 6040436764)) (node (node (lf 17044242358287) (lf 7516930126) (lf 17044242358287) (lf 17044242358287)) (node (lf 12617969311018801217558) (lf 13959299134) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3391859) (lf 86867190399006)) (node (node (lf 15637749925) (lf 10067140630) (lf 15637749925) (lf 15637749925)) (lf 66527500755045) (lf 98964972421172) (lf 102260219002924)))) (node (node (node (node (lf 1335435) (lf 138546787303468) (lf 1335435) (lf 1335435)) (node (lf 1450033) (lf 6493947545257412608012) (lf 1450033) (lf 1450033)) (lf 614443) (lf 1026922978548154426)) (node (node (lf 86871016292486) (lf 98964100202548) (lf 86871016292486) (lf 86871016292486)) (node (lf 139100906021045) (lf 96766955749396) (lf 139100906021045) (lf 139100906021045)) (lf 3162383) (lf 98959536537628)) (node (node (lf 14563877015) (lf 102262635085882) (lf 14563877015) (lf 14563877015)) (node (lf 114912724033677) (lf 96768029491236) (lf 114912724033677) (lf 114912724033677)) (lf 3490125) (lf 7516930076)) (node (node (lf 53328528777233) (lf 1135030259721961556) (lf 53328528777233) (lf 53328528777233)) (node (lf 138553499295948) (lf 127557845188696) (lf 138553499295948) (lf 138553499295948)) (lf 86863432089607) (lf 86869472296990))) (node (node (node (lf 319495) (lf 1008908577555300398) (lf 319495) (lf 319495)) (node (lf 103915996881045) (lf 127552744914956) (lf 103915996881045) (lf 103915996881045)) (lf 811091) (lf 125353251864660)) (node (node (lf 10805715085) (lf 98963563528244) (lf 10805715085) (lf 10805715085)) (node (lf 13356277955) (lf 693636810148102166) (lf 13356277955) (lf 13356277955)) (lf 3195163) (lf 98961818288156)) (node (node (lf 102815008776331) (lf 1135009369000984634) (lf 102815008776331) (lf 102815008776331)) (node (lf 62127843418185) (lf 8560136023695180660784) (lf 62127843418185) (lf 62127843418185)) (lf 3473755) (lf 918821190502809630)) (node (node (lf 55528894308389) (lf 8053981270) (lf 55528894308389) (lf 55528894308389)) (lf 1585320401054597152) (lf 9060679708) (lf 86869472395294))) (node (node (node (lf 1253509) (lf 6845808686) (lf 1253509) (lf 1253509)) (node (lf 66524279136297) (lf 87970459942926) (lf 66524279136297) (lf 66524279136297)) (lf 1693419988130267192) (lf 125353252028516)) (node (node (lf 83417800140907063963435012) (lf 123151745400886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 109964519030918) (lf 10066837526) (lf 109964519030918) (lf 109964519030918)) (lf 3440943) (lf 102260219002908)) (node (node (lf 10478020865789331144716) (lf 112158239834188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6107619411) (lf 118759604551736) (lf 6107619411) (lf 6107619411)) (lf 3539303) (lf 86868935163934)) (node (node (lf 3288670245) (lf 123152819339360) (lf 3288670245) (lf 3288670245)) (lf 107598678076773038304280644) (lf 9060139054) (lf 98964099989548))) (node (node (node (lf 1155085) (lf 98961281433652) (lf 1155085) (lf 1155085)) (node (lf 12617998490) (lf 7969885230639977381902) (lf 12617998490) (lf 12617998490)) (lf 16980345020) (lf 86868263944220)) (node (node (lf 83573018345606) (lf 7516930102) (lf 83573018345606) (lf 83573018345606)) (node (lf 14564270279) (lf 103364428267546) (lf 14564270279) (lf 14564270279)) (lf 3473723) (lf 8053702684)) (node (node (lf 2080595983) (lf 8053899342) (lf 2080595983) (lf 2080595983)) (node (lf 66526963769431) (lf 1802302) (lf 66526963769431) (lf 66526963769431)) (lf 3252619) (lf 86869472100382)) (node (node (lf 3154485291) (lf 11811971120) (lf 3154485291) (lf 3154485291)) (lf 66527500754985) (lf 98964972683316) (lf 102262634922028))))) (node (node (node (node (node (lf 286739) (lf 5772001324) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 12617277500) (lf 33538393350157) (lf 33538393350157)) (lf 108807456308923179341512744) (lf 98964972961844)) (node (node (lf 79174300680324) (lf 837768491972378676) (lf 79174300680324) (lf 79174300680324)) (node (lf 33539064504349) (lf 14765113358) (lf 33539064504349) (lf 33539064504349)) (lf 3514795) (lf 98959536521244)) (node (node (lf 2214797335) (lf 1135030259721961526) (lf 2214797335) (lf 2214797335)) (node (lf 14564335817) (lf 127553684439066) (lf 14564335817) (lf 14564335817)) (lf 3178821) (lf 6845792284)) (node (node (lf 88521357615255) (lf 6040502356) (lf 88521357615255) (lf 88521357615255)) (node (lf 15034163400) (lf 127556503011396) (lf 15034163400) (lf 15034163400)) (lf 3473785) (lf 837756397881344030))) (node (node (node (lf 7158066364012550996100) (lf 8053981228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 87970325725196) (lf 3959873587) (lf 3959873587)) (lf 7584194605) (lf 112159112429644)) (node (node (lf 5435957263) (lf 1026919677798563892) (lf 5435957263) (lf 5435957263)) (node (lf 34638576082975) (lf 7969876226739257507860) (lf 34638576082975) (lf 34638576082975)) (lf 3178773) (lf 5637521436)) (node (node (lf 14563942553) (lf 102260621885498) (lf 14563942553) (lf 14563942553)) (node (lf 990906280989720716) (lf 127554355527716) (lf 990906280989720716) (lf 990906280989720716)) (lf 3342673) (lf 1135030259721961500)) (node (node (lf 10805829785) (lf 8053801046) (lf 10805829785) (lf 10805829785)) (lf 6510272543) (lf 9060139036) (lf 86868264386590))) (node (node (node (lf 1630343) (lf 5637783598) (lf 1630343) (lf 1630343)) (node (lf 103366241058964) (lf 7305586271203111387150) (lf 103366241058964) (lf 103366241058964)) (lf 8121131109) (lf 9060434006)) (node (node (lf 14027202705) (lf 102260219002934) (lf 14027202705) (lf 14027202705)) (node (lf 97926681079912863791333380) (lf 8560009908611962896406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3211553) (lf 112155286749212)) (node (node (lf 18143888236565) (lf 1135009369001164858) (lf 18143888236565) (lf 18143888236565)) (node (lf 101553901350691461164236816) (lf 108863462883376) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3342687) (lf 86868264058910)) (node (node (lf 1026919682362613892) (lf 123152819290202) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1013430876934635680) (lf 8925921324) (lf 1134993975838441502))) (node (node (node (lf 1646737) (lf 6845841454) (lf 1646737) (lf 1646737)) (node (lf 12416622761) (lf 8560081961807954444302) (lf 12416622761) (lf 12416622761)) (lf 1007675) (lf 138547391594598)) (node (node (lf 810731505810817156) (lf 5772050486) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5436416071) (lf 14765178902) (lf 5436416071) (lf 5436416071)) (lf 3473717) (lf 1135009369000722460)) (node (node (lf 2214846491) (lf 138546787287118) (lf 2214846491) (lf 2214846491)) (node (lf 12544308434414017740820) (lf 7969885255928744820796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3539307) (lf 810734799982854174)) (node (node (lf 7046897705) (lf 1135032458745413732) (lf 7046897705) (lf 7046897705)) (lf 15369535652) (lf 9060401198) (lf 5771804716)))) (node (node (node (node (lf 1335429) (lf 6040485932) (lf 1335429) (lf 1335429)) (node (lf 34637904994343) (lf 120960775381080) (lf 34637904994343) (lf 34637904994343)) (lf 128108407095464) (lf 8926314550)) (node (node (lf 1171471) (lf 837768494254080052) (lf 1171471) (lf 1171471)) (node (lf 68723570860061) (lf 84672327663636) (lf 68723570860061) (lf 68723570860061)) (lf 3211529) (lf 5637505052)) (node (node (lf 3825410069) (lf 918836584605384762) (lf 3825410069) (lf 3825410069)) (node (lf 6107537483) (lf 1044923081460006944) (lf 6107537483) (lf 6107537483)) (lf 3342661) (lf 123151745466396)) (node (node (lf 720663361889681550) (lf 123151745499220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 123159866572952) (lf 14765572166) (lf 123159866572952) (lf 123159866572952)) (lf 3391869) (lf 9297996769550045495326))) (node (node (node (lf 565253) (lf 5771804718) (lf 565253) (lf 565253)) (node (lf 31339638464533) (lf 8560081960708442816524) (lf 31339638464533) (lf 31339638464533)) (lf 8389500973) (lf 9060532302)) (node (node (lf 3288604689) (lf 1008905279020679220) (lf 3288604689) (lf 3288604689)) (node (lf 12685025441) (lf 8560262109091584475156) (lf 12685025441) (lf 12685025441)) (lf 3162391) (lf 6845480988)) (node (node (lf 50029859676187) (lf 102262635151418) (lf 50029859676187) (lf 50029859676187)) (node (lf 43435743043599) (lf 990895283255083046) (lf 43435743043599) (lf 43435743043599)) (lf 3424599) (lf 8053899292)) (node (node (lf 15100813465) (lf 123153356161110) (lf 15100813465) (lf 15100813465)) (lf 6107553823) (lf 123154228576284) (lf 86867459096606))) (node (node (node (lf 598033) (lf 7516831790) (lf 598033) (lf 598033)) (node (lf 31339772698647) (lf 693632412101591054) (lf 31339772698647) (lf 31339772698647)) (lf 8389566549) (lf 9060679766)) (node (node (lf 1812127763) (lf 1135009369000722486) (lf 1812127763) (lf 1812127763)) (node (lf 56630687948871) (lf 101165136543766) (lf 56630687948871) (lf 56630687948871)) (lf 3195173) (lf 123151745204252)) (node (node (lf 33537051025429) (lf 112155958083660) (lf 33537051025429) (lf 33537051025429)) (node (lf 1008921229187940496) (lf 1044956071641022512) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3391845) (lf 86865042849822)) (node (node (lf 11275657350) (lf 7517028442) (lf 11275657350) (lf 11275657350)) (lf 1013430876934635680) (lf 8926167084) (lf 837768490630152236))) (node (node (node (lf 7379454317793767374980) (lf 123152148201518) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34638576050203) (lf 846754799432466446) (lf 34638576050203) (lf 34638576050203)) (lf 1711436586065756220) (lf 86865042718748)) (node (node (lf 47832447049751) (lf 123151745466422) (lf 47832447049751) (lf 47832447049751)) (node (lf 5973286981) (lf 87971265249306) (lf 5973286981) (lf 5973286981)) (lf 3522871) (lf 112158239719452)) (node (node (lf 34636831121423) (lf 8053768270) (lf 34636831121423) (lf 34636831121423)) (node (lf 48934106488855) (lf 14765490236) (lf 48934106488855) (lf 48934106488855)) (lf 3457393) (lf 918821190502891550)) (node (node (lf 15637749927) (lf 138546787582064) (lf 15637749927) (lf 15637749927)) (lf 1612345298024710182) (lf 8926396462) (lf 138546787041324)))) (node (node (node (node (lf 1335431) (lf 6845808684) (lf 1335431) (lf 1335431)) (node (lf 11142112670088899674150) (lf 990873291277369356) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 892971) (lf 102263641718842)) (node (node (lf 711647915559436422) (lf 98961684283444) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 68723570745373) (lf 90169885884436) (lf 68723570745373) (lf 68723570745373)) (lf 3326217) (lf 7516553244)) (node (node (lf 10268893333) (lf 1008908577555464250) (lf 10268893333) (lf 10268893333)) (node (lf 12249124497688531386380) (lf 127554087092256) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3260743) (lf 8053768220)) (node (node (lf 87421510402190) (lf 138546787336276) (lf 87421510402190) (lf 87421510402190)) (node (lf 15034196172) (lf 127557308317776) (lf 15034196172) (lf 15034196172)) (lf 3506557) (lf 1026907583170592798))) (node (node (node (lf 1613957) (lf 102260219002926) (lf 1613957) (lf 1613957)) (node (lf 93091568025196665124454420) (lf 9395748876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1657386792527921200) (lf 138547525812302)) (node (node (lf 10805715087) (lf 9298167918430513791028) (lf 10805715087) (lf 10805715087)) (node (lf 12617908384) (lf 127553281785876) (lf 12617908384) (lf 12617908384)) (lf 3293463) (lf 98959670804508)) (node (node (lf 85231410240267290920763402) (lf 102261427224634) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62127843434573) (lf 114360350015526) (lf 62127843434573) (lf 62127843434573)) (lf 3342681) (lf 810734797835304990)) (node (node (lf 11208532131) (lf 7517028438) (lf 11208532131) (lf 11208532131)) (lf 6510288977) (lf 8926396444) (lf 1134993975838162974))) (node (node (node (lf 1384583) (lf 6040485934) (lf 1384583) (lf 1384583)) (node (lf 1515577) (lf 720654009865863182) (lf 1515577) (lf 1515577)) (lf 7852433461) (lf 8926462042)) (node (node (lf 1220629) (lf 5637783606) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848774) (lf 103364159832086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3457325) (lf 138546787041308)) (node (node (lf 33537319477261) (lf 112157031841868) (lf 33537319477261) (lf 33537319477261)) (node (lf 1008921229187940496) (lf 103366441533496) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3408231) (lf 86867190333470)) (node (node (lf 3288670247) (lf 138546787582042) (lf 3288670247) (lf 3288670247)) (lf 811043) (lf 138547391594540) (lf 1008905279020367916))) (node (node (node (lf 9597722763) (lf 8053981230) (lf 9597722763) (lf 9597722763)) (node (lf 94905178115550791936065562) (lf 1044913185855356942) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 2072796) (lf 86867190202396)) (node (node (lf 84023517546408279848181766) (lf 138546787303478) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7047159881) (lf 101165404979226) (lf 7047159881) (lf 7047159881)) (lf 3359035) (lf 123151745400860)) (node (node (lf 34636696870935) (lf 8053801038) (lf 34636696870935) (lf 34636696870935)) (node (lf 1777753) (lf 120960775290942) (lf 1777753) (lf 1777753)) (lf 3424627) (lf 86867458834462)) (node (node (lf 12416589993) (lf 828747000475746330) (lf 12416589993) (lf 12416589993)) (lf 66528037642343) (lf 837768495663366196) (lf 102260621656108)))) (node (node (node (node (lf 1597579) (lf 8053801004) (lf 1597579) (lf 1597579)) (node (lf 62125695688749) (lf 6789095450437302304780) (lf 62125695688749) (lf 62125695688749)) (lf 13355992207900459745322) (lf 102263507845178)) (node (node (lf 1187857) (lf 98962086985780) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 101165002326036) (lf 16980091061) (lf 16980091061)) (lf 3211535) (lf 3624255516)) (node (node (lf 10805780629) (lf 1135009369000886330) (lf 10805780629) (lf 10805780629)) (node (lf 121510062301325) (lf 101166076067876) (lf 121510062301325) (lf 121510062301325)) (lf 3178833) (lf 8053800988)) (node (node (lf 10625473221738958618640) (lf 7517028436) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6510305367) (lf 15571058792) (lf 6510305367) (lf 6510305367)) (lf 8925839388) (lf 1134993975838097438))) (node (node (node (lf 581639) (lf 102262098051118) (lf 581639) (lf 581639)) (node (lf 846777897163456660) (lf 8559955861018387841038) (lf 846777897163456660) (lf 846777897163456660)) (lf 811059) (lf 125351037140999)) (node (node (lf 11879456909) (lf 98964100481076) (lf 11879456909) (lf 11879456909)) (node (lf 13289160899) (lf 990876590483390486) (lf 13289160899) (lf 13289160899)) (lf 3244315) (lf 98963563118620)) (node (node (lf 86871821664394) (lf 1008908577958264890) (lf 86871821664394) (lf 86871821664394)) (node (lf 62128917192781) (lf 103365904662576) (lf 62128917192781) (lf 62128917192781)) (lf 3490139) (lf 86866653446174)) (node (node (lf 55528894341157) (lf 138546787516502) (lf 55528894341157) (lf 55528894341157)) (lf 123709890961617) (lf 86870478929950) (lf 1134993975838195742))) (node (node (node (lf 1384581) (lf 7516897326) (lf 1384581) (lf 1384581)) (node (lf 66524279136281) (lf 8560027918612425900046) (lf 66524279136281) (lf 66524279136281)) (lf 1693419988130136120) (lf 125352379449351)) (node (node (lf 83418980732527781374738436) (lf 6845743158) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13423403142) (lf 7674737329858134196246) (lf 13423403142) (lf 13423403142)) (lf 3457327) (lf 102260353220636)) (node (node (lf 1302559) (lf 5772050510) (lf 1302559) (lf 1302559)) (node (lf 48933972369429) (lf 14765457464) (lf 48933972369429) (lf 48933972369429)) (lf 3309929) (lf 86869472034846)) (node (node (lf 3825541157) (lf 1135030259722010720) (lf 3825541157) (lf 3825541157)) (lf 128108474179749) (lf 102263507337262) (lf 1135006070465789996))) (node (node (node (lf 42334217805837) (lf 98962086740020) (lf 42334217805837) (lf 42334217805837)) (node (lf 12617998490) (lf 108861181181966) (lf 12617998490) (lf 12617998490)) (lf 3162371) (lf 86868935032860)) (node (node (lf 86871620378758) (lf 8053801014) (lf 86871620378758) (lf 86871620378758)) (node (lf 15638012103) (lf 10335272986) (lf 15638012103) (lf 15638012103)) (lf 3506491) (lf 138546787237916)) (node (node (lf 4228112411) (lf 138546787434574) (lf 4228112411) (lf 4228112411)) (node (lf 66526963769429) (lf 15570108478) (lf 66526963769429) (lf 66526963769429)) (lf 3375481) (lf 1134993975837900830)) (node (node (lf 3959791659) (lf 11812167728) (lf 3959791659) (lf 3959791659)) (lf 66528037642341) (lf 1008905281503756340) (lf 1135009369000722476))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8053702700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124849165) (lf 12617474108) (lf 33538124849165) (lf 33538124849165)) (lf 15638233288) (lf 102263507337270)) (node (node (lf 918813498284261508) (lf 837768492509249588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 68723570860085) (lf 127552879132686) (lf 68723570860085) (lf 68723570860085)) (lf 3547567) (lf 3624239132)) (node (node (lf 3825410071) (lf 8053981238) (lf 3825410071) (lf 3825410071)) (node (lf 15638077641) (lf 96767761055776) (lf 15638077641) (lf 15638077641)) (lf 3195205) (lf 7516880924)) (node (node (lf 88521357615247) (lf 123151745466452) (lf 88521357615247) (lf 88521357615247)) (node (lf 123159866572952) (lf 7969930297422576746566) (lf 123159866572952) (lf 123159866572952)) (lf 3187075) (lf 837756398149779486))) (node (node (node (lf 106501) (lf 138546787581996) (lf 106501) (lf 106501)) (node (lf 1482805) (lf 90169349013516) (lf 1482805) (lf 1482805)) (lf 8389501029) (lf 112159112495180)) (node (node (lf 2214731789) (lf 98962892308532) (lf 2214731789) (lf 2214731789)) (node (lf 34638307647519) (lf 8560172037099036901396) (lf 34638307647519) (lf 34638307647519)) (lf 3195157) (lf 5771739164)) (node (node (lf 14564139161) (lf 1008908577555529786) (lf 14564139161) (lf 14564139161)) (node (lf 5436465223) (lf 8560081975002093977638) (lf 5436465223) (lf 5436465223)) (lf 3375445) (lf 125351171489820)) (node (node (lf 10805829777) (lf 138546787336278) (lf 10805829777) (lf 10805829777)) (lf 6510207007) (lf 112159112134684) (lf 86868935475230))) (node (node (node (lf 139269) (lf 5772001326) (lf 139269) (lf 139269)) (node (lf 31339772796967) (lf 990874390923231246) (lf 31339772796967) (lf 31339772796967)) (lf 8121131093) (lf 125351037157383)) (node (node (lf 1204243) (lf 102260353220662) (lf 1204243) (lf 1204243)) (node (lf 97926681115943860034904068) (lf 87970996813846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 3244321) (lf 5234933788)) (node (node (lf 18143888236557) (lf 1135009369001230394) (lf 18143888236557) (lf 18143888236557)) (node (lf 123709085556937) (lf 114361021104176) (lf 123709085556937) (lf 123709085556937)) (lf 3490145) (lf 86868935147550)) (node (node (lf 56628540203047) (lf 123153356161114) (lf 56628540203047) (lf 56628540203047)) (lf 123709823844512) (lf 102263507337260) (lf 5771739180))) (node (node (node (lf 1384601) (lf 7516930094) (lf 1384601) (lf 1384601)) (node (lf 101716906541208) (lf 96766553096206) (lf 101716906541208) (lf 101716906541208)) (lf 2072701) (lf 138547391594608)) (node (node (lf 98966046916740) (lf 6040485942) (lf 98966046916740) (lf 98966046916740)) (node (lf 5973286983) (lf 127553416003606) (lf 5973286983) (lf 5973286983)) (lf 3506485) (lf 112155421147164)) (node (node (lf 18144022421519) (lf 6040502350) (lf 18144022421519) (lf 18144022421519)) (node (lf 48934106587207) (lf 108864268189756) (lf 48934106587207) (lf 48934106587207)) (lf 3285391) (lf 810734801861902366)) (node (node (lf 11342766245) (lf 8053981286) (lf 11342766245) (lf 11342766245)) (lf 57731273252903) (lf 8926216238) (lf 6040240172)))) (node (node (node (node (lf 1597573) (lf 7516880940) (lf 1597573) (lf 1597573)) (node (lf 26941189316623) (lf 14496325720) (lf 26941189316623) (lf 26941189316623)) (lf 15638003880) (lf 8926396470)) (node (node (lf 43433863667727) (lf 9297996781644673400884) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661785629) (lf 990879888884105236) (lf 33538661785629) (lf 33538661785629)) (lf 3227913) (lf 5771722780)) (node (node (lf 5972893717) (lf 102260219166778) (lf 5972893717) (lf 5972893717)) (node (lf 6107553867) (lf 10737926176) (lf 6107553867) (lf 6107553867)) (lf 3162439) (lf 125351037157404)) (node (node (lf 87971601793174) (lf 6845841492) (lf 87971601793174) (lf 87971601793174)) (node (lf 123159866572952) (lf 127556637229126) (lf 123159866572952) (lf 123159866572952)) (lf 3416479) (lf 918821191039942686))) (node (node (node (lf 1155205) (lf 6040240174) (lf 1155205) (lf 1155205)) (node (lf 33538661720085) (lf 96766418878476) (lf 33538661720085) (lf 33538661720085)) (lf 7315497005) (lf 8926396494)) (node (node (lf 5436088337) (lf 98964100300852) (lf 5436088337) (lf 5436088337)) (node (lf 12416589985) (lf 118757188632596) (lf 12416589985) (lf 12416589985)) (lf 3211543) (lf 7516569628)) (node (node (lf 32437539397643) (lf 1135009369000951866) (lf 32437539397643) (lf 32437539397643)) (node (lf 5302181903) (lf 103365233573926) (lf 5302181903) (lf 5302181903)) (lf 3178841) (lf 138546787516444)) (node (node (lf 1008894837821472912) (lf 125351171489878) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 5839118367) (lf 123151744991239) (lf 86868264402974))) (node (node (node (lf 79791760605869320014184452) (lf 8053702702) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34638307581975) (lf 990876589946519566) (lf 34638307581975) (lf 34638307581975)) (lf 8389566517) (lf 138547525812310)) (node (node (lf 10134659219) (lf 112155421147190) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 846759197478977558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162407) (lf 6845546524)) (node (node (lf 33537051025421) (lf 112156226519116) (lf 33537051025421) (lf 33537051025421)) (node (lf 114912656949392) (lf 14765391920) (lf 114912656949392) (lf 114912656949392)) (lf 3457381) (lf 837756396002197534)) (node (node (lf 11208507526) (lf 8053899354) (lf 11208507526) (lf 11208507526)) (lf 827491) (lf 8926183468) (lf 98961281417260))) (node (node (node (lf 1006739467) (lf 123152819290158) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665770) (lf 990895281644470286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1711436586065690684) (lf 837756396002066460)) (node (node (lf 84022336846697872777953286) (lf 6845808694) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7047028805) (lf 90170288537626) (lf 7047028805) (lf 7047028805)) (lf 3178809) (lf 5637783580)) (node (node (lf 2214846479) (lf 138546787303502) (lf 2214846479) (lf 2214846479)) (node (lf 5839151127) (lf 127555966140476) (lf 5839151127) (lf 5839151127)) (lf 3482023) (lf 86866653528094)) (node (node (lf 11879653541) (lf 693635713119502356) (lf 11879653541) (lf 11879653541)) (lf 1908841) (lf 8926461998) (lf 918836583665713196)))) (node (node (node (node (lf 1597575) (lf 7516897324) (lf 1597575) (lf 1597575)) (node (lf 11142112670088899674126) (lf 81373255860236) (lf 11142112670088899674126) (lf 11142112670088899674126)) (lf 811083) (lf 102263507550266)) (node (node (lf 79174434898054) (lf 98961818501172) (lf 79174434898054) (lf 79174434898054)) (node (lf 12685107381) (lf 91269397528596) (lf 12685107381) (lf 12685107381)) (lf 3195149) (lf 8053424156)) (node (node (lf 10805780631) (lf 102261427126330) (lf 10805780631) (lf 10805780631)) (node (lf 12249124496039062568972) (lf 8560036937906308562980) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3342663) (lf 123151745499164)) (node (node (lf 1318945) (lf 123152148201556) (lf 1318945) (lf 1318945)) (node (lf 16913268957) (lf 1044956074325377112) (lf 16913268957) (lf 16913268957)) (lf 3539325) (lf 86868264337438))) (node (node (node (lf 122887) (lf 102260353220654) (lf 122887) (lf 122887)) (node (lf 103916265447573) (lf 114358605185036) (lf 103916265447573) (lf 103916265447573)) (lf 1657386792527724592) (lf 8926216276)) (node (node (lf 11879456911) (lf 1026919677932896308) (lf 11879456911) (lf 11879456911)) (node (lf 12349472928) (lf 5903651740395191353366) (lf 12349472928) (lf 12349472928)) (lf 3326231) (lf 837768490630152220)) (node (node (lf 85232590831888008332066826) (lf 102262098313274) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 53331750412361) (lf 127554489745446) (lf 53331750412361) (lf 53331750412361)) (lf 3359067) (lf 86865042833438)) (node (node (lf 11141415075) (lf 8053899350) (lf 11141415075) (lf 11141415075)) (lf 6510288929) (lf 9060614172) (lf 86868264435742))) (node (node (node (lf 1646727) (lf 6040502318) (lf 1646727) (lf 1646727)) (node (lf 31339772813353) (lf 990879888481452046) (lf 31339772813353) (lf 31339772813353)) (lf 66527500640313) (lf 125353251881060)) (node (node (lf 46731190509587) (lf 5772001334) (lf 46731190509587) (lf 46731190509587)) (node (lf 109964519030918) (lf 120956345892886) (lf 109964519030918) (lf 109964519030918)) (lf 3359023) (lf 918836583665713180)) (node (node (lf 33537050976269) (lf 112157702930508) (lf 33537050976269) (lf 33537050976269)) (node (lf 5839167571) (lf 12348538936) (lf 5839167571) (lf 5839167571)) (lf 3424615) (lf 86867458768926)) (node (node (lf 3825541159) (lf 1026943867188707424) (lf 3825541159) (lf 3825541159)) (lf 1876069) (lf 98964972404782) (lf 98962892029996))) (node (node (node (lf 10403029131) (lf 138546787581998) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124557991190806554) (lf 9529966606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2072764) (lf 86867458637852)) (node (node (lf 84023517546408279781031942) (lf 123151745499190) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13490512069) (lf 846761396502233114) (lf 13490512069) (lf 13490512069)) (lf 3391803) (lf 6845743132)) (node (node (lf 2080595991) (lf 138546787336270) (lf 2080595991) (lf 2080595991)) (node (lf 53332287348821) (lf 1044953867785797694) (lf 53332287348821) (lf 53332287348821)) (lf 3473779) (lf 86868264140830)) (node (node (lf 15637815465) (lf 10738229280) (lf 15637815465) (lf 15637815465)) (lf 62129454243913) (lf 918833288956182580) (lf 1008908577555300396)))) (node (node (node (node (lf 1335443) (lf 138546787336236) (lf 1335443) (lf 1335443)) (node (lf 11879645328) (lf 990876589812301836) (lf 11879645328) (lf 11879645328)) (lf 7584194661) (lf 1135009369605242938)) (node (node (lf 1140973581) (lf 98964100251700) (lf 1140973581) (lf 1140973581)) (node (lf 138551150198964) (lf 990895282047123476) (lf 138551150198964) (lf 138551150198964)) (lf 3244303) (lf 102258474074140)) (node (node (lf 12416393365) (lf 102260353433658) (lf 12416393365) (lf 12416393365)) (node (lf 121509793800333) (lf 103365099356196) (lf 121509793800333) (lf 121509793800333)) (lf 3211601) (lf 138546787336220)) (node (node (lf 87046200935750735069642768) (lf 123151745499222) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6510305359) (lf 8925855772) (lf 86867190644766))) (node (node (node (lf 1171591) (lf 112155421147182) (lf 1171591) (lf 1171591)) (node (lf 103366442524836) (lf 5682272792713718054926) (lf 103366442524836) (lf 103366442524836)) (lf 679987) (lf 8926396500)) (node (node (lf 14026940557) (lf 1135006070466281524) (lf 14026940557) (lf 14026940557)) (node (lf 1613893) (lf 84672461881366) (lf 1613893) (lf 1613893)) (lf 3277083) (lf 98964099989532)) (node (node (lf 102265185853586) (lf 1008908578629353530) (lf 102265185853586) (lf 102265185853586)) (node (lf 62128917192721) (lf 11811668016) (lf 62128917192721) (lf 62128917192721)) (lf 3539291) (lf 86867056099358)) (node (node (lf 88255274414891845003001860) (lf 138546787582038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 123709890961569) (lf 86870478995486) (lf 86869472493598))) (node (node (node (lf 1646725) (lf 8053768238) (lf 1646725) (lf 1646725)) (node (lf 66524279119913) (lf 90169483231246) (lf 66524279119913) (lf 66524279119913)) (lf 13872496542763149099064) (lf 1135032459349426276)) (node (node (lf 83418980840614172431630340) (lf 7516831798) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 13356253318) (lf 108861718052886) (lf 13356253318) (lf 13356253318)) (lf 3522863) (lf 102260621656092)) (node (node (lf 18144022454295) (lf 6040485966) (lf 18144022454295) (lf 18144022454295)) (node (lf 48933972254741) (lf 120958896029756) (lf 48933972254741) (lf 48933972254741)) (lf 3359083) (lf 1134993975837835294)) (node (node (lf 7046766629) (lf 1135030259722092640) (lf 7046766629) (lf 7046766629)) (lf 15571132612) (lf 112159112134702) (lf 102258474139692))) (node (node (node (lf 80999653353768227677749252) (lf 1008905279020384308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532058) (lf 114358739402766) (lf 1532058) (lf 1532058)) (lf 3195139) (lf 86869471903772)) (node (node (lf 86871553228934) (lf 138546787336246) (lf 86871553228934) (lf 86871553228934)) (node (lf 14027399365) (lf 114359544709146) (lf 14027399365) (lf 14027399365)) (lf 3522875) (lf 5772050460)) (node (node (lf 34636696838159) (lf 8053981262) (lf 34636696838159) (lf 34636696838159)) (node (lf 103971162662587912732344344) (lf 8560181070686570725444) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3408249) (lf 7527109338470707314718)) (node (node (lf 3959808043) (lf 120958627897400) (lf 3959808043) (lf 3959808043)) (lf 62129454227497) (lf 1026919680013271092) (lf 112155823800364))))))
set_option maxRecDepth 524288 in
private def p16624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30be05a8098985b129c2574c2b8166022a614c0d90465309e1108c14984b077c2484c23888611b218bc30d062d308606c836484a708841294c1f844215d260ec29d08ed208e213842d1045306e2168468983310b414a8208982f045407c44eb838e13d42758250982b0f442ba4c138526113c2364c118926162a279c4f30339303e1128270928b046c07e483d854e0a8c41e48bf981e22fc1428944981f0a4c146888c981b07ac0e64c0b80c6019c0d74c09825609c2603c22304e93016213844b08d1300e14b8278980311542ba4bff8a0614825fec39308e91de60af8ada8a1b237c47d83ad0ef10b0e161850d009d2fee2c684590a4615f25fcc5590b192fd6240857e97bf046407c4bd5888a0fcc22d409b80f2026a5e4c3f30aef10a42bb4bb1885a11aa5d2c0f3095a11fa549c07901291f261b0852b0aa116665e382728b1f02e404c4589818606ba2c3c37d01b206f4549458394b605a45244581832e0ada2bdc0d301f115e6223837d08b115de16083da8ae302dc04c456f86f2116220ac461082915b61868bb08acf11945d2456580722f7a0fac1f517a9154e1508bc884e7119413943db879e0f6a06dc02901b50fa61e883e8837f00ac0df42c5805a0b12161c02d058501fe013807e8103009c0404083804e020a079c03901e503c601c80f081ef00e407b40f5807203d2077c03901dd037e01480de812300dc0484093806e024a0e4c03b03910b1e01682c681bb00a406e454d88ca1f22168c03d05a10b4e01e82d2859f00f416742d5807a0b521f5c3d107d515262c7854c8927166424945238b32154a250c567094114562b385228a27159c28a45098af61422258c57b096112a62bd84a88a0715ec28944ed8a0613b2295c5490a55146e2a4851a8983152426045618ade15822aec56f0ad915162c1858089c7160c27145298b0614a2280c5010a891436280850c8a6b140429a45258a02149228bc5010a2d150e2a1855c89a3150c26840078b12001a283c5890a0d12ee2c484ba88fb161c23e44cf8b0e133a220c579088112562bb8440892715c4220441d8aca1072027c495009d1236249804e89171234027447f8916013a003c47f000d09be232826e84ef119413b427188ca09c213ac46504e911a6230846888df1184237439188c60e425e1c04117850b6602282d881ff010407f41c383ce070a16dc03105b5008e0f6802281c300c40704ba380ee02120e5c0430395073e02181ce85bf011416f42d7808a0b5a16ec04505b9073602181cc811300bc04440e78062039a071c03101c5025e01f8096813700fc04d40fb808203ea07ec04101f9026601f8098812b00fc04a4087805e021a045c02f0115039601880e481f3010407c40e9806203a20e0c0330381071601981c4859300d416442cb806a0b2a513c461174508162308bf4840308141008a2688fb11f4003421997ce08625fbc1c707ea2cda5fac46308ca24ea5f9ca77041e2cc25f8caf3028e28ba5f7caeb158605cc52b447188c211c227ac3d1038e0faa244c48909e9136e26d821497db112c213846b88c211aa272c4e509ab15bc26a446d88c211b25f5ca91144a052c576447188e213d25f4c46503fe0a841374be789ba13ea5d6cbad0881135e2cc84d6970b00d45c2454f8ade153a247c57b091e013a265c525033e14042654be58a5e12b62c384ac97ab048c5ea45738b1e15cc2204be3833e2f6e5ed84b097c314c4253c589094d068e26381a297bf03240784bc3823603e224bcbc3092d13a62c184e88aeb160c2ba84408a6715ec2994bdd8986126e2c3849a97b715ec2634bd98ab213ea5ebc589092d2f56060806c97a7149c1b14bd18a6615ec2904141817201b209fc141003204fa27fc4ff0a0614fa296c5830a592ec6232813117612f2e28184fe89d713ac2acc56f0ab12f1e1a8858a913f0f445e5458d859a0fa22b1c30300d912e62c384b889e71324248c491009d13c62bd84f089a7150c27944898912134a2b0c5630839151e226889e890312042c645378b3214da242c06500d206ba1c4c4850a8d03fe06980fe870b0e1403483888abf2f1c26b4473889a11ca29ec4890abe107226cc41d042a15842c784d88a33121429e44f7804204f226fc56f0a3111ee1c9847a8617109419a830b00fa0c52241c43507db16342c7856a865b0f4427b84fb0902120c26c85550ac608641f6832d0839121e24384de89b7136c2abc5830aad2f3e0ff8214979b07ec10e8214973f2e7c20e4bcb859a0fb25e4c1ff044a09da5e3c5990b1513762b784dc8923159c24842d985760b625e2c4a7178716242624bc1814e0672011c2fd0045070e0da81c28047010c0114bbf808607ac03640e181a203825dec1e104c10b6e068811f01c1008e0e5802305b52eee02282fd00d92c5658a843116210216017808497730abc59f44cd8b1213325dbc1e7008606d40e54bb5808607a40e6450f8b0e143a5d9c34700d911c6244858b08e12ec613a843f07212ebe183806c882b1054238858b091213d42b8826f0832110220ac413082a11041378bad8aea160c27c4bab80c20e1a1a8c59909e90d2e1a5806506a12ea614c8476974f12c42bd849e974b04cc13b4ba3889e10b4148846a9743163c27b451d8936161c28e4b9f8b1e15823e4c22504e910260ff81fd0f91101e203806b0811) (ReplayFast.packedGroup 6 0xd6418783908ac310f42b04a9f953e28c40a88b0894af055c5844a5394ae06045614a4394862b040c08a52948705ac0b78a429a830fd421a49e993da278e4f183f313d134fe1fe89ea9a7b0d6469dc30d0721152e249854a8a9f02f404543db88a2107c1fe835905820c341ed854f072113de00e84f6809f013c29283409a730de422e4d3780d60e2a5cbc379172d280605f8ba28a47148c2b449ff940227fc2494d3586b20e42699c041007e064a698cd2b04fd31fe63f840f07bd341e23183590ae515b62238d06883b0f9463f81c0822b0c3420e8561179614ec2b6408980ee022207ec0fd022a0902607c22502660d6c5d68c0e97670d245d944db838e136c6944ca388ca328a697c3f309e934b622983fd1a4534ae00d801f027934a61f884f49a4f088c1428c089a4b09541584d2384b2116a5e2c10b17890b0e17182c29a4301846254d1582263452689c2f11a25331e0b98cc697c703345f1420f80e6083a67cc10519f1305e0678c1698b30c2462c4cc9814a3322181c0a5060533060848cc0988f027c6234c5f83f2317a633c10918cd347e180838a9a3b0bf416b43c3824a0f0a665c1ed039531c61808cca9047107c63846a18842208a2b2c1030ac9154e23285528d3f1a8434f4d1b823a312a31ec0370c79070e01981c297c3043c5f04d19817e022a68bc3050715345622b82629a270ed419583409a2333c40714bc1817a2e8a28ec51d0681125e24b8bc09a1f02fc18e8c48975f02e404b41f783ee2eba686c0c306a932d615d8cb49a1702e41a64cf587da10da663ccc7019a33d2000c49b095a024c00080ee8a7b0f4429e4d0981762e8a683c3790d45341609b84b9094932c60648cb099a30bac15c832719a1313e0818c4e9a0702bc0d14cdb8572336a0d9c1b30391340601682eb0921324e649808099ff0bec0364cc980e6332267ec49119f713240cf4ca9817e32a267cc14502be067a679c30919e533de113826099eb2e9c0774cf3824a3312678c0190109197632e819e99df2f6c0d04ced81760c7c0434ceb824e0c241c54ce98176021a673c0bb0109339615d82f70591338e18d834c99c30c041c34cdf81560c4c0404cdd80e2020266dc2e5059d2f8e082815f17c603c266cc10703ca03bc1318cb989a612d2658c103197232c266bc09f06260cac623457b830a15ea66ac06f013e024a669c0d301f5062e0c58bc299a30dc41674ccf974e331a1e1c30507860e3265dc0d11975333617283270681332e18f82c8858700f415c82c2990308dc16d4303865605bc04942cb86060b2a048c2130121079e0f38c8099930ca4049420f82e6083c0484cc782e630f2255c0290955331601780bb00d9330e221846a99830db40784caf83ae32ba246c48d09a60982612c02b021200e417a8c24997f0414066815f17c603ba5f0c0dd17c20dfa65ec24b04c132ee09080e2975701945d541bf83a606cc0df4cb9985a03725e2c19f178a03725d7c0c5175d32de01682ed092132d617f8319059115262a48554988302846204083862602ac0414cb3820632c606480ee995f092413044ab892212ac06e407f80e201fa656c0cf01c52ffe15c8bfe995702e403a8ca9863a021a653cc8d01c5329625980f09947158427d8274994304740744c9f84e232760ac8c9b898213f264cc0f117ca0dfa5ffc36917fd325e06880e6992b027c2484c93892e067a648c3f307ea2762647c35109c1323600c8086991704140784c8988360e422cfc59f0b4201b208fc11f01d1321e05f834c8c7b00e431e8a4897ff0bc41da8327059e2ffc1a04c85823603ea541c02101f529e617d838a8c7b00f453e863d14bf046c17d80fb00420b5a32ec4c5094e036a31eca830076298c01e8a7d05b229e45db802314be0f8c54383d90c7a191c1bc865c83d707ac0e54c83819e045407d4c81836a070263fc3e503e60f7a638c44518e131f605a8a9298f7010401f81948d431a8435744bf894212fa2c6c3d10b191a8635386b117521a843594c7788d22fd422c4bfb803e072a351c3d107ea2fea350c42118ee09e4356828107a20fd435186a108d52fe6291858a8d432fe42c9469b8b26157421941a3891e068a341c3fd08b10d7627185450aea08cc1ae845c892b1abc23b8bfd0d42108c35484630d4a0d6418686ad0d061a6c63b849503fa0a6434f449587a2158424a469b853a0a6434d82230d3d153e2a7853a8aa3146c2a84c798442124a63bcc770d6611343524c778d62112460e869a88f30a7423c4c75884211ba639c245047e047c0714c7187fa0f6a637c28d08dd31b6210846898d701d4059808498d3145c2514c6786be319606480de899702bc265834098c704740714c61804e02ac23f4c5f824602d42b14c5d8a0e0b1c1eb81c498b7145c25b4c59881e315e033838c95c70dc45714847908e0e741d18848908f215c1cf884698ab01ac03183529787034c5e144838842120a629c3b9168d31462ac849485970f741654c4f81920372626c3bd070d312e06880e2989301dc0434c4780de024c0408bd70939311606d8c2d01e1310e03a80b30129120e24184689883059c0828c3d019a127c25880f08ac700d42b14c3f892615f261ec073012530ee0ff821685b30bdc16c4c39852a10b42374c37824203a261ac37701b20d5c1b14c338176022a618c11701f9)) (q (ReplayFast.packedGroup 6 0x1c842108728825f04bc22283d1079e11f41bc8a0f0a92152c03381270236073450189f3049a27e22a5cd1f07160c241ef454988ca22dc3938519139511f6097844507a211944d088a70a321c42222c12f07a2307443982a1141104be223822508ca15cc249857f0a4e1114136837d0af211741b082590a9204bc22385730afe15e41be857d114a11f2097c2bf07de089423283df025d1526222826d06fa0e1460e8397173111162a4844508ca089422385731ac615fc69c82590a9615f445288b68a970de422383d707e611f2222c465044a15246b18c1d0afa0de4112846508891526112844708ca124c27085730afe15d429c88b9183a152c35d854917fa22d235dc70f0d7611dc12c8d2305020fbc36682308a9711941128447183a124c27088bb08ca089422385730afe152c6968bfd112122ee45485490e2522e623282250ae6155443089b91ace26f2222c44713c6355c22289e0914b0fd41f988b888fb22dc22288ba825f22a422288a481af0a3406b8275025e11f229ec37d088e15cc29e486f851a21ba1b9c03d00720dca3adc2a10eb52f1e030834e96ef2f1c4eb49ff844a0a8c60449f1867210ca445c13106b211946bc85910b16222c2ba49d986620f2a13bc2a304ed275e1128be88a7b124c2bf85270a7a15e2222c3cf187e11124e4c0c91889270e4c6837b130910de19c84369383042464c46838892348a222c4450d051f664e087d9050a1a524e0c28305121af24d4c3f50b19267e0988d3a91db04c46a448b5914235344484549888e08942a448b19146049c1e348ad80c6018413348a3878e345c1e4487f829e2892414c3d118a213d2392c399078d1c862238d6084a70964129454b888e0f3c2a546cd83720f822a4c25901b20a14119446d9a5e15245e44277844a118c0998d431a9609da137c47104dd09b6236826d0d9a2ea448246cd88da1c8443f86cd01b2304c2c885290e2e23b2390c46d11ee09b422382970fd209ec60d81290b1614dc56088da8e2f111c6a2446d84da111c5d488a305020a5c23688b50e4a096411080d9046613841cb89c908c60d6438b446d84da228c23082970502111c23685930b22156441484e3088e0964110835d04660f4406c8720905322c44598d671051228e13c826c9117105c29b8d349047018410f40d1848a0344639471798f227fc08f89f08e1b0f3c6088c048b0b1644609445f824606ba136c26d0b0a119422f88f70d9a146460e887e88bf1614232826d044a117c38b8475183a0e54386882307a21c8428c88b090470de41ac84470926149c1b082bf18fe10741ef8065060e006c04283228afb0de4223857c8e2f09b42c2822508ca30744e188ad0e2e208c4cf445f8b0a0894223888b070a117c4ec89a906f2101c4eb8c911a8e2ddc2aa857f1afa0faa22fc88b0b0a08941368447079e341c2aa857f080e30744e083fd16fa1c341bc845f04b209241f588b08e1b11943868519114527062328d70911716141128465088e27141c289c11116267c1e783fd0ae60de420385550afe2ddc6bb8d7d8492117a411c0d907a22eb23e4c3790f91152e2a588229ae31c8c28c88b2927b071c27c84e904a1222e1ac8357133d21b606c84931af916161368447119624f449f83f5124e0de441d84f5183a1564445858504b2117a136c4471ae235fc436890511ee240c21084690b16240413688da90db35c46bf82a110e235c46bf844710d9355e1e88d8290df355c2a6486d854221bc436842108d2164c2c885590a8a36126bfc9411262232c2308d7f1b0136162a8824907d5360e1fa8d628aa70fd42a98bd909e932261468d5e84ef322413b4d8186b2111c4a0893f084211a42c88c15127935fe2238225128224fc21084690b2215146bf8551127935fe2238225127e108423485930ab2091c1f5893c9afb13841194bc9888e2f226bdc1ed0399359e0e383ea9a870a8c11281331a85222e5d4888a8ac30a240fe84250ac1358e22383571acd35861ab8d62993701dc6744c8f8436095415b457d8926149c2be8d6097b7088c0fe81bd04ea323c11a4bd39936056a5d6c44706ae0de42498bd28a330d64223822302620a1428c83910836105c5d682748fab2f6c07a469198d60642236c46908da10b43ea82930d2116662cc846c8a33088c22384418a7e14645e58275083211026bcc28d08d935de4e283eb138535d60198031048913661e881c709b135ce0c9818f00f2025a6b8c39716f535be5b58b6306be2a820c6cc6b031935b65898ab302a228e26b5ca7303022b526b4c1331a79359e61f856e9acb00d401983e48f93111c16087c9104535161ab8d448cbb051432e4d6386f235862b7853d8a7a0d826afc225089a357a2b0c56104e9357e1ab84149abb01a41a74d5b85e6123a29ec3ef057e0f7a136c53708421184560830f04da14f26acc1311581355e0a283629aab16442364d53897604d21aec22106b92f360e38bcc87d70fd41f54c9380e2029c0a38c929aa3032c06d465d8196042c32e4365805200b41b2455187ea116a18bc551062d353e29584408adf111c2b742738722106c1394d39888e34e26a3c4471a8d146e28d84e690470b044114d4d826234f26a5c4f91a930e4420b85749a8f0f446834d4586f20d8a6a1c4650a7214fc2ba8bcb083209da1aec44706b92b0e18082c89583) (ReplayFast.packedGroup 6 0x1204117846a86f3180c2eb800d00ba017c0e586010c0a103c5fb85f2862f0d6c1c8414387e617aa02dc379028600c4019805b047a18145d483170be9016e60e805b00ba099a1bcc14300b600cc02e822706f20f3c58f822d04ce2d521e7c22714190de6113814300b600c402e8a0b1541081e59e8a2f040e2c6a0a1c29d028508560ff82148583189432941438582359402d803300be0e3c0a185b10b7216b42d485a30b3a0df40de8b2282870b0402d805f071e2ea401880330286272c30c86170c3a17d42c385c68287050c30283178bf2035c2f9414382860b0402d805f071e19541608639006218dc06c837d155d050e5d48031005e002c00480330262050c18b8aef151a2884116815115ea0aac57643178582016c02f838f0c0a17f42fc837d16010b066b282c10cb635945d4863a8583359402d805900ba017c1bc85ef0b3e10441608bfd0bbd0b062f685e70bc60ff420f8031006a0f6c18b82c102962a9a1bcc3790b721ca4320805d00be35942088059006600d410f85d3043a0f3c3138393169a2d041ec8b18879f00bc01a89e286f30de45fe83ce86f30de42d443cf86f218841bc85cd08522ea41bc83cf03f618dc30b828902290de66b28059006200bc02e805f0bee2ff4208821f06f218fc16083fd0b92169c10e829d153228b40ab8b3a86f3017402f8d6508222ff402d803507160de432885fb0c850de61ac83790b6a169c3e485aa86f3017c02d838b0bfe0de432586230b9e107c1fe85768bff017402f8d65082200d43128b828bef35942ff85f68c4b0ff41f986608bff017402f84110582016c0188035071617fc1fe89f71422192a2ffc2c1170917ee1bc8b828bef359402d805d00be10441c586250bfe17dc2fd8393172d189602e805f1aca104401886250c9616ac31183fd01b20e4c558462580be016c1c5805d1aca10441bc8bfd006218944fc83fd155928461bc8aa4822b118c08a463f8c7e0b0431249f993f218822eac21d0ba9283e0a58af2941b016c02e8a0b941a099c5054a0d806200cc114822b1529282e0188033163a08bc54e471781b21c5a504c29508dd09160188033052e0912501c2970b8d27e62d380d90bed27de30180d90b6927ce0a38145142d18ee31d860b01ae186a2ffc5ff07fa180a4f6c259044208c232bc0391749194e1fa86568ca3194c1fe86508afb110c117822d0af9279e0bb8a4093cb0a3c0988bda93c70b0403e8a2a9397359430d442d884e10b42e8452d8aea14b24e4c027006e325243ac0a51a011c0e43a8702938f0eb436c49bb86e203c24bfc11d035d013613586c280930124026897f01e126b615c82ce92ff12cc28982ce92f30b94248494385d2124249ecba7196524d62458bd71253051c66e49178752273a483c2f106822f441bf48d3819a270245ec103139122ee08b857a917302ec0d748b7830a06ba25fc4bf026d176e12785da916b0484182838c914f02fc18e808a914b0dfc2ba83828393075c12681c8913f10d41f686cc912311ac5fa8bd48afb15f422d488b881e33ac18383ca82830c140a0487584da1c32439cb1307722e4a31cc26d0c7121be53f832f171121b6221852c90af0a4c366462f8c6218bc0124825808a33fa3f6c46306b211544364785952609f2394c9e710ea241c4bf89bb038e227c2aa855b1742120424384ed04a2250c5d48c0313da22f4513882484a30a841128bcf13ae094410d82811a491c9e11180d917a609d2386c70d138d1c861ac8c008e1f0a140988c068e1b25e41d489ac88e311c413a46cd884211aa10ac2a113ae071c5f382148d77115406c82348d2700cc01882428d1f1e1406b87728d0b1e1c06b87748c8f04ac13a459596860f6458d457f830e31f22becbf5198515e606b88d289070ff410e84828aef01f418b457586fa09b22b9c2890fd915be03e881c8a970e843d44217843a085a062c0c5069d15261bb8b4a8a87087c15b453d852e09ea296c42107ea31da234c42107d62fe4234451b8dbe142e06b86ca8a0b0fd41f889e488fb0bec16b4451922e24a41d48934888b088422a857288330c44672441396962a6c1af8b4286e70474070431786e60b0418b440587e6071c51443d5848e30521e9c1b907de0f82119c51b04650eee0a88a5687370294689438983ca3452107c0a3041d0dce228857686cb00fc62f40b79ae602dc0c9435d93ae2f646b3433f844a24f44eb432d81f6006406980970321096e0e3832c8337049c69b826681af066c06b835706b2111c3858d79051a162c1a8825a84bb01a45e3419b8336035c1ab83590e16035c1ab8359087611944508259050a0d7427c825b93ae215a0cdc0d706ae0d6460e89a6825f0a1c34240d7888e1194112812f0e1a119c222826d070a0df423e841907a2104c1e983d5141a11a41cd85910b16165418885290a5a15141a8838906ca0d8c1b0857908ba0afc17783ef04ba096c162850b0a0a141c2a1840507be035c1b9848b0e4e066c19f83ba81af1c3c32380d688fb111c232870d0aea16446bc8c1b0a7a1a4a222c12f088e08941d9844508320f4420984690b22162c294852d0a8a0d441b28a1108fa0de41b98d390ade283c1b0825d04b60efc1de82ef13ee282c4378d0288fb111c09782250e22222c4d04445888e119438685750ae6124c2c8857f0a4e35e460d84690d1e))) (q (q (ReplayFast.packedGroup 6 0x19460aa8a1e8c972c24511814f15d516a650c815115110eee2d483bb151d16a654f815502a628521ddc3bb14450cf62d4833d06721b9a321c2fb05b9190666981928c7f07f4651463b8672238231cc01f039d18de08584f28c4f046c669462588421a6c31245058a0a34fc4f04625889e1b32305c03d0c15188e0b8816b15b117ee52c8ac502fe2c322fcc5fb0bf10fc60578039020a340467d404986e20334024405b815e067c26384c9091e0fc402d419d820a1f540ce4621808607a4036461f99aa30f450d461d960e299c0b38aca8c372c1c0af8aca8907120c53b8b0f02ce2b6a1f1caf3145e0f8c5a145fd808601b22fdc5fb0bfa05b40b48a3e8c3318645ca82e91711186617982e5171d185e5338cc91689184e53f816715c102ce01f80b300d918462108443113d183e57f8b1102be2b8217bc04505ee01b2306c01901f5182e01b8a4481e70324079449995ce059c54341c9807a250a0a0c0cd0281001600281c8865315946168c4e83a70ca46648c6903a50cce055847f091e126c24c8cd506660202303cb2b03aa2ce2302c11b0aed180e0f28d5a8c030db46608c5b05a917fe0f481ca801b040c125800d197209822fecabb15d2059c52645fb82ca17e2131c32f04c517e62fc817b13cd17e65258181156d17de172832704c5178e19785e28beb299c1948b4489b70cac1938a7c840f07740f08b1a8403081c10084da8be7283c51745f181ae1bba2f7c1c7084d0b6620382fd05b231fa2f6c6a7073a1aa22f5c2ff06a917a62f482a505461a722f4c66b054219b22f3c4551841002601f80088bc7027c13145df819a0bc446985750b2d177618d8d1887bb02fc17f8ce283870f740e145d98a1a096439445d780ce208a2eac80b1316239442985c91311174e0758bef02be059c52745d195fe0ee457645cf82621e222e6c7e5073a1f9a2e4c21d0429171e1e881148b8b31ec0ca818f016a01b22dcc30d1a9a04c420845b5808607b403643a7874e244a2d8c39f0f0116b60cc812b193a191a2d5c22110510cf619e83330df116a639186eb066a1bd22b3c22503fa159a2d3c06500d6087a2d1c36b0b2d167e39c87f5025a1a222cecaf315fe10c45824115851204522abc06b18ad04560fe842f02291166460822111050fa64448221119108660e382a703fe089410c856686cf155c2a28c1507d20d9c22c4139827209ea22ec25908b91666038814f0269165e084838317ca00ba208c53b0a7e2f2c208458d82d2092c07a458785f2342a138c43f04e112766a9849c87b704c41ed4583834e0694036436386c60edc0ac457d843a10d2272c0e5003e07021ecc3d908aa0d5c6a74235846a1394105414182ea041c125846919722ef2004c009028115de00488248ac300245d941f7801207da0fac00903e9153e0048bbe8a8f00245dd402580120092036c00900d914663f88809051a1a2a26dca3304062c7a241c58302fe05b45634469820e03ba1f8c03d07e1003e178800e88b7118c39042b5824a0ad2229c45313c911362218482889700dc43a442d822e22da214c44f10ad109e2218468867f0a8419f43f382060fca0e9c2e3135906ce0e981b2883f1194607441188ca1582206c5751385102e22a8c28880b118c28c43fd8892307a161c02d05850c0e18183b917ba08221f9c0c901b50fc6057897887c70c4c02e42638302040c064837104c63292007c3b5001d0f6e146859887b3115461a43d795ca05cc54243cf82c2291a1c6c38d0aea1c341bb87b2871b1e8c3cf837b0f510de603a8ce885830dc45f142b5890a0e32137c0271269098e25085130126000c1674245821a08b4130420982de067a0a1c027013e11fa078c443089a264a02fc443089e151a02ec0a71251016e17582f316fd01661318035997203d2019c42503f60874104403195420544519402f821203c2007c10f06d606044528be50ac900361258cb2801730cc2a782b48013002401a86931aea0aa402e800d039600c41eb800f005e00cc02f840d001608942ee861d140611441f981c7080a2c5c1018b26801700c400486110d2635d430682550502002c2258427112100d600580310896050c01a85d90b8a120c307403580b2002c02d828b0069016e01a805900b6002a0a1c059001600c422584270bde18440ff82a104de0a2c2e9403580b200c40058bed0b160d4412285910a8a00d412a844b13ae050c22d42458bde275c308405980b2002c602803080b3003c303861d0bba00c42c985591a5e114201ac693001100c60078033006a00c41f2861a806301640058033006a00c41f285d10516182c4eb8bcb0b2e196c661800a80b70a342ce4059806600d41f285e88063002c019803507ca10b2007c2450011002e02d8d650cce016c2f885d500b6197c02d85f10012091430f861303fe0a8426d866480130de402d80310066002c1608059001e00242f884210bde2ad42be8b2480b300cc01a83e280130b04006805d0396016400442c180ba017c207405996fa084c59b400f80160b0433183f10cb500260048059012e29d4006805d0396002402c809706f200c40198a6114ba28f4106822f045a299453882a914d1002e0058d650cb21894394400b80b6199c6b28659084e0034004800b001e18bc02e805f05ae102c330864b06f2113c01880330b1a0b342aa8aa91642) (ReplayFast.packedGroup 6 0x9b44cc826d0262265c1d488db0aa6212a138c70d04da2632106c27104e50816102870d041a26ac4ef89c513b60d9c60188b286cf0f44230835b12060ff42c2420d8e1a09b44c3899b131a0d6c230844318da16442a288e9132e083421343179ace148c2be42478aa2091c1b34205840a250448286c110e21c344ef835d13b908361ea8550840b1c342218205051a24fc41d820d18d908163868443040a24fc41d842108d608362c985591196359c22842058e1a08143868443084211ac2c9858b0aba14dc1a883170fee10fc1128131106209cc480820d084d106e2918432841b08346a043178fee04c43ea847110b2106c18b47f790c6275c47b47d583fe275c3ea46738ce6249a28ec0a50a3a30f23f8cb6b06d62b523ecc2230892110623284408fab11c409888f68c230fd4308467392620ea448a4205840a26ac4ef893f138a110c146867306b6276c60a8d548f932a84585814515f51e1e5f88b0688e70a34210847282a7054c5b646418c820642190c321167d0ffe33a83ff0d1505065bd8ae516ba2d3c0a08b028ef3027c663416182c2311a1bec1d703c22ca21bbc37706f91d76034806106a50df64a6837d12b11d4e366875c81b7043c06d474f819634146a8437786f60ddc4a9472f95da296c0bc8b0e8cd3092c23443e98cd20fa2372cbdd18791b063608295051a1fda360c8210512250234cc6e50d820a0c34c41539626054c55946bd8fb21fe4147888c850f22fc35e872f050e1b82347c79f0d1e1eca390c2950f990a4614582910d6d1bae58983b717311b363a9874d01ae1d3a348c259067d19ce11289028cd30894111887c8ccf1e641cf87b88cc330cc51c465b84962a7232ac42119ea31d2328c17b14a908b61168b1a8c972fcc106821114c5003659c8acb1536003459f45f38be62a6a0bac61d0c9605d40bc8a488c9729440bf8abe8c3b29dc56d817315f90c0e039830285a70ae417182d28c170b9427945e38ce62a6a1ffc14b0b390b161ff82c48b6316c43c3420981420822181c0af0605159e15185668b1b04142c6457d884a15f2296c42113e1050e01b8142848b077412244db82063192056c0bb015903ce08180f289b3047445c449983f2222a137c0a704dd1006223852c87ef2cfc0be8af2865b2c4c0b28b02864b294c0b8816b15ad0c863668b72804b064c69980d3004908fe061835283472cfc565824b167106361938b4482bf2edc11f40bf827214f407240bd81722a4a04ccb131472051c581400b9012190c005812106ea0e1432d8d17017a026462587f111460e4c641815f031a310c1fb40bd8cbe002c0908ca7013102b66468c628133002c0908d170cb61a2c3f88651197616740a38099182e057c32540999906063a005c099001602b40058099023602ec67880fa815b251431386908017026400580bd0cb2087a005c00b0346026419680ad0642310c32d8498815b0c941828099001602fc0d1864318860d3c32d831b01590cb6196800b03460264190865b0cbe192c5d1865487ef0404375432d8132002c05f8ba30016068c334432580160f24333432389b21142190c31d0ef1002e19183c30346026409282b5077e002c68f832080170ab400543238cb60f0c0d1861d0569068e04c81a318d6064a056cab3173a2c4c5a78a8515ca2e3433080ad04c5068e04c8c6b1a120652080c4db10dd02c605280b114cd02fe5d580bf0791026604c811b065a345c1c5830106450266200865f01320404196838507260ef41df84010cb60dd432185e282030cb42008385064a2094321860b1146040445883b30cb635b43e4864b0bf6290c3ea83f703ca1c840d14325824a0f0c192838a904b163c1e444018802208e32f8d728f9300a40138a16880306ac1c2432d865a25143e443f788020fdc39647c98f92202632c865f043d178e2f184db09061baa3e4c32d070a197c32d80990fe220243bc87c89013228c6ae83c88fe30e1432d83c30c391f56563818114b51f260a884990c951bae3ce879b10da1e5a054c0a901562d1a196c3850cbe06ac6b9811b065900c60188b0a82a30544328461997d627cc3758a8c8bc718645708a3715562e242f18a7e8f4705540a98a168ef30ef41a545a994a605ac2d4466185de0ba45c0461d877e1982309cb031566052c51c432586020c920a8c68b02a219d224cc6510932187421886128e4302840538a128deb32c454d467382a228ba309c613162119be33f86730cda035c33746698cca192a331c14502a62bea32ac6510b3a198c0a286548403080433446ef8296053451946eb82a22882373cae7159610c457046cd88622df2354c24f049a2d5a349cadb1592092456643d787ae2c0a30dc23f01c9183e5898b6d02922c0a0afc6510b3a057c307861b08622b9a0b4c16915da2b1c0ba8b0e8d1728bc51d8431146d05a63458afd02d22afa345c1630ef119d654d8ab508622aaa333cc590cc32e4c5a784311739195654d84311569186e30d8af28ba7198458343cf8caa174c1e78bee8ccb2acc58981451605198e2ce8651028a2aaa330ca9b028a2bca328cb15160d192e33d86750ce619c42b6867e8c47192c3118a31028e2be2311c1490ca1090e5db82428bf7188c2fd460b8072182a32cc06b0cb1197e03280610715196e184840f0cb3019c1c546558ba62af2329c12704cd)) (q (ReplayFast.packedGroup 6 0x1ec20b3c72102cd118623087988d831e7c3d487a70ee2091c3d246518f761a143d04545854e2f32230c7970f361e4c123876e884f1eb43ba82918f6e1ee412387ba822b04c408a416d852205b43a54291816e1b02073c0e701d2008403482c8825f0a440978688848f110c63685910a8a11841fa8247084d059e3d8850d0f861e9c644878882c7058c0b3865115d1059e0b2816f149905860828166828f051c0b04333806e0cca012c0250321107e151841e8c030b9c3004725823a02ec688435f8312305a0d0c99512ca0eb43d5416782ce06820e9c36d03a5037e1af80de80a7004c02980e2891b081c2464693985a136a1f6c44307d91756349824b0ba91c86390883d0a191c86286875b0f11181e01a8bbc86fb0df4303416d851e1da20b1c72f02da058c528421f8182087a360c293052a1cd2354c7510f3a1e643cd873d089a1e52341c2f9038119ce098878a8c4b2cc43548ada8b931f2431285c91521198e034806b04cd17662ec876683830c74643401b803607021c8c6630f1505260a483908cc704c43dd46578176117a32ac3b516d110c62188b90839307640e4464b876a2d622eac24f165505260a4887f15d905260a481551441150668785d484170ec410585408c4b198c0a68aec8bab00c43d18a2502ae2a422e4c149151910c62188b9a8b8f2acc581814d16d910e608384388b7300646734585903a087443445798c962cfc594821314cd08b65a28a671686074c579400d801a08b454d456d896200ba22bc0e901ce0184678405988ae01622a8c24b08ae3362296c24904891416083805888e70cac61e40598496016221cc24b0cad10ce05c842a812f073c0e6801b00c6025a138c271086610e2238c7cd0fa21f6c06b87ca88830cac53d443d965a2d7c1098a6e87070bc41c1442b85f20d4a112c3a91135082e2508cd4837b06f4215820a816f110411280b7081b26941cf896c816f02dc1128ba9087a103422e443d912e25744b38405122110361d9838508e21d74074839f11422614206843c88e30ce41d9838517220e7c206445d873e268a112c441074608921ecc89d1112035c43e4225816e11041ce8ba9044a226c44a888501ae21ea112cba907b225c4489895f07a2119411243d992c6246c4bd846504460f62220c20d175202de05b845d0882225c1cf88a087db0fd463683ed0a59110605b83a3016e110422ec45d08e202dc239839f134d11ce22e8471016e0e7c4d18293067218944d283f5134111c64b7896b12da0a4c61185910a8a25a41fa868311ad117605b83a308ba02dc1ce897688bb113c05b8c130b2215141ce897506f6117446c4441873a22621ecc3d107b110fe10e8654887b0364557443b928e209c3948877121217244f54439851a1c82138c43304e2223a219c28f050a0a4c3fe441186d20dc4569422d845a2ce21ddc65f07950d2664b83ba862f0fd418b40b7840a0834601827f016e09fc09d81ab06920f2c3138822869306ac1a48baf1ae619042eb8119056d02de0d587250c4e02dc6b9833f915a0ada08ac30d022a0a2412d420d841a0cfc208843312320ea44954433926e1046228841108c610cc1ac8439075224b441b88c707ea111c2d58c1d110d10e6228891b1066230c1fa84470b5630744424433923e0ea4487441188a2244c49289390ada24821edc0b7056d0cfe106820507b606ac23b8729183a0a045fe841101ae0cfc2028880882325444c8880f0b8e26721edc00b086606ac23b8c1d050210e419f813106b23564187853b082a10442ac87d70fa626a43ed433f87b6035c434833f139d0f6e232887d11fa23e41ed88ea887317541d4885511ce0cfc4c7443383560f1c23b8393183a0a04219843902620d6421d85b90f9e201c3ec8d4c887720fc467833f129510e64248971067e2362219c84511aa0cfc4b04415850a088c22a844087b70f4411243d58af2256a12dc43904b50e465858a33028e2bea1b3ca3916da055c55942738a0a27a2138c28505121f7212dc43b087a11041c84225844609ca106c20d044a24bc48e83a912750896112898108e226f2112c225137e269c43089b904b623d2112c22504e20d9c1ea89a90aaa156c5d0848709da0ea447f81c704a10f561d489d086cf0ea44ea4271930625dc4be88e304b704c42a9422590d60ea4428420d840a0894106892b125a110c63685930ab220dc496825b1255083610689a30e52217422181ff11e20a841ed420d8842002c14681ab07960cc41388c230b26162c2ae853706a210cc1fa89a110b623bc09882a1041909c642f89b7067e23ca12dc4511ace231a112c225087e114412d8367088626a45fc8c6c84b7246c41985ef11850896102828d0356096c394844304e208942a8833f0752219a19fc215191e0cfa112c225051a25cc426835b05421052138c27111f5096e146800b08420f2c198825b088611ac2c9858b0aba0d4421983f508e608944eb83d510c911ce47c83a911b9096e210828d08c219cc2c584730b0a258c48b83a904b621a2339c28d06a216144eb88690752213a2c2c8fd0752238212dc1ff0542096c4eb455187522732291cb6506d62b42238c3a913a510fe48c83a9126d0f562c585370b2211841ad88ec86cf0ea449c427381b22eb2138c3a911bd08163818205175209c4386826d130d09c633982710e1a) (q (ReplayFast.packedGroup 6 0x337c041834500061094162843480eb2a6c0648053160e02bc14783b313fa27ec03a8b4b00fe33e432e814509862f8c1608cbf178a126c1b78b450442115417d84930a4e0d841f881d104ae2ce409380b3054101fe6358af300a601fc1b88b4505f603ac0c984f705ad01fe0298b07015e041414783b319de159203ac05306620dd41e5405387660af45a3818115e603345a783bf169605dc1b5810905e227040178597095e12cc2568bd7097612840298a9b082601fc5178ced063e01d4672861680ff03345a38039015201c40a58c6100fe04d445e828304be2cf41558b3880a72d3c1df8b4b06d6060457980cd02ee00bc25984a107660af45a3811d00a61c9451780a9037602d4150c47314cd06ee178810900720dac01784ad18c2074425985150b2e06ec1898b4305ee158c5a28b51064e0fec30041bb83a233341a28b450806151c5a84181969e346c54d81bb16860af45a383bf16960dac178857f14ce02c40c082630aca2d142598ce50a2a0c441cd427783062cfa0ddc2bf1a3606ec20983bf169d06ee68d8a9b02060af45a382a107660c340dd8c6b145e02a45a783bf04ee2d2a0ddc2bd168e346c54d8103061a0a84175802d00720ecc0588341009e148428f81d10952142426d82c7044e06ec62e8b1a861b15fc185c32b14cd0a86188831305410af61e08b4e8543326c517429b85de2d42147c28f02d62b2a147c15d02ca2bcc0698bdf0b01006e26d82270036021213bc36b120d09c60fc854684bb0fd420d8d668267114409881330cf500de0378037014e009c1998cfc84a705fc127893d012108ce3df80d70f4904be138812e843300941e342038d2615920e2c025078906de11181fd0c8d05be4ab895910022344420831712a905a60db816902dd06de0db86d1036e1b1c0e28425040605bc0fe81b707a2119436489a90aaa2e7c18786ca840706dc36941c58d0e06de0b381b702de1a5c0e3869507d615542ad8ba1090e13b412841b782de059c60e81b70e521afc10e8283042906de06b87070d720a0c1ae416f975211445d486c317521b8434486e3062e059a0b4c72d0d9e035c382416782ce17b43554167892a086435840058496041c657821309de12b4267800508d104be097869882b700940ad865f0cb2300c329854282b70094233815b0cde002c0b3415b827e25140b44159875e25ca076c1df163d00960768025072604b61e5825d0c8201a45d7860d031d046614d827881db00940db812d01da1b7c380850b0e3903b6096839301da24341ea894e81db04b4328812d02b203b40958c1d0232035c1ec87e7050a01f40fe8726823304ac457811911fa03644ff84fd098215bc0ad40ed91ce0a8c4c98c1d07b2349c27c84e904a603b44c24159926e248460e888901b224e422388c907d2096448987f5051e08cc185412d872604b40ac86d70dd21bb406b86c482b304b4337812d02b2271c6b485390a7e2f2c60e835908c605bc22380d70d6a088c60a86ce82df1a5c2b386d282b30c3438386db084604cc60e86b904461a34141825b0c7d04b61c98277038a04b43bf82bd0f1d04b660e831505420f7c0fe828906b204b406c82230e4e1c3c22984fb09f213f426e852909c613042f386bb02b20afc0dc820302e205bc1f28c3b10850c561d5894c838b09dc60e81c5022a1d8c3c1878b0ed60a3c11082590fda0f4422841c5822a04b403e842f061a0c5469e853b09be071218ac8c5124610bc1868463106a07ec10e82a7064509de60e831507261cec1c987ef0ffe0d641ef845504ee1f821efc87901ae224a18ac13f183a09cc18a83df025a34f41ac841508e10f7e0968d3d0a720d6423184710ff61f7c06c825907fa27bc08f89f4862b0c3409687e308e220443f982850892096c20f880a85bb1dfc15ec76d01ae1e42150c3ab121509ce39c873f0e6e035c3a441c593b20c520dbcba90049068611180d9193d04ee09685ce82330a2440e40c5825a19ca03cc5410b91017e09681310f0500961e5805f004a0ecc10680c501722ebc6b9801900f203ea062c3b3041a19040c9807982320acc05e828100f2104420e83a9018901e636986e30d620a840d0406980f22eba012c27f02762ebc320806900ce097416e840f039a0c6415e83df004a06dc60181c483431cc436986e31abe1c2202fc05f04e60d1c0d08411018a0eb420ec6c70be21b62208c6a50d3e035c34e41a18d621bec04781a0868f1a0433d866d0cfa19fc2f7866a84331acc35786a70d5a091c34e41a18e5a1b4c37186b104321c7202fc05f04fd031638c871b0d9617bc38f405f80be04fa05ec7150d921bfc06b86dc80bf0f2c13980bd0252300c13c834701fe0314140831918fe0684350805f08d6162c29b84830cee1aa456086c0880f104429143998f1a1f143d580d70ef90cfe3b58451048e1e2a062cc03068e0d3c062833e868f169c33182b684e70d1c1e5858f034204fc13985f9182e0e6418e861884e71ef43e1875f0f1a1f043e2872f0aa61df20d0c58f180609fc69880ff07320c6420e840704e617ec0d087bd0efa1d7c3e087c50ed2111c1ac84630b550d1e1e5858f07320c641a38c7f084e04fc0b18734884f300c13f827900be1a8409480ff050211ac2c5853709061b042138ac108c11cd6213846107521a3a397c12d02621e32390c7990752) (ReplayFast.packedGroup 6 0xda048c03b14ce18f40948091186628ba048c063000601ac049809f00f6009c01580831596041c00081d102ba013423f849b0656187a026c2eb19ca2d0a01dc00100560744033815d000630ac2c38a2f168e009c054803b160e020c5658b3f0072041c0668669096634042488b4305e233845a5403b8002000c2c38b47005607440ae83b9185604a45f881110006161c51780a9004e2d1c64985af19fa0cec391400182ba2d1401d800115e60134583802b01062b2c0668091096612840578a2f169e0de44538a6719922d1a057c00115e6009c0158b45009a2c1c0418acb019a024425981070076018c0358003015e0d3405440af807a0744031806b00061244172809386aa2d1a048c0831596041c0ae89ba809b00045a2803d005607440ae8111009a28bc5f88027014e02443058b46812301ac031803b00060d52026c03b00c6022a000c04d00762d140338063000631245178091160e000417382e3169633845a14091945e029c565837100562b2c083825503a2057459f81a30b1a067425a80b709a633da026c083009300ac12a8581160d00ee5a78b45007a00ac0e8815d007628bc0138049160e020c5658107009a2d1c05482e5092200042598af3019a013e3348b3e809b0124583806b000608fa000c02b01062b2c083825503a205740c38a670346027c0a1832f0001012601d8a2f004e0c445a2803d00560744033815d0222029c0248b4706322d0c171826f15e6312c54d85e30c6d01260538027168a00f4172818d0772013a01dc311168a00ac18e831f168e2d0c0248b07022202bc193803a80932d1415c802b02ba020c5658107031a00ec058818700922bca01dc03d05d600b40e8847f0a1e0b0c033806b0006336c02783870a9100ae049806301162ce40f881f901262d3c5a8802b063e1652015cb3903f2024c07781f1163600ac031806b00ce153c594803b009a2c1c0828b47015e0744048848b099a05740df8227016e13ca082c09300d6000c0e08b4e81df2d4400182f305de2d1c1ee8b4281272ce40268093145e2c1c2f1878702aa320459e4093967207e45a8809305e60bbc1748b4716862d1465a8b4e812705740e88b3900c601ac033854f165200ec0f88b1b005601345838a2f014e13cc5838091820a042c5658c83153501360418acb03e22c6c031806b00ce153c59482ab1772099459e824f016e1ad41178a9b05b62bcc05f804c800b019c001858900ce01ac06185b51652020c565815d012203340648af31536061c1b98a67167e089c002409182ba020c565806700d6030c2da8b29049a07cc58d810703a203bc25a84d109a606cc12282611536089c0728019167e084c5d78a668107000c020811701062a6c0498b47018610b42c48af30312032c31e8a6701be01b40e8838f15362bcc06580df167e2d3c5a5812715e601cc54d80cb02ba000c4538a2f013e0244209813d86320e52048c10f01ba12ac25282f509362d4404885b51651049e2f988a7169d037e54d82e1060a0bfc17c8b4b1686104c5a2810f05720cbc1b482cf0a22129c06e80df01d7089c05b40d383e62d42049c0831536024c1558b39021a2cfc45d8af30052045c020800301a606bc0ae81890c7a299c058832b187a127c278860316a203ac0f681f3165214b458d40eb80da158c2a38309045a2d141b48b4a81a7020c59f88bb15e602d405d81a70616299c2f981790ce1024e0418a9b11762bcc59e814d01962cfc1358c3102ba062453380b100e60cac24e8c3c8107033c631407f81421b941044077897e024a029c3070b69000e5a7805316960efc1de8b4700062b2c6418a9b00ee299c63580031596014c5a583bf077a2d1c6418a9b00ee299c0c585d307662c1c057828f15e6042c0cf84c517ae046c51783e319260c041888a83059101de58380031596046c03b8cd315e501de08581450605014e0018acb06ea00941e0805306d22d146418003159622ec5798b4705e20ecc54d810f00ee28bc05d8c6b14ce0cac04140778052000c56588bb15e62d1c08b80a9029601dc0ae81a9031218f4533832b187a335c24f8b43091e074417b4077800630c4565405380062b2c1ba8025022e15ec03b8375004a0f0403f805315e628bc1fb80031596045c1d98b4705e22a6c08780cb17c20dd420980d314ce02d40c480710152009c2cd80eb097a04d4134866e81d70bc40018acb00820ecc2818533091e0e0c0e882f70ac62d145a8832707f60b52069c32b02f6082a03fcaf306ea00941e08b47076631ac53380b1065601cc0bd8093094614041d8407780062b2c1ba802507822d1c17883b300fe02ec6358a67065601dc579808382f61474188808a80ef034c03b8185027901fe0018acb06ea009402988bb0be5014e0018c831595000e0298b4f00062d1c03ac3bd0049000e0018053004a2d3a001c07514ce000c0298b0719760484579832b18820dc453c8b4480eb31ac0018053169e28bc03f80750f0d01fe0018053160e02bc1988105051e0ecc0cf84c517ae01fc66f808116860c446728b4507960b0465d8af280ff014c5a7807115e601d665d80248007014c58380af169e041414783b313fa27ec54d80c900ea28bc2f1819f178a130c26284c9095a2f5c25385070a2a322c65983f306ae08842228455092615ac293802506ea0d84175831307e2))))) (q (q (q (ReplayFast.packedGroup 6 0x316c1b682d281170aec68e4083860a3132026c00b009902060d5821880f31bec03c842302ce1bdc12e86c680f30cd437983350de2002c188833d06620eac01f81ab038901be06685a2809b06ac02683c680db0f04012406b986e32841e54067933e13fc3874063986e328401240618b620e841d3405d87520eac3c04059867e1e2202ac83710720ea4419404582de254400580550f1e252402281ab025901561d58040808b08141a5833906ee2e42020c8e7101a01144ca80f1008224841458bb10b160d444eb8854809b06ac005802480831c04601804117522652020c89d052602dc02089930f42227442a88e704b20a9c5a988ad0f0a29b4047895e80831c0414b8040808b264c021c99110aa239c4c781c71ace15542ad8ba1090e13b45d482511241010605b87a1130a0ebc4af403f82d20d1a008c0110ac100ee0088cc4806f00446794035802207da00bc0110ac5005600881f4802701b4008c03700b200d40098011002a005c02a85bd0c5e18b405b81190c12178430a85cb043a0a2410a403780b200ec102803f0082010c01b80630b7d010e02c803b040a00fc02080630b7900de030800b00b201742e182cd009a011401f803706d6010a02ec03b00ba0812031c1ab032500ee030803b0c9e0e8c31a403b8076193401d83a30c65018601f8045009a018202ac04d00a90186080863080a31a6c661404d80b20134028805d835634ca02bc07902a50146028805706a5016602c83ab075e18aa02cc629075a191202ac045007e0402027cb2f049a2d52026c5bd0b820ea42df4049843a0002021c441170d00ee01d864907da18a201dc37b074621b43164037808a00fc0208add0656291201ac5b70b4216ec2d983f500aa015c20780430b4a071c59b402b842a1cb2013c0b70da100761468b7718dd006e14a843e801b22bc11288aa80130c7c056400582fa05dc56740038472079a000c001000a2c1c0418277159500060028b0701062b2c0048b4b021200e40008003001a2a6c08e84d912fe1624517809d016a2d1c0138a6705e2006c59e82ab16722cfc0d1801d06e603945798021018e1de42a885f51a3a2d4200ec2270476123200dc005160e000c000800d153625fc26c8a2f0502006c0a78d2115e5006e0018001000a2c1c0068a9b09b228bc4bf80b514ce01bc0048b4b023a16245a382f1004e020c56581090cf20804199801b04722ce41be81e50055006e0028b070006000408e8c0b09c900360028b07000600040048b4b01062b2c0068b3d003628bc0ab867904020074113822b1672117c5dc809d016a299c037825303ce2ca200ec8bd06f619fa00dc001000a2c1c0018657056200360028b0701062b2c06480d5005200040018c0b00122d2c1558b39167e068c2a8866916a212d425784b309a6129c1228b1b006a0184006801b010a104c00e82ca801b001458382ab0106068c56580c916722cfc33484b509a6091458d8a2f001a2d1c01d803714cd00ee0028b0701062b2c59f806f013e094c5db8b28806f00042c7400d800a2c1c155808303462ce456580c9167e19a425a84d3048a2c6c2598009169615445a88029021200e417880ab001900d60008005160e000c0418acb00122d2c08480390b1206bc5a3809d05e20036248800f06f90016002800916950006000800980060e12000c001160e2d2c002c3b700060812000c083159600040ae8005169604940068af3019a00d4533803f016a00242bb806d168e2cfc5a2830106e22d0c6688517096e19a42b280f716722a6c1278c631652007c0f54035801a020c0468194801b00145a58037030e299c0068b47016200145a58083159600042fb8b45008a0bec2c1400d967e061c5338005169604940418acb0002030c18285fd00da2ca410985da800b020c565836b02ba000c0028af3019a00bc25784bb006a2d1c0068b3f032a0aac59e8b4f04d616646558a2e801b003459c403586d60ed42ef400d81062b2c00281a502ba2bcc06680010006081459f85c5076a15445a3830716a10016002800d02462ce41be81e5040e00ae5a8800f836a332a002c08315960dac0028b390246003668d8b3f030e299c0418acb06d600040018a9b0192003c5a380c301be01b42fe8b2904261792002cb3f01062b2c084815d0006092c28280f50aea12d42698261044e02dc1b986f4800305740e8802b04aa00145a5811300022cfc024808315960dac006805901a500060158255056e00ac0028b4b02260004579825503a2057404183731596068c113836b006a098201bccbb15350016033806b00060e3a000c005160e020c000812918d60652002c001006e001418e8b4e800b000c6298204800300dc1888129005605745178001160e1e1c088849700b900060028a2f00e200dc1888001005609540e8815d0006020c5658b3f0346041c0668669096a12bc2698bd704c2089c05b8081086602a2002ca2f006e00ac0e8815d14ce00ec58380831596041c0668005139212cc027400581062b2c083809f00ce018c0358005168e0bcc5a885b5165209341958cc6800b00145a18319169d0016002829a8077299c31e8a2f006e0c44000802b03a2018c0ae80030222051c649826f066e10ac5a34037800200ac031806b02ba000c01d8a6701220d345838111025207440318b47009a022c5838a2f0f0e) (ReplayFast.packedGroup 6 0x54248801316c635bc63380eb01b9004e17f81d1015a048c009400f801200f43f8800916d600f456a80071542032400a800f005a2702007c01700620054011852100122dac01e8ad5000e2a840648d6f16da00b42cb8575004a0f045b48035001e29ca01ac00916d6001c550803d15aa098c1cd841916cd003e1b2800e802f00540048b6b007a2b540038aa10192040c014803908fe12b400b4031802a00f456a8007154203240148b55006210e45b0403196aa00245b5803d15aa001c5508103015a2d8c6b7837f0a5e14c425684a701e6095c6334015801200545b54023807a2b540038aa1096200245b580c9002f005c017401585da0bd41738b6316de022c5b3400f96de078c1578b3c801300f456a8007154203240818a07140a0e141d98009161601dc00a8023001e2f140cf84c3098a12b4253856519660fcc1ab84550442095c63c8b5509c233ac11881df16dd003e00380090b9200c45e08023000207540f181db165e2dbc0078b1e80470e140048b0b00ee0ecc01e8ad5000e2a840818029007200d4539804700ae2da4011848f098e0582023c015070a00245858077076600f456a80071542040c0148039008e33f201ac385006a011e01180a716d1008e00a838500122c2c03b83b3007a2b540038aa102060b9417982eb16ce2dbc5b182bb008e067c26184ad004632ca023c009000e00c46388152806b00541c28009161601dc1d9803d15aa001c5508103005200e401a8cfc802b002400a4035800e31ac018402d807a2b5400bc18316c1005603c8b0a800f000c03f8afa800700f456a8177007a2b54066804f00062da400383c3007a2b5400b8b6a800f001c0258b6a800f12d4269803d15aa0334094804f00062da4061811d06ea04240038a73002a2db403a87f1017e2d8405e80b7044e00b400981d104ca32f45aa402d807a2d8c0018b6915aa0c1c17c8b6f16ce014c04b8b2e802b2db40018b6905fe013c06183c106320d32003c03d15aa0334027800316d201cc0168047013e028c5198b3d000e02445b1400780062da4027811d006a2dbc25a84d3095e00f456a8007165e014c5b382f9002a2d54126838880a70f9c0464007809e000c5b480c3023a00f456a80390c4207a417c8b670572016c003402d80e600f456a8109096612bc066804f00062da4061811d0072014c59e803516de309458f81ef00260bfc17c8b6316ce00b415c81c9000e2cbc02dc1b10395014e01e8ad502121284027800316d2030c08e8039041e2cbc0298b6f05ea078c65b89c916c617745194003809e000c03f8afb013a02d4539805b16d600f456a8173019a1fc41958ccf005d016e027800300ca01c2001c0030097013c004cb6d077e0e12001c03d15aa01fc57d80cd00722dac08482f1000600245198c61095a1fc40bb802e8013000c0278b6d16d600f456a810900fe2bec066800916c631ac5398173089612cc00bc7f1005d000e5b68b6b009e04740e8804b0026005c519800916c6016c188800316de151c5ff8b66800707940018b5480b7013c0048b6300fe2bec01e8ad506f229cc0378b6705fa2dbc02d81e516a901be0b981d2802f0744027811d00de0c441898b6301ce02b400b823901da2dba037c04b16d60bc401e8ad500fe2bec066806f01060d143f8852102ee15b2041c3b516d501be5b583b500962dac178803d15aa01fc57d80cd009e04743f8817700de00bc20184b318c62dbc28a80a904e233345b3407f9a36013a03ac3c10b1101c65b6811d077e0e1a02dcb6f0007077c0ec8b1f00062cba027cb0b009e0ecc1dc83b716d222d45b5404f81962c2c03b8121007a2b54585816b01c632ec0108019018e2bec23e8b6705820dc40a48c8b16da32a42598c7116d2144c6688b62804700f456a8ceb0046013a01ec071161600f41dc83b716d22db45b5811b010500f60388b0b01a62dac08d80af01aa01d45d58557070e1814180830506122d9c5b18b6916de00f401680fb0142007c02d81e303b22cf42ff8b2e80eb034c5b58a5f00e22c2c03b80d316d60354057811b00ea2d9c01e80db16d20b94641862701f602845508afb0042067c265802900fe130c264831119fa29cc2878515158607441a18b6305720c4c1688a3307f202cc1848b6e81b7034c0538b6a81ab01c4585815d02ca2f0c57d40af80e2189c05740d380e20dd4065c2190409029e1de8b6c8143046c0388b0b021632b45504075814201c4053807516d9029e03880a116d20f2c19380d4814308140388b0b07720edc5b48b6b060a046c1c3407982e22d8203bc0a7014228cc6358a7280e330c445d8afb00e22dac0c48a7319062a845b6807700f22da406180cf0196229c37740cb9542032c5b5810f00e6057406e84a5097204d413480d2819f35bc18c85ea80f30ed4102407796da0f041d98afb1542032c5b58a7302ba2da417880a5065630f428e849f094612a4292834300ee02dc03c4077844e09ec10680da80e301c41df8b6c80e3045c07d894511762bec2dc8a3300e2033c55086ef018e05740c4813914e6027c03b40d594be2d9a03bc703017a0e8c1ce807681a704dc38180b1873a02f2054cb5503ae07840ee8b2f167a02a458f40ad96aa07740568b1e815f320c2e440ad96aa075c0f28b2f03862dba054c1ef17f5024e1e08b6c81230c6c619408d9982)) (q (ReplayFast.packedGroup 6 0x1742021c0b7000e00142428c0b18662874686840f0d161762007c0b70042003c1d087470e721d1439985530e6d00e660e8045005a2ea40b48477007202dc0238031008630c4617817504e61a3c08a805c808700940cd82b68063001c2d385d707160092016c169006201145d4804311921f9c03e828900de02dc43e802d0ee9010e01880451752008402180d700aa11b42284031983a01145d480210062010406b8169016e21f44178067050a07fc393807d0fcd00c60228ba9004224cc444805508ee11240208169050203643fa80b711921a141f4807d085e07ec12c803108a208d41e984ea808b2ea460e804500c205a405b802100c6035c0278393040a010c1d0876500ca1b34142869080c705a405b802108ee0a045fe806700c601c432884050ee101c610281990742010441782a50341018e05b820507b20e843b0404582d230740108063110611dc140845911820964022840b09ce14ac38b816e80c7307423b8281016e008402280d708ea21e416e87e10446036409581fd0b5a09b40318047151901860b480b717fa01841024067825604c4328402188ee05a414080211752307400680b7002611d41c9870d00ce01c411181fd00e601043dd80d90b5901ce140800d044609d427e84c109f214a405b854b08aa03641ac836280cf008423a83930e1a307405b806680e324e41d0878a80cf20741d08748804300840338ba90dc5019e5d4802100ce307405b406792721e2c1d5892c8043008440e80210e3a019c010807d183a010400680b7051207f413480130e4d019e4ad802188ee3074140800d0446019c0fe80710dda0114098870f0042116c27c4071822a05a2033cc1d001a204434b880306b21024033406f853a0022025c24b020e181a01bc1ab0312001c01b82050af2211a01bc1a5006d00f61d1839d0de500de31c80fa806b305c332400582460012011c007000100462bc80170e9900160258035017600441388077006e00f4155827d016e0214097801901f200140114011807a00d403b82ab016e195c0038011055609f4004811f050e19d40a6859c802302ec05b80750022021c00c80e50b8d00f605b803500f2195a01ac06f016a0aac0388009025e00f40ba803480df01bc03882ab00e501de02580b7181601dc03cc2ab00e211ec619404b855609e40254077915a0aac0048073816e04bc01a803d0f0a05d2038c2ab016e001c3318267115a302c0fc847b01d200241a783ff17521af2037c2ab001101b63258b5a80cb08cc228405f8006064202dc05b12e60e744b5405b8746117202cc2970011015e371828b0e61014e0b4871e809f11e405b8ba9008204fc02f8b0280730c4423c8039032e013c01c8197013211e41888039032e014c05b804680a711e402983490c45014e044860e809f022422b8664805b07f40168489037900e601c804f00fa11e405b8b03001f2ea4007404f962611e41b9803900f6013c14c8366809f11e4025c0b7027d011e14c813e80730c443308b1280530a7c0144035816e05b2017c44913d900b614181b68043105c12d401f877a01b200ac2b10566001e01082ad04f2001c00a8477003d00861568279000e00540b486c30daa0a2c343401f803e0a342b9401f8fbe0a544664015802a047415682af1906005c0f481cb176e007c30d40178baa189200ac02f055a0abc0038015002e175445d8021029a2bc41248af480430ab413c82af055a09040038169025d005e01c82ad000e005c13c8046802f0ab41578034802b0ab40038039034a057401780c1055e2d5c115801503d200840c28adb005a22f45e08016805b0dac1b88b790aee2dc2010c015005a0ab40038021008f0abc0b48243025d0056016802f055a001c1578b570456043401c815d002a189445d818900422bf453b870300e602c43a7403d917609ea01cc0151816087a018c2a705460152017c02f15460abc1248a9c805f2a5c0178015055a0abc01c8031154500e60608117035e00d60af80b680630ab4157824103ce0ab4003802f11762a3413582af153a09f411e8a9504521ada017caa315160abc32d4015805a00541568477005100b61568278805304bc004402195fa05345514017946a055c5514015835a0ab415780170a7a0abc15681ab01fa057c0d684770ae20904071802105be00a401f80150c3900a601483bf02ea008e1cc868f0046101a014c3d70ea60e64347843d00470a3402c40179896090200ac167007e17a415386c280270e44062812b127100160028af703062ae2001cc6b00062c0a007c59f026204ac3a140038c26026451c814f0006003c113823706be0ab40a0400f823a02d405b80e500320252004c00f000e01dc5854007801e001c539809f146602945b488a716d9001e635800f001200f456a8007154228cc0558b690fe2024c009815d030e2bec3778b6d065204f46b74013801e28cc0558016801f00245b5800f0caa004c539800f076600245b5803d15aa001c55080c90206008c5b387f11ad60edc0178b0b16da12cc25b80c3019e1a0c29a8329040628cc00a8381044e272412f80b708be2d52011c01314e600245b5803d15aa001c55082e704c5004e009800916d6003c1da80178b1e2da2009c00916d6003c1da8b6901720edc585803d0fe22b540038aa10192040c014803902ba00bc25784b3094e) (ReplayFast.packedGroup 5 0x9c6b988ad004100c607f809b0062120c13c82ab16ae29ac0bf8acc8063026c0178279002234c40e7402f800a026c07f8c0304f20a0401f802f00420adc045877b0eee086c308850c805f30341548c81115a15e45d1808d02b635b2008c00718620aac008401f82c630c40ba4005840a00141d28031003e00cc04186cf0da621b401740338062007c2e68005007a0a5c05b850d0066022c4368776807b00140048295013a0ea403c4033874a1dea018c01f000a0dec1ce88fc805f007c002839d11f5007e017801f000a0e941ce82908043008415b402f800a015401e4021976a005a00fc005003e014c1d4807e803f015400283a500e6021403b8061062e0232002c02f000a204c0028059100a1d043f287c7011e0a9c53b809b04fd0016017820500b200cc601827f01fe026c695806f039e011400f806b004200c4031800509320544033404580b209fc69581cf006601bc04d80ff1806011403180050649018e00b85791059011600385d7178203842d4403380b201140194059809a015438940458eaa1ebc3d983170f6100ce3b9804d11e100be031802f008a206440a88170bde1f1a017c06300de30e414a859309aa1574038802f136a216c22680330afa0f4c4d7402f80e2018c0378c390b2615741d9802f07ea10042be8852805f018c038806f1872164427185930ab20a54478885d1a5e13d44d883ef07c206e40178059115101c6031806f1872164c2ac84d5052a23cc4db872910be13d40198d2907de06e41f089b280df1c5438886c902ce0c5c389406380c601c404c808701260c5c03740a592e60eac4b540a3982e184a033c15b00ce0eac0374029875e0eb44d1400f801e00a202bc00f00ad0286007843a813f003c28c409d801e23fa04cc00f11e9025600787b48127003c4304091801e2472046c00f0ebd022e007877c8113003c4c14087801e26fa042c00f0f89020e00786d480ff003c37e407d801e1ef203dc00f127501e600788e280ef003c3e04075801e2422039c00f0f8501c600789b880df003c4de4067801e274a032c00f103d018e007881a80c3003c3a5405d960605ec5424055980602da028c0130e51013e2c78c2f0799011e00183ce808b17343f487eb009a1cdc3f383ab0fc9010e08d8192804328045d18d090775004e3dd8463007e00843e28013001a113c21485910f7e1dec613835b0f65004e01f80210f8a1d2414a8c390012162c1a882970f8a1d2414a878b002607f42a6877a807310840284027804e1432016c397001f307401c8169040a011401683111752008405b813f001e01f41d08043027604c40998055062e1daa021c0430696))) (q (q (ReplayFast.packedGroup 4 0x640088703073e107200cc51b00810036006805100320e9400f400d801a1614026870d073e201a006c00d04d2008410e80110e1a109401282890142007431d801a804b09a436980570055003601080110e1a007c1d181fb043a109437d8089123628242c984d5183206e4012800d016e0142012c29701a214f2006c00d0e1a009c0fd821d084a10dc047856b0ad2120426b8a27004a085a013c4250df60224470897b052a11bc2af8544804b0a9c03a402180221c34427839f10d1007e206801980221c3200ac0150f5e0fb43c94015802a1dbc1238796802b0dec221839d0d461eda008c3b30022001410680150356086400c83bd0c86059c010872b038e1be40808097003d00861d9820d0da1007e59983271669006610c83c90032010c320401980d22ebc0c780191909004600f80150021007e00a8721002a029400a8028802300443dc40158042007c00380148043002c10c401f80160574010801f000a04fa010c04f185e009200ac04d002a0084024874080430054000821d0e860ea439e40158eaa1d5c1d48750802305644d14005800a09fc0108255002202040d5862707b5004613f802104aa03fc04d8027000e005469881cf002e00442bc882f075a20aa013c27f013603fc241802e804309fc0028031010206ac0268c030c4e) (ReplayFast.packedGroup 3 0xae01688728043006404f82950512024200fc021004900660028018802b005456f836b171500760ae8035008d000e0018005005625d400f83a3003900ae008870d073a007a001c005027e00440168003065a004a014c3f500710086373818306420092009c011002500561b48ae2802700941028021002a004a012c05b0049009e5008872800712146058003022e06bc01d80b5005a0174051803e8007001c0168205056a009c01f8003004201441c6866716ea2a045a4886d04221d62013c3d70742000c1d2870a80430084012c0110409008603e839d012900761068019817a006437d83a90e39006e1f684508033)) (q (ReplayFast.packedGroup 2 0x1c007822702ba00dc00082d91af6005400b809911ae0fb447740038006006c0044021813200a4477401b800a08140108027000a0814146801a804f009c144839f00c9009e1cf807a803b00b4102802b004e0072015c2050dd608146b688b50055007602f801d0025000601280010dce0c84218836b0095) (q (ReplayFast.packedGroup 1 0x4198875d047e0be462a8589039a00dc00b80150041000600e80070002004c2428c0b1862103c00f400180060074155800b000a08140368023001a) (ReplayFast.packedGroup 0 0x19004a004400e80030502002c1558023001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16624 : (runProg 6 (evenMask 217) (s16624,get4 s16624 0) p16624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have good : Claims4 f s16624 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5129 u86 86) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1087,(R Z6519 u46 46),Z1087,Z1087⟩,Z2683,(R Z4294 u115 115)⟩,⟨⟨Z250,(R (R Z5323 u91 91) u120 120),Z250,Z250⟩,⟨Z1500,(R Z7027 u46 46),Z1500,Z1500⟩,Z3331,(R Z4749 u78 78)⟩,⟨⟨Z546,(R (R Z5489 u91 91) u115 115),Z546,Z546⟩,⟨(R u68 Z1859 68),(R (R Z7391 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3613,(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨(R u47 Z723 47),(R (R Z5748 u103 103) u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z2266,(R (R Z7802 u64 64) u128 128),Z2266,Z2266⟩,Z3860,(R Z4968 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5176 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),(R (R Z6778 u64 64) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2755 53),(R Z4474 u106 106)⟩,⟨⟨(R u4 Z339 4),(R (R Z5382 u107 107) u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1564,(R (R Z7136 u64 64) u128 128),Z1564,Z1564⟩,Z3386,(R (R Z4772 u78 78) u87 87)⟩,⟨⟨(R u68 Z587 68),(R (R Z5543 u106 106) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1971 u101 101) u118 118),Z7550,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,Z3691,(R (R Z4884 u78 78) u115 115)⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5791 u107 107) u109 109) u115 115),(R Z783 u32 32),(R Z783 u32 32)⟩,(R u47 Z2405 47),(R (R Z3984 u78 78) u87 87),(R (R Z5013 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5249 u87 87) u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6902,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R (R u57 Z2929 57) u59 59),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u68 Z377 68),(R Z5419 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1729,Z7191,Z1729,Z1729⟩,Z3456,(R Z4797 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5570,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z2052,(R Z7663 u46 46),Z2052,Z2052⟩,Z3754,(R (R Z4912 u86 86) u107 107)⟩,⟨⟨(R Z911 u86 86),(R Z5817 u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,Z2495,(R Z4092 u109 109),(R Z5049 u115 115)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5283 u87 87) u107 107),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1415 u32 32),Z6969,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4694 u115 115) u120 120)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5461 u91 91) u103 103) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1818,(R (R Z7282 u64 64) u128 128),Z1818,Z1818⟩,Z3563,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨Z707,(R (R (R Z5712 u103 103) u106 106) u115 115),Z707,Z707⟩,⟨(R Z2157 u46 46),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3803,(R Z4937 u91 91)⟩,⟨⟨(R u4 Z987 4),(R Z5855 u115 115),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R Z4212 u87 87) u103 103),(R (R Z5090 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5146 u86 86) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1098,(R (R (R Z6597 u64 64) u95 95) u128 128),Z1098,Z1098⟩,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5332 u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1508,(R Z7049 u46 46),Z1508,Z1508⟩,Z3341,(R (R Z4754 u78 78) u86 86)⟩,⟨⟨(R u4 Z555 4),(R (R Z5506 u91 91) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1864 68),(R Z7449 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3635,(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨Z736,(R (R (R Z5756 u106 106) u107 107) u115 115),Z736,Z736⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R Z7822 u64 64) u128 128),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3868,(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5201 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1299,Z6816,Z1299,Z1299⟩,(R u53 Z2759 53),(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R u4 Z346 4),(R (R Z5386 u107 107) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1643 96),Z7156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3415,(R (R (R Z4776 u78 78) u87 87) u109 109)⟩,⟨⟨Z599,(R (R Z5554 u107 107) u115 115),Z599,Z599⟩,⟨Z1984,(R (R Z7577 u64 64) u128 128),Z1984,Z1984⟩,Z3710,(R (R Z4890 u78 78) u120 120)⟩,⟨⟨Z793,(R Z5796 u107 107),Z793,Z793⟩,(R u47 Z2412 47),(R (R Z4010 u78 78) u106 106),(R (R Z5018 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5260 u87 87) u103 103) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1346,(R (R Z6916 u64 64) u128 128),Z1346,Z1346⟩,(R u57 Z2950 57),(R (R Z4604 u107 107) u115 115)⟩,⟨⟨(R u1 Z389 1),(R (R Z5423 u91 91) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1760 u106 106),(R (R Z7226 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z3472,(R (R (R Z4804 u78 78) u91 91) u107 107)⟩,⟨⟨Z655,(R (R Z5653 u103 103) u106 106),Z655,Z655⟩,⟨Z2071,(R Z7678 u46 46),Z2071,Z2071⟩,Z3763,(R (R Z4918 u86 86) u124 124)⟩,⟨⟨Z938,(R Z5821 u109 109),Z938,Z938⟩,(R (R Z2504 u111 111) u128 128),(R Z4142 u86 86),(R (R (R Z5070 u86 86) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5289 u87 87) u109 109) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1447,Z6990,Z1447,Z1447⟩,(R (R Z3179 u46 46) u64 64),(R (R Z4733 u78 78) u86 86)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5466 u91 91) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u4 Z1828 4),(R Z7298 u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z3575,(R (R Z4839 u78 78) u106 106)⟩,⟨⟨Z711,(R (R (R Z5720 u103 103) u107 107) u115 115),Z711,Z711⟩,⟨(R u47 Z2194 47),(R (R Z7758 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3826,Z4950⟩,⟨⟨(R u68 Z1002 68),(R (R Z5864 u115 115) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2634 u55 55) u59 59),(R Z4230 u87 87),(R (R Z5095 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5154 u86 86) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1137,Z1137⟩,(R (R Z2718 u120 120) u124 124),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨Z302,(R Z5354 u107 107),Z302,Z302⟩,⟨Z1518,(R (R Z7081 u64 64) u128 128),Z1518,Z1518⟩,Z3355,(R (R Z4761 u78 78) u86 86)⟩,⟨⟨(R u4 Z563 4),(R (R Z5533 u103 103) u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1924,(R (R Z7478 u64 64) u128 128),Z1924,Z1924⟩,Z3644,(R (R (R Z4871 u78 78) u107 107) u115 115)⟩,⟨⟨(R (R Z755 u95 95) u111 111),(R (R (R Z5764 u106 106) u109 109) u120 120),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R Z2320 u46 46),(R (R Z7836 u64 64) u128 128),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3876,(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5215 u87 87) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1310,(R Z6844 u46 46),Z1310,Z1310⟩,Z2878,(R (R Z4540 u103 103) u120 120)⟩,⟨⟨(R u4 Z353 4),(R Z5398 u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z7168 u46 46),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z3425,(R (R (R Z4781 u78 78) u87 87) u124 124)⟩,⟨⟨Z609,(R Z5559 u109 109),Z609,Z609⟩,⟨Z2030,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2030,Z2030⟩,Z3726,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨Z811,(R (R Z5803 u107 107) u120 120),Z811,Z811⟩,(R (R u47 Z2426 47) u63 63),(R Z4026 u78 78),(R (R Z5025 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5266 u87 87) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1363 u59 59),(R (R Z6931 u64 64) u128 128),(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u57 Z2954 57),(R Z4626 u109 109)⟩,⟨⟨(R u65 Z418 65),(R (R Z5445 u91 91) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1788,Z7250,Z1788,Z1788⟩,Z3505,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩,⟨⟨Z663,(R (R Z5668 u106 106) u120 120),Z663,Z663⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7687 u64 64) u128 128),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3782,(R (R Z4926 u87 87) u103 103)⟩,⟨⟨Z970,(R (R Z5830 u109 109) u115 115),Z970,Z970⟩,(R u57 (R u53 Z2518 53) 57),(R Z4166 u86 86),(R (R Z5078 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5296 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1470,Z6999,Z1470,Z1470⟩,(R Z3183 u46 46),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨Z515,(R (R (R Z5477 u91 91) u107 107) u120 120),Z515,Z515⟩,⟨(R u4 Z1836 4),(R (R Z7331 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z3583,(R (R (R Z4850 u78 78) u103 103) u107 107)⟩,⟨⟨(R u47 Z715 47),(R (R (R Z5727 u103 103) u109 109) u115 115),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u47 Z2207 47),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3833,(R (R Z4956 u91 91) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z6153 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2667,(R Z4246 u87 87),(R (R Z5104 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5162 u86 86) u107 107) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1155 u55 55),(R Z6760 u46 46),(R Z1155 u55 55),(R Z1155 u55 55)⟩,(R u53 Z2732 53),Z4394⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z5365 u103 103) u109 109),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R u96 Z1530 96),Z7116,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z3375,(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R u68 Z580 68),(R (R Z5538 u103 103) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1961,(R Z7508 u46 46),Z1961,Z1961⟩,Z3675,(R (R (R Z4878 u78 78) u109 109) u115 115)⟩,⟨⟨Z762,(R (R Z5770 u106 106) u120 120),Z762,Z762⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3881,(R (R Z5008 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5227 u87 87) u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1328,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1328,Z1328⟩,(R u57 Z2916 57),(R Z4562 u106 106)⟩,⟨⟨(R u68 Z367 68),(R Z5404 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u1 Z1663 1),Z7178,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3441,(R (R Z4789 u78 78) u106 106)⟩,⟨⟨Z637,(R (R Z5563 u109 109) u124 124),Z637,Z637⟩,⟨Z2038,(R (R Z7642 u64 64) u128 128),Z2038,Z2038⟩,Z3737,(R Z4907 u86 86)⟩,⟨⟨Z864,(R (R Z5809 u107 107) u115 115),Z864,Z864⟩,(R u47 Z2463 47),(R (R Z4038 u78 78) u124 124),(R (R Z5032 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5278 u87 87) u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1398,Z6944,Z1398,Z1398⟩,(R (R Z3073 u59 59) u64 64),(R Z4678 u120 120)⟩,⟨⟨Z459,(R (R (R Z5456 u91 91) u103 103) u109 109),Z459,Z459⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z7263 u95 95),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,Z3538,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R Z675 u46 46),(R (R Z5677 u107 107) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u57 Z2089 57),(R (R Z7722 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3789,(R (R Z4932 u87 87) u115 115)⟩,⟨⟨(R u4 Z980 4),(R Z5839 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2576,(R (R Z4194 u87 87) u91 91),(R (R Z5084 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5315 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R Z7015 u64 64) u128 128),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4744 u78 78)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5483 u91 91) u109 109) u115 115),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u68 Z1851 68),(R Z7358 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3593,(R (R (R Z4855 u78 78) u103 103) u120 120)⟩,⟨⟨Z719,(R (R Z5735 u103 103) u124 124),Z719,Z719⟩,⟨Z2245,(R (R (R Z7790 u64 64) u95 95) u128 128),Z2245,Z2245⟩,Z3840,(R (R Z4962 u91 91) u120 120)⟩,⟨⟨(R u68 Z1016 68),(R (R Z6445 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2673,(R Z4274 u106 106),(R (R Z5111 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5135 u86 86) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1088,(R (R Z6529 u64 64) u128 128),Z1088,Z1088⟩,Z2684,(R Z4298 u120 120)⟩,⟨⟨Z254,Z5328,Z254,Z254⟩,⟨Z1505,(R (R Z7030 u64 64) u128 128),Z1505,Z1505⟩,Z3335,(R (R (R Z4751 u78 78) u86 86) u87 87)⟩,⟨⟨(R u4 Z548 4),(R (R Z5490 u91 91) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u68 Z1860 68),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3620,(R (R Z4861 u78 78) u106 106)⟩,⟨⟨(R u47 Z724 47),(R (R Z5750 u103 103) u124 124),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z2267,Z7810,Z2267,Z2267⟩,Z3861,(R Z4969 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5179 u86 86) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R Z6789 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2756 53),(R Z4478 u107 107)⟩,⟨⟨(R u4 Z340 4),(R Z5383 u107 107),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1565,(R (R (R Z7144 u64 64) u95 95) u128 128),Z1565,Z1565⟩,Z3390,(R (R (R Z4773 u78 78) u87 87) u103 103)⟩,⟨⟨(R u68 Z589 68),(R (R Z5547 u106 106) u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1973 u101 101) u118 118),(R (R Z7560 u64 64) u128 128),(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,Z3692,(R (R Z4885 u78 78) u120 120)⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5792 u107 107) u109 109) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,(R u47 Z2406 47),(R Z3986 u78 78),(R Z5014 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5252 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6906,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u57 Z2947 57),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u68 Z378 68),(R (R Z5420 u91 91) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1734,(R Z7198 u46 46),Z1734,Z1734⟩,Z3469,(R (R Z4799 u78 78) u91 91)⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5581 u120 120) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z2055,(R (R Z7666 u64 64) u128 128),Z2055,Z2055⟩,Z3756,(R (R Z4913 u86 86) u109 109)⟩,⟨⟨(R Z913 u86 86),(R (R Z5818 u109 109) u115 115),(R Z913 u86 86),(R Z913 u86 86)⟩,Z2498,(R Z4104 u115 115),(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5285 u87 87) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1419 u32 32),(R (R Z6970 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4698 u115 115) u124 124)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5462 u91 91) u103 103),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u4 Z1822 4),(R (R Z7286 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3566,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z708,(R (R (R Z5714 u103 103) u106 106) u124 124),Z708,Z708⟩,⟨(R Z2159 u46 46),(R (R Z7747 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3806,Z4938⟩,⟨⟨(R u4 Z989 4),(R Z5858 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2610 u113 113) u122 122),(R (R Z4214 u87 87) u106 106),(R (R (R Z5092 u86 86) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5148 u86 86) u106 106) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z6669 u64 64) u128 128),Z1101,Z1101⟩,(R (R Z2715 u115 115) u120 120),(R Z4346 u91 91)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5333,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1509,(R (R Z7052 u64 64) u128 128),Z1509,Z1509⟩,Z3351,(R (R (R Z4757 u78 78) u86 86) u103 103)⟩,⟨⟨(R u4 Z557 4),(R Z5523 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1874 53),(R (R Z7452 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3639,(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨Z742,(R (R (R Z5757 u106 106) u107 107) u120 120),Z742,Z742⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R Z7826 u64 64) u128 128),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3873,(R Z4976 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1300,Z6821,Z1300,Z1300⟩,(R u53 Z2760 53),(R (R Z4524 u103 103) u109 109)⟩,⟨⟨(R u4 Z347 4),(R (R Z5387 u107 107) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1644 96),(R (R Z7162 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3417,(R (R Z4777 u78 78) u87 87)⟩,⟨⟨Z602,(R (R Z5555 u107 107) u120 120),Z602,Z602⟩,⟨(R u47 Z1986 47),(R (R Z7587 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,Z3713,(R (R (R Z4894 u78 78) u115 115) u120 120)⟩,⟨⟨(R u96 Z794 96),(R (R Z5798 u107 107) u120 120),(R u96 Z794 96),(R u96 Z794 96)⟩,(R u47 Z2414 47),(R (R Z4014 u78 78) u107 107),(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5261 u87 87) u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1347,Z6917,Z1347,Z1347⟩,(R u57 Z2951 57),(R (R Z4606 u107 107) u120 120)⟩,⟨⟨(R u1 Z392 1),(R Z5424 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1762 u106 106),(R (R Z7237 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3475,(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨Z657,(R (R Z5658 u103 103) u115 115),Z657,Z657⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7681 u64 64) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3775,(R Z4919 u86 86)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5823 u109 109) u115 115),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,(R (R Z2505 u111 111) u128 128),(R (R Z4148 u86 86) u103 103),(R (R Z5073 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5290 u87 87) u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1450,(R (R Z6991 u64 64) u128 128),Z1450,Z1450⟩,(R Z3180 u64 64),(R (R Z4734 u78 78) u87 87)⟩,⟨⟨Z493,(R (R (R Z5473 u91 91) u107 107) u109 109),Z493,Z493⟩,⟨(R u4 Z1831 4),(R Z7303 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z3577,(R Z4842 u78 78)⟩,⟨⟨(R u47 Z712 47),(R (R (R Z5721 u103 103) u107 107) u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u47 Z2196 47),(R (R Z7762 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3827,(R Z4952 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5866 u115 115) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2635 u55 55) u59 59),(R (R Z4234 u87 87) u115 115),(R (R (R Z5098 u86 86) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5158 u86 86) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R (R Z6730 u64 64) u128 128),Z1146,Z1146⟩,(R u53 Z2722 53),(R Z4362 u91 91)⟩,⟨⟨Z303,(R Z5360 u124 124),Z303,Z303⟩,⟨Z1519,Z7090,Z1519,Z1519⟩,Z3357,(R (R Z4762 u78 78) u86 86)⟩,⟨⟨(R u4 Z566 4),(R (R Z5534 u103 103) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1937,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1937,Z1937⟩,Z3645,(R (R (R Z4872 u78 78) u107 107) u120 120)⟩,⟨⟨(R (R Z756 u95 95) u111 111),(R (R (R Z5765 u106 106) u109 109) u124 124),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z2388,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2388,Z2388⟩,Z3877,(R (R Z5003 u103 103) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5224 u87 87) u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1311,(R (R Z6847 u64 64) u128 128),Z1311,Z1311⟩,(R (R Z2880 u55 55) u64 64),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u68 Z361 68),(R Z5399 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z3427,(R (R Z4782 u78 78) u87 87)⟩,⟨⟨Z615,(R Z5560 u109 109),Z615,Z615⟩,⟨Z2032,(R (R Z7617 u64 64) u128 128),Z2032,Z2032⟩,Z3727,(R (R Z4904 u86 86) u87 87)⟩,⟨⟨(R u1 Z814 1),(R (R Z5804 u107 107) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2454,(R (R Z4032 u78 78) u115 115),(R (R Z5026 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5268 u87 87) u106 106) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1364 u59 59),Z6935,(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u57 Z2955 57),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5446 u91 91) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1789,Z7252,Z1789,Z1789⟩,Z3527,(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨Z664,(R (R Z5669 u106 106) u124 124),Z664,Z664⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7688 u95 95),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3784,(R (R Z4927 u87 87) u106 106)⟩,⟨⟨(R u4 Z973 4),(R (R Z5833 u109 109) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u57 (R u53 Z2524 53) 57),(R (R Z4178 u86 86) u124 124),(R (R Z5079 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5305 u87 87) u115 115),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1471,(R (R Z7000 u64 64) u128 128),Z1471,Z1471⟩,(R (R Z3184 u46 46) u64 64),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z517,(R (R (R Z5478 u91 91) u107 107) u124 124),Z517,Z517⟩,⟨(R u4 Z1837 4),(R (R Z7342 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z3586,(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨Z716,(R (R (R Z5728 u103 103) u109 109) u120 120),Z716,Z716⟩,⟨(R Z2213 u59 59),(R (R (R Z7786 u64 64) u95 95) u128 128),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3835,(R (R Z4957 u91 91) u107 107)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6229 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2668,(R Z4254 u91 91),(R (R Z5105 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5163 u86 86) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1182,Z6767,Z1182,Z1182⟩,(R u53 Z2735 53),Z4398⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R Z5370 u103 103) u124 124),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1533,(R (R Z7117 u64 64) u128 128),Z1533,Z1533⟩,Z3382,(R (R Z4768 u78 78) u87 87)⟩,⟨⟨(R u68 Z581 68),(R (R Z5539 u103 103) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1963,(R (R Z7511 u64 64) u128 128),Z1963,Z1963⟩,Z3677,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩,⟨⟨Z773,(R Z5772 u106 106),Z773,Z773⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7848 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3975 u78 78),(R (R Z5009 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5228 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1331,(R (R Z6883 u64 64) u128 128),Z1331,Z1331⟩,(R u57 Z2926 57),(R Z4566 u106 106)⟩,⟨⟨(R u68 Z371 68),(R (R Z5408 u115 115) u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u65 Z1689 65),(R Z7179 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3443,(R (R Z4790 u78 78) u107 107)⟩,⟨⟨Z639,(R Z5564 u109 109),Z639,Z639⟩,⟨Z2042,Z7650,Z2042,Z2042⟩,Z3738,(R Z4909 u86 86)⟩,⟨⟨Z879,(R (R (R Z5811 u107 107) u120 120) u124 124),Z879,Z879⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4040 u78 78) u124 124),(R (R Z5033 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5280 u87 87) u107 107) u115 115),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1403,(R (R Z6945 u64 64) u128 128),Z1403,Z1403⟩,(R (R Z3074 u59 59) u64 64),(R Z4682 u124 124)⟩,⟨⟨Z461,(R (R Z5457 u91 91) u103 103),Z461,Z461⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R (R Z7264 u64 64) u95 95) u128 128),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z3539,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R Z677 u46 46),(R (R Z5684 u109 109) u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u57 Z2095 57),(R (R Z7726 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3792,(R (R Z4933 u87 87) u120 120)⟩,⟨⟨(R u4 Z982 4),(R (R Z5843 u115 115) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2581,(R (R Z4196 u87 87) u91 91),(R (R Z5085 u86 86) u124 124)⟩⟩,⟨⟨⟨Z228,(R (R Z5316 u91 91) u103 103),Z228,Z228⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z7017,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z4746 u78 78) u115 115)⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R (R Z5484 u91 91) u109 109) u120 120),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u68 Z1853 68),(R (R Z7361 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z3594,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨(R u47 Z720 47),(R (R (R Z5744 u103 103) u115 115) u124 124),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z2248,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2248,Z2248⟩,Z3854,(R (R Z4963 u91 91) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R (R Z6489 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2675,(R Z4278 u107 107),(R (R Z5112 u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5139 u86 86) u103 103) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1090,(R (R Z6565 u64 64) u128 128),Z1090,Z1090⟩,Z2689,(R Z4302 u124 124)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5329 u103 103),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1506,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1506,Z1506⟩,Z3337,(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R u4 Z551 4),(R Z5492 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1862 68),(R (R Z7397 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3632,(R (R (R Z4863 u78 78) u106 106) u115 115)⟩,⟨⟨Z732,(R (R (R Z5753 u106 106) u107 107) u109 109),Z732,Z732⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R Z7817 u64 64) u128 128),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3862,(R Z4970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5187 u86 86) u120 120) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1248 57),(R (R Z6792 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2757 53),(R Z4498 u120 120)⟩,⟨⟨(R u4 Z341 4),(R Z5384 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1567,Z7147,Z1567,Z1567⟩,Z3412,(R (R (R Z4774 u78 78) u87 87) u106 106)⟩,⟨⟨(R u68 Z590 68),(R (R Z5551 u107 107) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1976 u118 118),(R (R Z7566 u64 64) u128 128),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3696,(R Z4887 u78 78)⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,(R u47 Z2408 47),(R (R Z3992 u78 78) u91 91),(R (R Z5016 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6910,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u57 Z2948 57),(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u68 Z379 68),(R (R Z5421 u91 91) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1735,Z7200,Z1735,Z1735⟩,Z3470,(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z653,(R Z5582 u120 120),Z653,Z653⟩,⟨Z2056,(R (R Z7672 u64 64) u128 128),Z2056,Z2056⟩,Z3757,(R (R Z4916 u86 86) u115 115)⟩,⟨⟨(R Z916 u86 86),(R (R Z5819 u109 109) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,(R Z2502 u111 111),(R (R Z4130 u86 86) u91 91),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5287 u87 87) u109 109) u115 115),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1431 96),Z6980,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4702 u115 115)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u4 Z1825 4),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z3568,(R Z4824 u78 78)⟩,⟨⟨(R u47 Z709 47),(R (R Z5715 u103 103) u106 106),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z2161 u46 46),Z7749,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3809,(R Z4942 u106 106)⟩,⟨⟨(R u4 Z990 4),(R Z5860 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R Z4220 u87 87) u107 107),(R (R (R Z5093 u86 86) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R Z6673 u46 46),Z1134,Z1134⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z281,(R Z5336 u120 120),Z281,Z281⟩,⟨Z1510,(R (R Z7067 u64 64) u128 128),Z1510,Z1510⟩,Z3352,(R (R (R Z4758 u78 78) u86 86) u106 106)⟩,⟨⟨(R u4 Z560 4),(R Z5524 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u53 Z1879 53),(R Z7459 u95 95),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3641,(R (R Z4869 u78 78) u107 107)⟩,⟨⟨(R Z753 u111 111),(R (R Z5761 u106 106) u109 109),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z2293 u107 107) u124 124),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3874,Z4977⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5213 u87 87) u91 91) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1302,Z6827,Z1302,Z1302⟩,(R u53 Z2762 53),(R (R Z4536 u103 103) u115 115)⟩,⟨⟨(R u4 Z351 4),(R Z5390 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1646 96),Z7165,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3422,(R (R (R Z4779 u78 78) u87 87) u115 115)⟩,⟨⟨Z603,(R (R Z5556 u107 107) u124 124),Z603,Z603⟩,⟨Z1990,(R Z7593 u46 46),Z1990,Z1990⟩,Z3719,(R (R (R Z4895 u78 78) u115 115) u124 124)⟩,⟨⟨(R u96 Z803 96),(R (R Z5799 u107 107) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u47 Z2416 47),(R Z4022 u78 78),(R (R Z5021 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5264 u87 87) u103 103) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1349,(R Z6923 u95 95),Z1349,Z1349⟩,(R u57 Z2952 57),(R (R Z4612 u107 107) u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5429 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1782,(R (R Z7247 u64 64) u128 128),Z1782,Z1782⟩,Z3489,(R (R Z4806 u78 78) u91 91)⟩,⟨⟨Z658,(R (R Z5663 u106 106) u107 107),Z658,Z658⟩,⟨(R Z2078 u103 103),(R Z7683 u46 46),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3776,(R (R Z4922 u87 87) u91 91)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z5828 u109 109) u115 115) u120 120),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,(R Z2506 u128 128),(R (R Z4150 u86 86) u106 106),(R Z5074 u86 86)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5293 u87 87) u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1461,(R Z6992 u95 95),Z1461,Z1461⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z512,(R (R Z5474 u91 91) u107 107),Z512,Z512⟩,⟨(R u4 Z1833 4),(R (R Z7306 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3579,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z713,(R (R (R Z5722 u103 103) u107 107) u124 124),Z713,Z713⟩,⟨Z2198,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2198,Z2198⟩,Z3829,(R Z4954 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5869 u120 120) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2639 u55 55) u59 59),(R (R Z4238 u87 87) u120 120),(R (R Z5100 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5160 u86 86) u107 107) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1151 u55 55),(R Z6744 u46 46),(R Z1151 u55 55),(R Z1151 u55 55)⟩,(R u53 Z2725 53),(R Z4380 u103 103)⟩,⟨⟨(R Z329 u103 103),(R (R Z5363 u103 103) u106 106),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1520,(R (R Z7094 u64 64) u128 128),Z1520,Z1520⟩,Z3359,(R (R (R Z4764 u78 78) u86 86) u120 120)⟩,⟨⟨(R u68 Z574 68),(R Z5535 u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1948 u46 46),(R (R Z7488 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3647,(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨(R (R Z757 u95 95) u111 111),(R (R Z5766 u106 106) u109 109),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R Z7842 u64 64) u128 128),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3878,(R Z5006 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5225 u87 87) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1313,(R (R (R Z6855 u64 64) u95 95) u128 128),Z1313,Z1313⟩,(R (R Z2881 u55 55) u64 64),(R Z4548 u103 103)⟩,⟨⟨(R u68 Z365 68),Z5401,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z7172 u64 64) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z3428,(R (R Z4784 u78 78) u91 91)⟩,⟨⟨Z620,(R (R Z5561 u109 109) u115 115),Z620,Z620⟩,⟨Z2033,(R (R Z7622 u64 64) u128 128),Z2033,Z2033⟩,Z3732,(R Z4905 u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5807 u107 107) u115 115) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u47 Z2459 47),(R (R Z4034 u78 78) u120 120),(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5269 u87 87) u106 106) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1394,(R Z6937 u95 95),Z1394,Z1394⟩,(R u57 Z2956 57),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨Z440,(R (R (R Z5454 u91 91) u103 103) u106 106),Z440,Z440⟩,⟨Z1790,(R (R Z7256 u64 64) u128 128),Z1790,Z1790⟩,Z3531,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z666,(R (R Z5675 u107 107) u115 115),Z666,Z666⟩,⟨(R Z2082 u120 120),(R (R Z7696 u64 64) u128 128),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3786,(R (R Z4928 u87 87) u107 107)⟩,⟨⟨(R u4 Z976 4),(R (R Z5835 u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u57 (R u53 Z2525 53) 57),(R Z4182 u86 86),(R Z5081 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5307 u87 87) u120 120) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1472,(R Z7007 u95 95),Z1472,Z1472⟩,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R (R Z4742 u78 78) u107 107)⟩,⟨⟨Z518,(R (R Z5479 u91 91) u107 107),Z518,Z518⟩,⟨(R u4 Z1838 4),(R (R Z7352 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3589,(R (R Z4852 u78 78) u103 103)⟩,⟨⟨Z717,(R (R (R Z5729 u103 103) u109 109) u124 124),Z717,Z717⟩,⟨Z2242,(R (R Z7787 u46 46) u95 95),Z2242,Z2242⟩,Z3837,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨(R u68 Z1013 68),Z6249,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2671,Z4258,(R (R Z5107 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5169 u86 86) u109 109) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1186,Z6768,Z1186,Z1186⟩,(R (R u53 Z2736 53) u55 55),(R Z4410 u124 124)⟩,⟨⟨Z334,(R (R Z5374 u106 106) u109 109),Z334,Z334⟩,⟨(R u96 Z1539 96),(R (R Z7127 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z3384,(R (R (R Z4769 u78 78) u87 87) u91 91)⟩,⟨⟨(R u68 Z583 68),(R Z5540 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1965,(R (R Z7521 u64 64) u128 128),Z1965,Z1965⟩,Z3689,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5779 u106 106) u115 115) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u47 Z2402 47),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R (R Z3978 u78 78) u86 86),(R Z5010 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5231 u87 87) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1335 u89 89),Z6899,(R Z1335 u89 89),(R Z1335 u89 89)⟩,(R u57 Z2927 57),(R Z4567 u106 106)⟩,⟨⟨(R u68 Z372 68),(R (R Z5412 u120 120) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1706 u101 101) u105 105) u113 113),(R Z7184 u46 46),(R (R (R Z1706 u101 101) u105 105) u113 113),(R (R (R Z1706 u101 101) u105 105) u113 113)⟩,Z3445,(R (R Z4795 u78 78) u120 120)⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5567 u115 115),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z2044,(R (R Z7651 u64 64) u128 128),Z2044,Z2044⟩,Z3739,(R (R Z4910 u86 86) u103 103)⟩,⟨⟨Z882,(R (R Z5812 u107 107) u120 120),Z882,Z882⟩,Z2491,(R Z4080 u103 103),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5281 u87 87) u107 107) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1404,Z6957,Z1404,Z1404⟩,(R (R Z3075 u59 59) u64 64),(R Z4683 u124 124)⟩,⟨⟨Z462,(R (R (R Z5459 u91 91) u103 103) u115 115),Z462,Z462⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),Z7272,(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,Z3540,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨Z705,(R (R (R Z5708 u103 103) u106 106) u107 107),Z705,Z705⟩,⟨Z2140,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2140,Z2140⟩,Z3799,(R (R Z4934 u87 87) u124 124)⟩,⟨⟨(R u4 Z984 4),(R Z5845 u115 115),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2602,(R Z4198 u87 87),(R Z5086 u86 86)⟩⟩,⟨⟨⟨Z248,(R (R Z5319 u91 91) u109 109),Z248,Z248⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R Z7021 u64 64) u128 128),(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,Z3317,(R (R Z4747 u78 78) u120 120)⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R (R Z5485 u91 91) u109 109) u124 124),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u68 Z1854 68),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3595,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u47 Z721 47),(R (R Z5745 u103 103) u115 115),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z2254,(R (R (R Z7796 u64 64) u95 95) u128 128),Z2254,Z2254⟩,Z3858,(R Z4964 u91 91)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6491 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2677,Z4286,(R Z5113 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5145 u86 86) u103 103) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R Z6567 u64 64) u128 128),Z1093,Z1093⟩,(R (R (R Z2713 u115 115) u120 120) u124 124),(R Z4314 u91 91)⟩,⟨⟨(R Z277 u86 86),(R Z5331 u107 107),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1507,(R (R Z7036 u64 64) u128 128),Z1507,Z1507⟩,Z3339,(R (R (R Z4753 u78 78) u86 86) u91 91)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5503 u91 91) u120 120) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1863 68),(R (R Z7433 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3633,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩,⟨⟨Z733,(R (R Z5754 u106 106) u107 107),Z733,Z733⟩,⟨(R (R Z2290 u106 106) u107 107),Z7818,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3866,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5190 u86 86) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1288,(R (R Z6805 u64 64) u128 128),Z1288,Z1288⟩,(R u53 Z2758 53),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z345 4),(R (R Z5385 u107 107) u115 115),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1570,Z7150,Z1570,Z1570⟩,Z3413,(R (R (R Z4775 u78 78) u87 87) u107 107)⟩,⟨⟨(R u68 Z592 68),(R Z5552 u107 107),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u47 Z1982 47),Z7576,(R u47 Z1982 47),(R u47 Z1982 47)⟩,Z3707,(R (R Z4889 u78 78) u115 115)⟩,⟨⟨(R u96 Z792 96),(R (R Z5794 u107 107) u109 109),(R u96 Z792 96),(R u96 Z792 96)⟩,(R u47 Z2410 47),(R Z4002 u78 78),(R (R Z5017 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z5259 u87 87) u103 103) u107 107),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1343,(R Z6913 u46 46),Z1343,Z1343⟩,(R u57 Z2949 57),(R Z4599 u107 107)⟩,⟨⟨Z387,(R (R Z5422 u91 91) u107 107),Z387,Z387⟩,⟨Z1738,(R (R Z7201 u64 64) u128 128),Z1738,Z1738⟩,Z3471,(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨Z654,(R Z5584 u124 124),Z654,Z654⟩,⟨Z2067,(R (R Z7677 u64 64) u128 128),Z2067,Z2067⟩,Z3762,(R (R Z4917 u86 86) u120 120)⟩,⟨⟨Z935,(R (R Z5820 u109 109) u124 124),Z935,Z935⟩,(R (R Z2503 u111 111) u128 128),(R Z4134 u86 86),(R (R (R Z5064 u86 86) u87 87) u107 107)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z6981 u64 64) u128 128),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z3158,(R Z4714 u120 120)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5465 u91 91) u106 106) u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u4 Z1827 4),(R (R Z7292 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3569,(R (R Z4838 u78 78) u103 103)⟩,⟨⟨Z710,(R (R (R Z5717 u103 103) u107 107) u109 109),Z710,Z710⟩,⟨Z2191,(R (R Z7753 u64 64) u128 128),Z2191,Z2191⟩,Z3823,(R Z4948 u120 120)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5863 u115 115) u120 120) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2623,(R (R Z4222 u87 87) u109 109),(R (R (R Z5094 u86 86) u91 91) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R (R Z6685 u64 64) u128 128),Z1135,Z1135⟩,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨Z301,Z5338,Z301,Z301⟩,⟨Z1517,(R Z7078 u46 46),Z1517,Z1517⟩,Z3353,(R (R (R Z4759 u78 78) u86 86) u107 107)⟩,⟨⟨(R u4 Z561 4),(R (R Z5532 u103 103) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1885 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3642,(R (R Z4870 u78 78) u107 107)⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R (R Z5763 u106 106) u109 109) u115 115),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7832 u64 64) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3875,(R Z4992 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5214 u87 87) u91 91) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1305,(R (R Z6828 u64 64) u128 128),Z1305,Z1305⟩,(R u53 Z2763 53),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R u4 Z352 4),(R (R Z5394 u109 109) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1649 96),(R (R Z7166 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3424,(R (R (R Z4780 u78 78) u87 87) u120 120)⟩,⟨⟨Z607,(R Z5557 u107 107),Z607,Z607⟩,⟨(R u47 Z1995 47),(R (R Z7596 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3725,(R (R Z4899 u78 78) u120 120)⟩,⟨⟨(R Z806 u78 78),(R (R Z5802 u107 107) u115 115),(R Z806 u78 78),(R Z806 u78 78)⟩,(R u47 Z2419 47),(R Z4023 u78 78),(R (R Z5024 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1358,(R Z6928 u46 46),Z1358,Z1358⟩,(R u57 Z2953 57),(R Z4616 u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R Z5443 u91 91) u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,(R Z7248 u95 95),Z1787,Z1787⟩,Z3498,(R (R (R Z4808 u78 78) u91 91) u115 115)⟩,⟨⟨Z660,(R (R Z5664 u106 106) u109 109),Z660,Z660⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3780,(R Z4923 u87 87)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z5829 u109 109) u115 115) u124 124),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4154 u86 86) u107 107),(R (R Z5077 u86 86) u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5294 u87 87) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1469,(R Z6997 u46 46),Z1469,Z1469⟩,(R (R Z3182 u46 46) u64 64),(R Z4737 u78 78)⟩,⟨⟨Z514,(R (R (R Z5476 u91 91) u107 107) u115 115),Z514,Z514⟩,⟨(R u4 Z1834 4),(R (R Z7319 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z3581,(R (R (R Z4849 u78 78) u103 103) u106 106)⟩,⟨⟨(R u47 Z714 47),(R (R Z5723 u103 103) u107 107),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u47 Z2202 47),(R (R Z7768 u64 64) u128 128),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3830,(R (R Z4955 u91 91) u103 103)⟩,⟨⟨(R u68 Z1008 68),Z6105,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2666,(R (R Z4242 u87 87) u124 124),(R Z5103 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1153 u55 55),(R (R Z6747 u64 64) u128 128),(R Z1153 u55 55),(R Z1153 u55 55)⟩,(R u53 Z2731 53),(R Z4382 u106 106)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z5364 u103 103) u107 107),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R u96 Z1527 96),(R (R Z7106 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z3373,(R (R (R Z4765 u78 78) u86 86) u124 124)⟩,⟨⟨(R u68 Z577 68),(R (R Z5537 u103 103) u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1949 u46 46),Z7499,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3651,(R (R Z4876 u78 78) u109 109)⟩,⟨⟨Z758,(R (R Z5769 u106 106) u115 115),Z758,Z758⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z7844 u46 46),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3879,(R (R Z5007 u103 103) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5226 u87 87) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1326,(R (R Z6873 u64 64) u128 128),Z1326,Z1326⟩,(R (R Z2883 u55 55) u64 64),(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R u68 Z366 68),(R Z5403 u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z7173,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z3430,(R Z4785 u78 78)⟩,⟨⟨Z621,(R (R Z5562 u109 109) u120 120),Z621,Z621⟩,⟨Z2035,(R (R Z7632 u64 64) u128 128),Z2035,Z2035⟩,Z3733,(R (R Z4906 u86 86) u91 91)⟩,⟨⟨(R (R (R Z859 u85 85) u89 89) u113 113),(R (R (R Z5808 u107 107) u115 115) u124 124),(R (R (R Z859 u85 85) u89 89) u113 113),(R (R (R Z859 u85 85) u89 89) u113 113)⟩,(R u47 Z2461 47),(R (R Z4036 u78 78) u120 120),(R (R Z5031 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5277 u87 87) u107 107) u109 109),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1396,(R Z6942 u46 46),Z1396,Z1396⟩,Z3072,(R Z4674 u115 115)⟩,⟨⟨Z447,(R (R (R Z5455 u91 91) u103 103) u107 107),Z447,Z447⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z7261 u46 46) u95 95),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,Z3536,(R Z4814 u78 78)⟩,⟨⟨Z669,(R (R Z5676 u107 107) u120 120),Z669,Z669⟩,⟨(R u57 Z2086 57),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3787,(R (R Z4929 u87 87) u109 109)⟩,⟨⟨(R u4 Z978 4),(R Z5838 u115 115),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2560,(R Z4190 u87 87),(R (R Z5083 u86 86) u115 115)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5310 u87 87) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1473,(R (R (R Z7008 u64 64) u95 95) u128 128),Z1473,Z1473⟩,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨Z519,(R (R Z5481 u91 91) u109 109),Z519,Z519⟩,⟨(R u68 Z1848 68),(R Z7353 u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3591,(R (R (R Z4854 u78 78) u103 103) u115 115)⟩,⟨⟨(R u47 Z718 47),(R (R Z5730 u103 103) u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z2243,(R Z7789 u95 95),Z2243,Z2243⟩,Z3839,(R (R Z4961 u91 91) u115 115)⟩,⟨⟨(R u68 Z1015 68),(R (R Z6345 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2672,Z4266,(R Z5108 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5170 u86 86) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z6775 u46 46),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,(R u53 Z2754 53),Z4414⟩,⟨⟨(R u4 Z335 4),(R (R Z5379 u106 106) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z7133 u46 46),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z3385,(R (R Z4770 u78 78) u87 87)⟩,⟨⟨(R u68 Z586 68),(R (R Z5542 u106 106) u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1968,(R (R Z7530 u64 64) u128 128),Z1968,Z1968⟩,Z3690,(R (R Z4881 u78 78) u109 109)⟩,⟨⟨Z780,(R (R Z5789 u107 107) u109 109),Z780,Z780⟩,(R u47 Z2403 47),(R (R Z3982 u78 78) u87 87),(R (R Z5012 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5247 u87 87) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6901,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u57 Z2928 57),(R (R Z4574 u106 106) u120 120)⟩,⟨⟨(R u68 Z373 68),(R Z5413 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1712,(R (R Z7187 u64 64) u128 128),Z1712,Z1712⟩,Z3446,(R (R Z4796 u78 78) u124 124)⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5568 u120 120),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z2050,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2050,Z2050⟩,Z3741,(R (R Z4911 u86 86) u106 106)⟩,⟨⟨Z888,(R (R Z5814 u107 107) u124 124),Z888,Z888⟩,Z2493,(R Z4088 u107 107),(R (R Z5048 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5282 u87 87) u107 107) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1409,(R (R Z6958 u64 64) u128 128),Z1409,Z1409⟩,(R Z3076 u59 59),Z4686⟩,⟨⟨Z464,(R (R (R Z5460 u91 91) u103 103) u120 120),Z464,Z464⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z7277 u64 64) u128 128),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,Z3543,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z706,(R (R (R Z5709 u103 103) u106 106) u109 109),Z706,Z706⟩,⟨Z2151,(R (R Z7737 u46 46) u95 95),Z2151,Z2151⟩,Z3801,(R Z4935 u87 87)⟩,⟨⟨(R u4 Z986 4),(R Z5848 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),(R Z4206 u87 87),(R (R Z5088 u86 86) u91 91)⟩⟩,⟨⟨⟨Z249,(R Z5320 u91 91),Z249,Z249⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R Z7026 u64 64) u128 128),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,Z3319,(R (R Z4748 u78 78) u124 124)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5486 u91 91) u109 109),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u68 Z1857 68),(R (R Z7387 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z3596,(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨Z722,(R (R (R Z5747 u103 103) u120 120) u124 124),Z722,Z722⟩,⟨Z2264,Z7801,Z2264,Z2264⟩,Z3859,Z4967⟩,⟨⟨(R u53 Z1038 53),(R Z6517 u46 46),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2679,Z4290,(R (R Z5128 u86 86) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16624 ok16624)
