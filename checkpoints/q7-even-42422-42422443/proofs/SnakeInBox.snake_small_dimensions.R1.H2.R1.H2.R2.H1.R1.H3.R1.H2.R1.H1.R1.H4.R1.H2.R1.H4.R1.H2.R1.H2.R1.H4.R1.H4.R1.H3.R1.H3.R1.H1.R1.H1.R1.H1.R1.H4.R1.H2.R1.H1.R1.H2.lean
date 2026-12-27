import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080976068271767559) (lf 155653) (lf 155653)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441649815) (lf 1044959922616074328) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315055288) (lf 8560181047596826542106) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 112711552835723) (lf 1144031961552699420) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796951) (lf 9372081016405773746266) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825364418639) (lf 846753702068322316) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326221) (lf 140748494864420) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477275) (lf 139646433280030) (lf 33537319477275) (lf 33537319477275)) (node (lf 55530505150531) (lf 1130524462816133142) (lf 55530505150531) (lf 55530505150531)) (node (lf 893003) (lf 7305739393590442262542) (lf 893003) (lf 893003)) (node (lf 3539277) (lf 8117450201319434911804) (lf 3539277) (lf 3539277))) (node (node (lf 783718705347707014) (lf 112162668904506) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939109294114947084) (lf 140754334040102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992464) (lf 7969840199041750106134) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3441021))) (node (node (node (lf 303109) (lf 245788) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 8855464088253328293964) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691900403601495359512) (lf 639588118269378572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050138345532) (lf 6789149504627947126816) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 927837190414786694) (lf 11543085086) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 94905178124558541550665770) (lf 9372081032898448162936) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752254075040) (lf 8560262104693537964044) (lf 140752254075040) (lf 140752254075040)) (node (lf 3211553) (lf 140748629196838) (lf 3211553) (lf 3211553))) (node (node (lf 18144022421519) (lf 138550008840236) (lf 18144022421519) (lf 18144022421519)) (node (lf 98531217785703672605851654) (lf 1022435873004388378) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 972855591146553358) (lf 1958091) (lf 1958091)) (node (lf 3293529) (lf 140750105591868) (lf 3293529) (lf 3293529))) (node (node (lf 11342766245) (lf 9150566947541339553850) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 124806918553656) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974931) (lf 1153030366324899862) (lf 974931) (lf 974931)) (lf 117653515763717))) (node (node (node (lf 335897) (lf 139646432886812) (lf 335897) (lf 335897)) (node (lf 91882494582086001678942224) (lf 9371909873022863589454) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 104576584825608357357961290) (lf 693631314737446924) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388927) (lf 7305757417884556427296) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805715085) (lf 13690830878) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860061) (lf 124803965763596) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474179749) (lf 1153003977508569102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 8117459201921619902512) (lf 3244337) (lf 3244337))) (node (node (lf 86441664369572614550798358) (lf 11677777966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5973352521) (lf 124805307826208) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 6936696430122569564182) (lf 8389500973) (lf 8389500973)) (node (lf 3424613) (lf 990900775847329862) (lf 3424613) (lf 3424613))) (node (node (lf 3959775243) (lf 13825261646) (lf 3959775243) (lf 3959775243)) (node (lf 12396716465226540220488) (lf 1044938474623098940) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8389599349) (lf 7010483408616565243930) (lf 8389599349) (lf 8389599349)) (lf 1144008871808172039))) (node (node (node (lf 11476770955) (lf 1026932871938015260) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 68725718491165) (lf 747674510265991180) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 891800692518862880) (lf 3162371) (lf 3162371))) (node (node (lf 5972959257) (lf 113256543404062) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 1022438071222370318) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454227529) (lf 8560009904213916385294) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277117) (lf 855785089639366712) (lf 3277117) (lf 3277117))) (node (node (lf 55528357437477) (lf 14630469686) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980291) (lf 1022435873675477028) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 7010555464011580047382) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 140751984640088) (lf 3441009) (lf 3441009))) (node (node (lf 33538124849165) (lf 138553095848026) (lf 33538124849165) (lf 33538124849165)) (node (lf 1810643) (lf 140754334285892) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 8560081968405024210970) (lf 17114783959) (lf 17114783959)) (lf 835589)))) (node (node (node (node (lf 548871) (lf 1144026464598868044) (lf 548871) (lf 548871)) (node (lf 8707709976289488486540) (lf 927853680270098508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108004270019068102) (lf 138003474006108) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1024123) (lf 140747823775770) (lf 1024123) (lf 1024123))) (node (node (lf 112161729912970) (lf 1135026961187029020) (lf 112161729912970) (lf 112161729912970)) (node (lf 34638307581975) (lf 9298240002412830916708) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913148743045081579550) (lf 855760901323079692) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 792724800190939174) (lf 3260687) (lf 3260687))) (node (node (lf 51131384569883) (lf 7600842279266732589100) (lf 51131384569883) (lf 51131384569883)) (node (lf 11953940559313576148996) (lf 140754333909014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 846754801579950094) (lf 909355) (lf 909355)) (node (lf 3178833) (lf 891816086621175868) (lf 3178833) (lf 3178833))) (node (node (lf 95668720124038) (lf 125356808634426) (lf 95668720124038) (lf 95668720124038)) (node (lf 1062970472097464516) (lf 1022421580829409328) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057856689) (lf 1153024868766679062) (lf 132507057856689) (lf 132507057856689)) (lf 3359103))) (node (node (node (lf 319495) (lf 119852807471132) (lf 319495) (lf 319495)) (node (lf 105015105872015) (lf 1117004865827815500) (lf 105015105872015) (lf 105015105872015)) (node (lf 16711885015) (lf 5682272791614206427148) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910140) (lf 7231916398394055458848) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2214731791) (lf 11677319198) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 1022399588180606988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811043) (lf 1044912086343991308) (lf 811043) (lf 811043)) (node (lf 3178789) (lf 828759094768107568) (lf 3178789) (lf 3178789))) (node (node (lf 52229017165839) (lf 8043744281021662281772) (lf 52229017165839) (lf 52229017165839)) (node (lf 927851487757353094) (lf 137999044821018) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056395) (lf 1153049057485979662) (lf 2056395) (lf 2056395)) (node (lf 3440987) (lf 990896377935134782) (lf 3440987) (lf 3440987))) (node (node (lf 11879653541) (lf 9298239979323086733370) (lf 11879653541) (lf 11879653541)) (node (lf 130855776895174) (lf 882808887701962812) (lf 130855776895174) (lf 130855776895174)) (node (lf 111830139851395718072385586) (lf 8117540252421261557782) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105950))) (node (node (node (lf 1384583) (lf 13825064988) (lf 1384583) (lf 1384583)) (node (lf 97318524526737) (lf 9371927887421373104206) (lf 97318524526737) (lf 97318524526737)) (node (lf 104576584825607806998102042) (lf 6936696424625011425292) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148555360443678910) (lf 8560136014899087638560) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1812127763) (lf 15301640222) (lf 1812127763) (lf 1812127763)) (node (lf 16980091067) (lf 1022399588314824718) (lf 16980091067) (lf 16980091067)) (node (lf 1062975421309026468) (lf 8117261024846317568014) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178809) (lf 990888681219424304) (lf 3178809) (lf 3178809))) (node (node (lf 18144022470681) (lf 139649654702126) (lf 18144022470681) (lf 18144022470681)) (node (lf 14564270279) (lf 124805307940896) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 720658409120333846) (lf 16175177933) (lf 16175177933)) (node (lf 3408231) (lf 972886377472131142) (lf 3408231) (lf 3408231))) (node (node (lf 11611234443) (lf 139651802185806) (lf 11611234443) (lf 11611234443)) (node (lf 12396716465226405969936) (lf 140754334220348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523817079) (lf 8117288053041151606810) (lf 8523817079) (lf 8523817079)) (lf 117656804573238))) (node (node (node (lf 13624270987) (lf 981897974504865820) (lf 13624270987) (lf 13624270987)) (node (lf 1466531) (lf 9371972927815693402198) (lf 1466531) (lf 1466531)) (node (lf 16980353243) (lf 6936768482219049484300) (lf 16980353243) (lf 16980353243)) (node (lf 3547567) (lf 87967239110688) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 1144027563506122782) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819316910) (lf 140754333843470) (lf 12819316910) (lf 12819316910)) (node (lf 108807751488355205353373736) (lf 8117315068041846112270) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195205) (lf 882806688343162936) (lf 3195205) (lf 3195205))) (node (node (lf 11342749859) (lf 16912449590) (lf 11342749859) (lf 11342749859)) (node (lf 14698537163) (lf 140752723410980) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 792716004097916950) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 140753058463838) (lf 3424627) (lf 3424627))) (node (node (lf 90673421238059478307651596) (lf 136354743648356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1810629) (lf 124807858077766) (lf 1810629) (lf 1810629)) (node (lf 13872496543863466164312) (lf 846761397710192666) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 16643981317)))) (node (node (node (node (lf 548883) (lf 1026938371845161046) (lf 548883) (lf 548883)) (node (lf 34637904994343) (lf 8043744298613848326220) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270018969750) (lf 127558583386206) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 8560280126788628873242) (lf 2072827) (lf 2072827))) (node (node (lf 81605370651179753903570950) (lf 1117018059967332380) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 66524279136297) (lf 9372081021903331885156) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832836769) (lf 8560172032700990390284) (lf 14832836769) (lf 14832836769)) (node (lf 3293463) (lf 8117396146029278461990) (lf 3293463) (lf 3293463))) (node (node (lf 51131384569869) (lf 102266124582956) (lf 51131384569869) (lf 51131384569869)) (node (lf 13758963909) (lf 1022413882771505178) (lf 13758963909) (lf 13758963909)) (node (lf 109412288176133264657432618) (lf 855762000834707470) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 140750105477180) (lf 3342673) (lf 3342673))) (node (node (lf 3825541159) (lf 138550948364346) (lf 3825541159) (lf 3825541159)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107210014896) (lf 8560145016600784257046) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3473791))) (node (node (node (lf 1368199) (lf 139646432690204) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 9372062994310682837068) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16711885001) (lf 8117243009348296425484) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529118) (lf 8560081971703559094304) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3288473613) (lf 113254932594718) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 846753702403866636) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 5903633721598635327502) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 846773493277622320) (lf 3326245) (lf 3326245))) (node (node (lf 52228882915351) (lf 927837185984872494) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646665) (lf 1022408385615937568) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 7010456384819777716246) (lf 7584194661) (lf 7584194661)) (node (lf 3178845) (lf 107758448410692) (lf 3178845) (lf 3178845))) (node (node (lf 15637815465) (lf 125358016593996) (lf 15637815465) (lf 15637815465)) (node (lf 130855776862350) (lf 103360737443900) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023603) (lf 8560280124589605617686) (lf 2023603) (lf 2023603)) (lf 9060532254))) (node (node (node (lf 1646761) (lf 835612) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 9371972923417646891086) (lf 132503030833321) (lf 132503030833321)) (node (lf 1126020867820241050) (lf 720652911562194956) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304358969585) (lf 855771896439357472) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 84023517438318590189256710) (lf 16912449566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 6493974567954688507918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309881) (lf 8117540266714912718896) (lf 3309881) (lf 3309881))) (node (node (lf 1297054836503805968) (lf 8855419035764380090414) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1044953874296258756) (lf 1022408385884373028) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676909) (lf 1153009475603660822) (lf 15906676909) (lf 15906676909)) (node (lf 3309929) (lf 140750776680518) (lf 3309929) (lf 3309929))) (node (node (lf 12550758563) (lf 131955757547606) (lf 12550758563) (lf 12550758563)) (node (lf 6107586579) (lf 140754334236734) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 8117306067439661121562) (lf 8523800679) (lf 8523800679)) (lf 139647037456438))) (node (node (node (lf 1155085) (lf 1117005965339246620) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 9298239994716249522262) (lf 1548467) (lf 1548467)) (node (lf 2072797) (lf 8560081960708442816524) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 990879885260718112) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 1117010363385823262) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17047216302) (lf 1022418280549646358) (lf 17047216302) (lf 17047216302)) (node (lf 1117024664621449416) (lf 6936768483318561112078) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3342661) (lf 891813887597920312) (lf 3342661) (lf 3342661))) (node (node (lf 11611218085) (lf 963883575726948406) (lf 11611218085) (lf 11611218085)) (node (lf 8043708269824413548682) (lf 1022420480646676518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 828744800177422358) (lf 16175194319) (lf 16175194319)) (lf 3424633)) (node (node (lf 95119232770189) (lf 16643981414) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 124809065988176) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299961) (lf 1153024869035114522) (lf 141303956299961) (lf 141303956299961)) (lf 16912539772)))) (node (node (node (node (lf 1597579) (lf 1135024762163740677) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 8855419052257054507084) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882073) (lf 5534662810227242549260) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 1153049058291286042) (lf 2072701) (lf 2072701))) (node (node (lf 113811198697611) (lf 1117024657037197340) (lf 113811198697611) (lf 113811198697611)) (node (lf 1405189058262794264) (lf 1144050653250650214) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14765719712) (lf 76972122832908) (lf 14765719712) (lf 14765719712)) (node (lf 3522845) (lf 8117423167627042734118) (lf 3522845) (lf 3522845))) (node (node (lf 18144022454295) (lf 119858310889516) (lf 18144022454295) (lf 18144022454295)) (node (lf 1630279) (lf 1130507970409906202) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1153030365788028942) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 990895278423507004) (lf 3178841) (lf 3178841))) (node (node (lf 7046766629) (lf 9150503897146556252218) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 1022424879901212728) (lf 52232238784583) (lf 52232238784583)) (node (lf 1153054011597586608) (lf 891795194960723990) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 229383))) (node (node (node (lf 204807) (lf 442396) (lf 204807) (lf 204807)) (node (lf 1450033) (lf 963883576800755790) (lf 1450033) (lf 1450033)) (node (lf 52233044189211) (lf 6493947545257412608012) (lf 52233044189211) (lf 52233044189211)) (node (lf 115457101795695841518534718) (lf 828750298675085344) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5436219409) (lf 918836583665713182) (lf 5436219409) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 124803965648908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598382910851810972958756) (lf 7010438366023221690382) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3359023) (lf 882802289357127728) (lf 3359023) (lf 3359023))) (node (node (lf 34636696838159) (lf 113261375242286) (lf 34636696838159) (lf 34636696838159)) (node (lf 7047028807) (lf 1022420480244023328) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 8559982887014198624278) (lf 8389501029) (lf 8389501029)) (node (lf 3342687) (lf 8560262135479863541828) (lf 3342687) (lf 3342687))) (node (node (lf 3020251171) (lf 139651667968076) (lf 3020251171) (lf 3020251171)) (node (lf 44535523155985) (lf 990895278759051324) (lf 44535523155985) (lf 44535523155985)) (node (lf 1859795) (lf 1153049058022850582) (lf 1859795) (lf 1859795)) (lf 963864884028997637))) (node (node (node (lf 1812045835) (lf 17046683676) (lf 1812045835) (lf 1812045835)) (node (lf 8855234388183685070992) (lf 9372062995410194464846) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810525) (lf 1153009474932572172) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 882793493264105504) (lf 17249050873) (lf 17249050873))) (node (node (lf 2214797335) (lf 1080976068271767582) (lf 2214797335) (lf 2214797335)) (node (lf 34638576082975) (lf 1022424877082640398) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642343) (lf 7305631307199385174030) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 1153042462697816112) (lf 3473723) (lf 3473723))) (node (node (lf 11208532131) (lf 1135009369000722486) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 1022420480512458788) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 8117315072439892623382) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 1044956066809086032) (lf 3539307) (lf 3539307))) (node (node (lf 33538124898317) (lf 125358956118106) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698602707) (lf 1022438074846249028) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7231916395095520575514) (lf 7986798647) (lf 7986798647)) (lf 14362001413))) (node (node (node (lf 81000834017446539126980612) (lf 1026938369496236060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515685) (lf 1080983764853375066) (lf 1515685) (lf 1515685)) (node (lf 52232909938719) (lf 8560117989505461846028) (lf 52232909938719) (lf 52232909938719)) (node (lf 3178765) (lf 140748226543648) (lf 3178765) (lf 3178765))) (node (node (lf 14631256219) (lf 1135026961187029022) (lf 14631256219) (lf 14631256219)) (node (lf 13624729795) (lf 1022425977131155478) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664621220008) (lf 792711606051405838) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3260743) (lf 972878680890736696) (lf 3260743) (lf 3260743))) (node (node (lf 56628540153895) (lf 136347495743542) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140365) (lf 124805710479398) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 8560117995003019984918) (lf 16040714415) (lf 16040714415)) (lf 3219847)) (node (node (lf 130304812916909) (lf 138554572243056) (lf 130304812916909) (lf 130304812916909)) (node (lf 103367511432038939215151174) (lf 17181728848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956054201) (lf 882790194729222170) (lf 141303956054201) (lf 141303956054201)) (lf 927853682484691020))))) (node (node (node (node (node (lf 548869) (lf 1080976069815566412) (lf 548869) (lf 548869)) (node (lf 6936768500368374268044) (lf 7896134317226884448332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804250415255) (lf 140752723837016) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531562716496056) (lf 990876586591518746) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 112711552868493) (lf 119853613269020) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638441930791) (lf 1117018059967348836) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641437727) (lf 8560136003903971360780) (lf 52232641437727) (lf 52232641437727)) (node (lf 3162383) (lf 1153042461892509732) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521691) (lf 1135039055815114782) (lf 51129505521691) (lf 51129505521691)) (node (lf 55530505183301) (lf 124804636852246) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 828740402130911246) (lf 892971) (lf 892971)) (node (lf 3440975) (lf 1153029269363392572) (lf 3440975) (lf 3440975))) (node (node (lf 783718705347707014) (lf 113262180548666) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939107644646129676) (lf 1022418282294476848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510992432) (lf 8117414151631694954518) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3473789))) (node (node (node (lf 565253) (lf 112155286552604) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 9150611993433217990732) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549304248486395928) (lf 639588119208902668) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 114852565098911132447113276) (lf 8117315077937450762272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 927837190347636870) (lf 963864884028997662) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665754) (lf 138001326563388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 990868890144440332) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 7231952435987167510576) (lf 3244321) (lf 3244321))) (node (node (lf 34636831121431) (lf 139649520484396) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217821732469624815622) (lf 1022438072027676698) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 990869989656068110) (lf 1958059) (lf 1958059)) (node (lf 3342681) (lf 1153049060572987452) (lf 3342681) (lf 3342681))) (node (node (lf 11879653543) (lf 9371927876426256826426) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644899552838074382) (lf 1044959920468590648) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974899) (lf 990874387568263190) (lf 974899) (lf 974899)) (lf 131948911755271))) (node (node (node (lf 598041) (lf 12482723868) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 8855419053356566134862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357961242) (lf 1153006176397639692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061709118619886) (lf 846764696245076000) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11879456909) (lf 13825064990) (lf 11879456909) (lf 11879456909)) (node (lf 68723570745373) (lf 1044959917515800588) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062977070778040516) (lf 5903651735997144842254) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309873) (lf 891809489551409200) (lf 3309873) (lf 3309873))) (node (node (lf 86441664369572614550798350) (lf 131953073193006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7047094345) (lf 1022435873407041568) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 7010483406417541988374) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 1044943972181082182) (lf 3457381) (lf 3457381))) (node (node (lf 11745468587) (lf 131955220676686) (lf 11745468587) (lf 11745468587)) (node (lf 12396576851988690042896) (lf 1044959920737026108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131109) (lf 7231844337501482516506) (lf 8121131109) (lf 8121131109)) (lf 442375))) (node (node (node (lf 13624254603) (lf 1117004865827602460) (lf 13624254603) (lf 13624254603)) (node (lf 3959840803) (lf 9371927891819419615318) (lf 3959840803) (lf 3959840803)) (node (lf 1567303803656044572) (lf 8560036924712169029644) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3293443) (lf 8117459193125526880288) (lf 3293443) (lf 3293443))) (node (node (lf 5973155865) (lf 1080977167783411742) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672799) (lf 78071970119694) (lf 69823216672799) (lf 69823216672799)) (node (lf 62129454227497) (lf 1153009475066789902) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 8117423177522647384120) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 15301640246) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698520779) (lf 1022438072698765348) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 7231916392896497319958) (lf 8523735143) (lf 8523735143)) (node (lf 3457393) (lf 1044956066809102428) (lf 3457393) (lf 3457393))) (node (node (lf 59927477723149) (lf 139652607492186) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728709) (lf 124807857963078) (lf 1728709) (lf 1728709)) (node (lf 139654621749462) (lf 1153018271965249562) (lf 139654621749462) (lf 139654621749462)) (lf 16107044869)))) (node (node (node (node (lf 155659) (lf 963883579015348302) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 8855365009061525962828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972895731106496662) (lf 1044959922884509788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040507) (lf 8117540254620284813338) (lf 1040507) (lf 1040507))) (node (node (lf 112161729937549) (lf 1144034160575987740) (lf 112161729937549) (lf 112161729937549)) (node (lf 93696104730989123407855638) (lf 9372026978707803340900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12913288357382577569822) (lf 882782498147827724) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326223) (lf 8560081975002093977638) (lf 3326223) (lf 3326223))) (node (node (lf 33537319477261) (lf 7895990184446622285868) (lf 33537319477261) (lf 33537319477261)) (node (lf 11953940561512800755716) (lf 1022405086678351898) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811083) (lf 8560136005003482988558) (lf 811083) (lf 811083)) (node (lf 3211601) (lf 990895278289190972) (lf 3211601) (lf 3211601))) (node (node (lf 1384489) (lf 12483084346) (lf 1384489) (lf 1384489)) (node (lf 990904631520952460) (lf 1022425978875985968) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303419347121) (lf 855766397941694486) (lf 141303419347121) (lf 141303419347121)) (lf 3383707))) (node (node (node (lf 581639) (lf 125351036698652) (lf 581639) (lf 581639)) (node (lf 131403384938639) (lf 9298239989218691383372) (lf 131403384938639) (lf 131403384938639)) (node (lf 136903762043081) (lf 5903633720499123699724) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153060609606779068) (lf 792721500716531744) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3288473615) (lf 1080959575597105182) (lf 3288473615) (lf 3288473615)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 140746884366348) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 8560118009296671146032) (lf 3195173) (lf 3195173))) (node (node (lf 52231030448159) (lf 9371909854331165917228) (lf 52231030448159) (lf 52231030448159)) (node (lf 963880284776317062) (lf 1044959918455324698) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147)) (node (lf 3473755) (lf 140750239809598) (lf 3473755) (lf 3473755))) (node (node (lf 12416524453) (lf 113263388508236) (lf 12416524453) (lf 12416524453)) (node (lf 113813011087502) (lf 1022424880169648188) (lf 113813011087502) (lf 113813011087502)) (node (lf 2056439) (lf 972859989193064470) (lf 2056439) (lf 2056439)) (lf 113258757996574))) (node (node (node (lf 1646727) (lf 14362001436) (lf 1646727) (lf 1646727)) (node (lf 132503030849709) (lf 1026933971584057422) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733373595) (lf 7010483400919983849484) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304359002361) (lf 1153024869437767712) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1237015) (lf 835614) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 1022401787338113038) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731273252903) (lf 693632414249074702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211577) (lf 96763332132912) (lf 3211577) (lf 3211577))) (node (node (lf 10625473221738958618640) (lf 7896134300734210031662) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638012103) (lf 137999447474208) (lf 15638012103) (lf 15638012103)) (node (lf 16175177901) (lf 8117288050842128351254) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 8560262136579375169606) (lf 3424615) (lf 3424615))) (node (node (lf 11745452195) (lf 119861129461846) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1130524465500487742) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 720660609083113498) (lf 8121147495) (lf 8121147495)) (lf 119855827861558))) (node (node (node (lf 11476885643) (lf 1026933971449659420) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 1080981565830119510) (lf 12550824099) (lf 12550824099)) (node (lf 14832853197) (lf 7231916387398939181068) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 1044923081460154400) (lf 3383707) (lf 3383707))) (node (node (lf 50029859676187) (lf 981902372551442462) (lf 50029859676187) (lf 50029859676187)) (node (lf 139650796044462) (lf 1022401787874983958) (lf 139650796044462) (lf 139650796044462)) (node (lf 136905372803301) (lf 747675609777618958) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 891813886658396216) (lf 3227973) (lf 3227973))) (node (node (lf 11611185315) (lf 17046683702) (lf 11611185315) (lf 11611185315)) (node (lf 13893197963) (lf 1022413883576811558) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 8560081966206000955414) (lf 8523735087) (lf 8523735087)) (lf 3252619)) (node (node (lf 90673421238057828838834188) (lf 138553766936676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120960776290500) (lf 1044959921408114758) (lf 120960776290500) (lf 120960776290500)) (node (lf 13872496543863466164280) (lf 8117414153830718210074) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 16643981319)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804704342) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 8855401037858544992332) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108003719927611542) (lf 17181728862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 1153042461221421082) (lf 2089211) (lf 2089211))) (node (node (lf 81605370723237347941498886) (lf 1135032458745249820) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524279136281) (lf 1135039055815114854) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248788641) (lf 1153029266142167052) (lf 17248788641) (lf 17248788641)) (node (lf 3162395) (lf 8560118003799113007142) (lf 3162395) (lf 3162395))) (node (node (lf 85837127663781805736280076) (lf 112161729380396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369576645) (lf 1022418280818081818) (lf 15369576645) (lf 15369576645)) (node (lf 1958125) (lf 1153025967741452302) (lf 1958125) (lf 1958125)) (node (lf 3424599) (lf 8117540273311982485564) (lf 3424599) (lf 3424599))) (node (node (lf 7046766631) (lf 139650460008506) (lf 7046766631) (lf 7046766631)) (node (lf 1062970472097415308) (lf 140752723509296) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1085498367919587504) (lf 1153025968278323222) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3506559))) (node (node (node (lf 1630343) (lf 11543085084) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 9372081008709192351820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1794139) (lf 675616916227932172) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 1153018272367902752) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5435957261) (lf 119852807667742) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 1022420478901846028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 6493929531958414721038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 8117423173124600873008) (lf 3309863) (lf 3309863))) (node (node (lf 34636696870927) (lf 1135002771930923054) (lf 34636696870927) (lf 34636696870927)) (node (lf 4899528773) (lf 1022413883174158368) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 693636811356061718) (lf 8389533805) (lf 8389533805)) (node (lf 3244381) (lf 1044942872669454404) (lf 3244381) (lf 3244381))) (node (node (lf 15637881001) (lf 131955086458956) (lf 15637881001) (lf 15637881001)) (node (lf 1071970524325265550) (lf 124807186874428) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2056419) (lf 1153042460952985622) (lf 2056419) (lf 2056419)) (lf 136348502523934))) (node (node (node (lf 109962438246534) (lf 16107044892) (lf 109962438246534) (lf 109962438246534)) (node (lf 132503030833297) (lf 1135020364117360718) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020867820175514) (lf 8117288045344570212364) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17249067257) (lf 8560145022098342395936) (lf 17249067257) (lf 17249067257))) (node (node (lf 84023517546408279848181766) (lf 17046683678) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576148527) (lf 846754801915494414) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 6789122473134578204686) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 1153040263674527792) (lf 3359035) (lf 3359035))) (node (node (lf 1319056) (lf 9298239972726016966702) (lf 1319056) (lf 1319056)) (node (lf 1663051) (lf 1022413883442593828) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 738672808569372694) (lf 16980484301) (lf 16980484301)) (node (lf 3359083) (lf 118753564754000) (lf 3359083) (lf 3359083))) (node (node (lf 12550758539) (lf 136353804124246) (lf 12550758539) (lf 12550758539)) (node (lf 1761491) (lf 1022425980218163268) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 8117315074638915878938) (lf 8523800663) (lf 8523800663)) (lf 12482723845))) (node (node (node (lf 42334217805837) (lf 1135020364117164060) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466533) (lf 9372062999808240975958) (lf 1466533) (lf 1466533)) (node (lf 16980353229) (lf 1153018271025725452) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 8560280130087163756576) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868939) (lf 1135024762163740702) (lf 120409073868939) (lf 120409073868939)) (node (lf 4765294659) (lf 846759199962005526) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621449384) (lf 7010555459613533536270) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162439) (lf 101161378644024) (lf 3162439) (lf 3162439))) (node (node (lf 15369347237) (lf 117654589980726) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1022421580158320678) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 7969822184643240591382) (lf 16175194287) (lf 16175194287)) (lf 3449251)) (node (node (lf 103915728511141) (lf 16912449638) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775720983) (lf 124809334456400) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 8117423161029972967450) (lf 136905775456441) (lf 136905775456441)) (lf 17046683653)))) (node (node (node (node (lf 1597603) (lf 1080989262411497479) (lf 1597603) (lf 1597603)) (node (lf 91277957943849737030778894) (lf 9150566957436944203852) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549304248486510664) (lf 5903597691702104670220) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 14020088513050675347548) (lf 7231862355198526914592) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 783705509597364358) (lf 1135039055815114780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16711622825) (lf 1144052852273938534) (lf 16711622825) (lf 16711622825)) (node (lf 140752254075040) (lf 140746884251660) (lf 140752254075040) (lf 140752254075040)) (node (lf 3490079) (lf 855775194974240806) (lf 3490079) (lf 3490079))) (node (node (lf 18144022454287) (lf 125355869110316) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630151012419) (lf 1022424877887946778) (lf 56630151012419) (lf 56630151012419)) (node (lf 1941675) (lf 990869989521752078) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 8560280145480326545468) (lf 3211609) (lf 3211609))) (node (node (lf 3825606697) (lf 9371864826031473524794) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1022425979412856888) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 8117459187627968741398) (lf 974965) (lf 974965)) (lf 1105948))) (node (node (node (lf 335879) (lf 131948911968284) (lf 335879) (lf 335879)) (node (lf 62125695688749) (lf 8855401038958056620110) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133398212635) (lf 6789095450437302304780) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304358953199) (lf 8560118000500578123808) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9731956877) (lf 963872580610506782) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 1022435872064864268) (lf 1548349) (lf 1548349)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457327) (lf 8117450194722365145136) (lf 3457327) (lf 3457327))) (node (node (lf 52228882882575) (lf 117659421818926) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416069) (lf 1130507970812559392) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 1153006177068728342) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 990899676470018116) (lf 3514795) (lf 3514795))) (node (node (lf 3959791659) (lf 117661569302606) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434569) (lf 1022438074309378108) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 6493974574551758274586) (lf 1859763) (lf 1859763)) (lf 94564845453319))) (node (node (node (lf 1812062219) (lf 927853678659469340) (lf 1812062219) (lf 1812062219)) (node (lf 1080961229026328720) (lf 9372081009808703979598) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 68725718605901) (lf 7231862344203410636812) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 8117450185926272122912) (lf 17249050865) (lf 17249050865))) (node (node (lf 3825410071) (lf 1135019264605519902) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 1022425976594284558) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243913) (lf 720654011073822734) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506491) (lf 1044931877553291312) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 13690830902) (lf 11476983971) (lf 11476983971)) (node (lf 6107521091) (lf 1022424878559035428) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 747680007824130070) (lf 7584211047) (lf 7584211047)) (node (lf 3285391) (lf 140752253059152) (lf 3285391) (lf 3285391))) (node (node (lf 33538393350181) (lf 14630568026) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134467) (lf 124807723860036) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 792718202181648410) (lf 7986667575) (lf 7986667575)) (lf 14630469637))) (node (node (node (lf 81000834017453136196747268) (lf 1080981565829988380) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548453) (lf 9298239996915272777818) (lf 1548453) (lf 1548453)) (node (lf 69825364451407) (lf 7010609501709550452748) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 1153049058693939232) (lf 3195149) (lf 3195149))) (node (node (lf 119859250946186) (lf 1144034160575987742) (lf 119859250946186) (lf 119859250946186)) (node (lf 14161600707) (lf 124804636737558) (lf 14161600707) (lf 14161600707)) (node (lf 9150666052578913616040) (lf 8560081961807954444302) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342663) (lf 1044936275599802424) (lf 3342663) (lf 3342663))) (node (node (lf 56628540203047) (lf 1135043453861691446) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 1022438072832983078) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 1153022669743390742) (lf 1974385) (lf 1974385)) (lf 3375485)) (node (node (lf 130304007577741) (lf 139654083887216) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151126) (lf 17181925456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 8117450182627737239578) (lf 136904835801273) (lf 136904835801273)) (lf 1026932871938015239))))) (node (node (node (node (node (lf 90119) (lf 1117004866834595916) (lf 90119) (lf 90119)) (node (lf 8707709976289488486564) (lf 8043708269816829296716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211661586583) (lf 140754334449752) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058409375531192) (lf 84668704227354) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 94567664820362) (lf 1080983764853276700) (lf 94567664820362) (lf 94567664820362)) (node (lf 34638441930775) (lf 1135032458745266276) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825364418591) (lf 1153024868095590412) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535))) (node (node (lf 33537051025421) (lf 1144052852273938462) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953832472922519257092) (lf 137998776385558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 828740403070435342) (lf 909411) (lf 909411)) (node (lf 3457359) (lf 7969885255928744820796) (lf 3457359) (lf 3457359))) (node (node (lf 92370185240710) (lf 117660227125306) (lf 92370185240710) (lf 92370185240710)) (node (lf 121509793849485) (lf 846773493613166640) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419363561) (lf 846759199626461206) (lf 141303419363561) (lf 141303419363561)) (lf 3506557))) (node (node (node (lf 122887) (lf 113254932398108) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 9298185946023162839116) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777879) (lf 8559928838321111941132) (lf 1777879) (lf 1777879)) (node (lf 141304224522429) (lf 6789194540624220913696) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1187857) (lf 981879282806915102) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550600218) (lf 17181925475) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 8560280119092047478796) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 828759093828583472) (lf 3277089) (lf 3277089))) (node (node (lf 52229017165847) (lf 9298077842039919706156) (lf 52229017165847) (lf 52229017165847)) (node (lf 118211393151171) (lf 1130524463084568602) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859787) (lf 1044913185855619086) (lf 1859787) (lf 1859787)) (node (lf 3359067) (lf 104459913527358) (lf 3359067) (lf 3359067))) (node (node (lf 12416524455) (lf 8855464078357723643962) (lf 12416524455) (lf 12416524455)) (node (lf 113813078204559) (lf 140752723574840) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 82469680971798) (lf 811059) (lf 811059)) (lf 245765))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369000722460) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11216124826914660876304) (lf 9150566958536455831630) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357895706) (lf 6493974566855176880140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118619838) (lf 8117414157129253093408) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11879587985) (lf 14362001438) (lf 11879587985) (lf 11879587985)) (node (lf 1423171021246398492) (lf 140752723214348) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1062977070778040484) (lf 6493947546356924235790) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3424567) (lf 8560181059691454447664) (lf 3424567) (lf 3424567))) (node (node (lf 86441664369572064459407374) (lf 136351119769646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7047159881) (lf 1022438072430329888) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 7231844335302459260950) (lf 16175177957) (lf 16175177957)) (node (lf 3506533) (lf 140750776565830) (lf 3506533) (lf 3506533))) (node (node (lf 11611234467) (lf 136353267253326) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540220432) (lf 140750105632828) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8389566565) (lf 7305631313796454940698) (lf 8389566565) (lf 8389566565)) (lf 1105974))) (node (node (node (lf 10403045515) (lf 1144026463994478620) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 1026938369630568534) (lf 3959840787) (lf 3959840787)) (node (lf 1810651) (lf 1153012773467504652) (lf 1810651) (lf 1810651)) (node (lf 3416479) (lf 891800693458386976) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 1117005965339246622) (lf 1269787) (lf 1269787)) (node (lf 69823216607263) (lf 124804099981326) (lf 69823216607263) (lf 69823216607263)) (node (lf 66528037642313) (lf 7010510423617259749390) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 855785090578890808) (lf 3547567) (lf 3547567))) (node (node (lf 10773348921001831055364) (lf 16107044918) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13758980235) (lf 124805576376356) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 792716003158392854) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 140752253075548) (lf 3482023) (lf 3482023))) (node (node (lf 90671650296583557193433100) (lf 15301656676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1810649) (lf 1022435875957178438) (lf 1810649) (lf 1810649)) (node (lf 2039929) (lf 8117396139432208695322) (lf 2039929) (lf 2039929)) (lf 16107044871)))) (node (node (node (node (lf 548875) (lf 1080977169327194190) (lf 548875) (lf 548875)) (node (lf 8707709976289488437388) (lf 9150512914241415659596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108004270019068054) (lf 140752723869788) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007707) (lf 972862188216320026) (lf 1007707) (lf 1007707))) (node (node (lf 1171471) (lf 125351171489820) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 9298276031209849946212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12913288357382309134366) (lf 7969876222341210996748) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3162391) (lf 7010591501604692099110) (lf 3162391) (lf 3162391))) (node (node (lf 51129505521677) (lf 11543167020) (lf 51129505521677) (lf 51129505521677)) (node (lf 13758931139) (lf 1130491477735243802) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 1153024868229808142) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 103360401899580) (lf 3244369) (lf 3244369))) (node (node (lf 2751782949) (lf 131953878499386) (lf 2751782949) (lf 2751782949)) (node (lf 1062962225558880396) (lf 1022438073504071728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419314353) (lf 8117423158830949711894) (lf 141303419314353) (lf 141303419314353)) (lf 3408255))) (node (node (node (lf 1171591) (lf 6845349916) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 9372026965513663807564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777865) (lf 6493929530858903093260) (lf 1777865) (lf 1777865)) (node (lf 1139548160517701820) (lf 8117360113933724549152) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5435957263) (lf 442398) (lf 5435957263) (lf 5435957263)) (node (lf 103916399583387) (lf 1022405085738827788) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859779) (lf 1153049057351761932) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 7305757426680649449520) (lf 3227941) (lf 3227941))) (node (node (lf 17044242358287) (lf 9371927868729675431980) (lf 17044242358287) (lf 17044242358287)) (node (lf 963883583378350214) (lf 140754333941786) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 9224444023323630321834) (lf 6493947550754970746902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490139) (lf 8560181070686570725444) (lf 3490139) (lf 3490139))) (node (node (lf 15637749925) (lf 117661435084876) (lf 15637749925) (lf 15637749925)) (node (lf 1071970524325265550) (lf 891816086956720188) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023651) (lf 1153040261929697302) (lf 2023651) (lf 2023651)) (lf 117656804573214))) (node (node (node (lf 1384593) (lf 14630469660) (lf 1384593) (lf 1384593)) (node (lf 132503030849705) (lf 8855464089352839921742) (lf 132503030849705) (lf 132503030849705)) (node (lf 120410684874907) (lf 7231844329804901122060) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304359002353) (lf 855771895499833376) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 47832447049751) (lf 16107044894) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1130488178395004942) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563847118798918) (lf 8559982882616152113166) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227961) (lf 1044931877553176624) (lf 3227961) (lf 3227961))) (node (node (lf 10625473221738958618640) (lf 927837187595681838) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15638012101) (lf 1044959918857977888) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 720658410059857942) (lf 16980484325) (lf 16980484325)) (node (lf 3457383) (lf 1153040265150922822) (lf 3457383) (lf 3457383))) (node (node (lf 12550791339) (lf 125358687682646) (lf 12550791339) (lf 12550791339)) (node (lf 6107619411) (lf 138001460740158) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 8560009910810986151962) (lf 8121147479) (lf 8121147479)) (lf 9060532278))) (node (node (node (lf 13624369291) (lf 113256543404060) (lf 13624369291) (lf 13624369291)) (node (lf 12416606373) (lf 1117010363385954390) (lf 12416606373) (lf 12416606373)) (node (lf 16980353243) (lf 792710505600253964) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 140748226428960) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 117654589980702) (lf 50031738724379) (lf 50031738724379)) (node (lf 17047216314) (lf 1022405086409916438) (lf 17047216314) (lf 17047216314)) (node (lf 136905372803273) (lf 1153012773601722382) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260741) (lf 7969885253729721565240) (lf 3260741) (lf 3260741))) (node (node (lf 125905692565667) (lf 981896874993221686) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 1022418281623388198) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 1153018271696814102) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 90673421238059478307602444) (lf 139653278580836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1761367) (lf 140752723689542) (lf 1761367) (lf 1761367)) (node (lf 113643491687329514818043960) (lf 846761398649716762) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 16912449541)))) (node (node (node (node (lf 1138823) (lf 1080981567373705302) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 9298122895628379537484) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777753) (lf 17181925470) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 1044919782925385754) (lf 2056411) (lf 2056411))) (node (node (lf 81605370723245044590043142) (lf 131948912361500) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1405154423445192728) (lf 1144046255204073574) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17248755873) (lf 8117459182130410602508) (lf 17248755873) (lf 17248755873)) (node (lf 3277083) (lf 1153022670817132582) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020038606860) (lf 113261241024556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15369609413) (lf 846761398985261082) (lf 15369609413) (lf 15369609413)) (node (lf 1941731) (lf 8117459183229922230286) (lf 1941731) (lf 1941731)) (node (lf 3473751) (lf 972880879913992252) (lf 3473751) (lf 3473751))) (node (node (lf 3288670245) (lf 8412634134196832010298) (lf 3288670245) (lf 3288670245)) (node (lf 1695823) (lf 846777891659677752) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 8117450180428713984022) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3539327))) (node (node (node (lf 57349) (lf 11677319196) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 8043744299713359953998) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52233044189267) (lf 1153003977374351372) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902398014) (lf 828750297735561248) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3288604689) (lf 138546787041310) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 1022424876948422668) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 6789077437138304417806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375405) (lf 855780692532379696) (lf 3375405) (lf 3375405))) (node (node (lf 52228882915343) (lf 102266258800686) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436416071) (lf 1022418281220735008) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 8117261029244364079126) (lf 7584194637) (lf 7584194637)) (node (lf 3277151) (lf 140750642348100) (lf 3277151) (lf 3277151))) (node (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 44535523156041) (lf 972880880249536572) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056403) (lf 1044917583902130198) (lf 2056403) (lf 2056403)) (lf 11543085061))) (node (node (node (lf 1138699) (lf 16643981340) (lf 1138699) (lf 1138699)) (node (lf 797232803100295312) (lf 1144027563506319438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9224362949183415074970) (lf 720652912501719052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249067249) (lf 1153025968949411872) (lf 17249067249) (lf 17249067249))) (node (node (lf 1237126) (lf 963882476215304222) (lf 1237126) (lf 1237126)) (node (lf 34638576148511) (lf 1022420479036063758) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454243941) (lf 6936696425724523053070) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391803) (lf 990888681353740336) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 9372080992216517935150) (lf 1335331) (lf 1335331)) (node (lf 5302231115) (lf 1022418281489170468) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 7305658333195195957270) (lf 16980484269) (lf 16980484269)) (node (lf 3391851) (lf 1044953867785797712) (lf 3391851) (lf 3391851))) (node (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 124807723745348) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 6789194537325686030362) (lf 8523800631) (lf 8523800631)) (lf 13690830853))) (node (node (node (lf 80999653353768227677749252) (lf 1144027563506122780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685090981) (lf 9372081014206750490710) (lf 12685090981) (lf 12685090981)) (node (lf 52232909938767) (lf 7231952416195958210572) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293449) (lf 1153042461624074272) (lf 3293449) (lf 3293449))) (node (node (lf 12483518602) (lf 1144031961552699422) (lf 12483518602) (lf 12483518602)) (node (lf 5570601027) (lf 1022420479572934678) (lf 5570601027) (lf 5570601027)) (node (lf 1080992018976014504) (lf 792711605111881742) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211591) (lf 140749837041720) (lf 3211591) (lf 3211591))) (node (node (lf 1026915284316102818) (lf 119853613269046) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 51132727140421) (lf 1022424878693253158) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718415) (lf 8117396137233185439766) (lf 17114718415) (lf 17114718415)) (lf 3473785)) (node (node (lf 97318390243469) (lf 17046683750) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 15234482256) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 855768597904474138) (lf 141303956185305) (lf 141303956185305)) (lf 17046683655)))) (node (node (node (node (lf 106663500660870) (lf 1144052852877934716) (lf 106663500660870) (lf 106663500660870)) (node (lf 97318524510351) (lf 9371927886321861476428) (lf 97318524510351) (lf 97318524510351)) (node (lf 1549287205854838808) (lf 6493893502061884063756) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050675347516) (lf 8117306070738196004896) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 927820697673220230) (lf 1135043453861691420) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16644513960) (lf 9298276037806919712880) (lf 16644513960) (lf 16644513960)) (node (lf 17181671584) (lf 8117540246923703418892) (lf 17181671584) (lf 17181671584)) (node (lf 3522847) (lf 1153025969352065062) (lf 3522847) (lf 3522847))) (node (node (lf 34636831121435) (lf 131952938975276) (lf 34636831121435) (lf 34636831121435)) (node (lf 56630687948871) (lf 1022425977399590938) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958115) (lf 78071634460686) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 1153042463503122492) (lf 3227993) (lf 3227993))) (node (node (lf 7046832169) (lf 8855364999165921312826) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 1022435875017654328) (lf 52232238784527) (lf 52232238784527)) (node (lf 958547) (lf 891795195900248086) (lf 958547) (lf 958547)) (lf 112155286536199))) (node (node (node (lf 598023) (lf 136347495350300) (lf 598023) (lf 598023)) (node (lf 62125695672361) (lf 9150548944137946316878) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909905947) (lf 6936669403027247153164) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358953151) (lf 1153022670414479392) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805715087) (lf 1080966172666970142) (lf 10805715087) (lf 10805715087)) (node (lf 33539064438813) (lf 1022438071088152588) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307766132933) (lf 8117243010447808053262) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522863) (lf 8560172052492199690288) (lf 3522863) (lf 3522863))) (node (node (lf 52231030431767) (lf 119858445107246) (lf 52231030431767) (lf 52231030431767)) (node (lf 5973286981) (lf 1022424878290599968) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 6493974572352735019030) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 1153042464039993412) (lf 3375461) (lf 3375461))) (node (node (lf 3959808043) (lf 119860592590926) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418185) (lf 103360737558588) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 6789122479731647971354) (lf 1728691) (lf 1728691)) (lf 1080958476085460999))) (node (node (node (lf 9597722763) (lf 963882476215304220) (lf 9597722763) (lf 9597722763)) (node (lf 1080961229026295952) (lf 8855419057754612645974) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51133398229021) (lf 8117306059743079727116) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249018097) (lf 882793494203629600) (lf 17249018097) (lf 17249018097))) (node (node (lf 5972893719) (lf 1144026463994478622) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 124804099866638) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243881) (lf 8117288046444081840142) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522875) (lf 140749300285488) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 13825065014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 1022425978070679588) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 1153012774138593302) (lf 8523751535) (lf 8523751535)) (node (lf 3375473) (lf 17180639312) (lf 3375473) (lf 3375473))) (node (node (lf 26941055082509) (lf 131956025983066) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 1044959921273897028) (lf 14698569923) (lf 14698569923)) (node (lf 17114800375) (lf 8117360110635189665818) (lf 17114800375) (lf 17114800375)) (lf 15301640197))) (node (node (node (lf 95117487743115) (lf 1117010363385823260) (lf 95117487743115) (lf 95117487743115)) (node (lf 103366442500260) (lf 9298276025712291807322) (lf 103366442500260) (lf 103366442500260)) (node (lf 52232909873183) (lf 846753701128798220) (lf 52232909873183) (lf 52232909873183)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 119859250946186) (lf 131948912361502) (lf 119859250946186) (lf 119859250946186)) (node (lf 8338874188302428700867) (lf 1022435872735952918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 1153018271159943182) (lf 909421) (lf 909421)) (node (lf 3457357) (lf 140749837156408) (lf 3457357) (lf 3457357))) (node (node (lf 88858040197222780681601030) (lf 1144050653250650166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1044959919260631078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856716849) (lf 7305757412386998288406) (lf 62129856716849) (lf 62129856716849)) (lf 3391869)) (node (node (lf 103915460010125) (lf 138555109113976) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038389123694614) (lf 1022438076188426328) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186392) (lf 8560172040397571784730) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1026932874287022156))))) (node (node (node (node (node (lf 286727) (lf 1135019265344110668) (lf 286727) (lf 286727)) (node (lf 8707655931444491223180) (lf 8412643151291691417676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804116066455) (lf 124809334472796) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1044919782925271066) (lf 2056315) (lf 2056315))) (node (node (lf 112159850864778) (lf 1117012562409111580) (lf 112159850864778) (lf 112159850864778)) (node (lf 31339772698647) (lf 1144039658134224996) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364353055) (lf 8117423153333391573004) (lf 69825364353055) (lf 69825364353055)) (node (lf 3244303) (lf 8117360117232259432486) (lf 3244303) (lf 3244303))) (node (node (lf 51129237069837) (lf 95669054717996) (lf 51129237069837) (lf 51129237069837)) (node (lf 97926681079912863791333380) (lf 1044959918186889238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 1153022669206519822) (lf 909387) (lf 909387)) (node (lf 3490127) (lf 8117459208518689669180) (lf 3490127) (lf 3490127))) (node (node (lf 95668787273862) (lf 119859250413626) (lf 95668787273862) (lf 95668787273862)) (node (lf 121509793800333) (lf 1022420481317765168) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363505) (lf 8560136009401529499670) (lf 141303419363505) (lf 141303419363505)) (lf 3539325))) (node (node (node (lf 188423) (lf 117653515780124) (lf 188423) (lf 188423)) (node (lf 96218744414351) (lf 1080976068271980620) (lf 96218744414351) (lf 96218744414351)) (node (lf 16711885015) (lf 1152999579327774732) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910172) (lf 7010555469509138186272) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1140973581) (lf 1144008871808172062) (lf 1140973581) (lf 1140973581)) (node (lf 94905178115550791936065562) (lf 1022395190134030348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 811075) (lf 1153042460281896972) (lf 811075) (lf 811075)) (node (lf 3326241) (lf 8117396151526836600880) (lf 3326241) (lf 3326241))) (node (node (lf 34636831121423) (lf 7896134299634698403884) (lf 34636831121423) (lf 34636831121423)) (node (lf 7896134315035445444742) (lf 124804905287706) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 140747018584078) (lf 1859755) (lf 1859755)) (node (lf 3391835) (lf 972881979425620030) (lf 3391835) (lf 3391835))) (node (node (lf 15637749927) (lf 9298185936127558189114) (lf 15637749927) (lf 15637749927)) (node (lf 131405532684431) (lf 140754334187576) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 140747555340310) (lf 679987) (lf 679987)) (lf 245767))) (node (node (node (lf 1187975) (lf 13690830876) (lf 1187975) (lf 1187975)) (node (lf 97318524526761) (lf 9298140911126400680014) (lf 97318524526761) (lf 97318524526761)) (node (lf 104576584816600607743361050) (lf 6789122472035066576908) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118554302) (lf 846764697184600096) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 792721505079378060) (lf 14630469662) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12685107373) (lf 140754333827084) (lf 12685107373) (lf 12685107373)) (node (lf 1044961022799544484) (lf 7010456380421731205134) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473719) (lf 1153030368069730352) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 138550143057966) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 1130524463487221792) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 7305631311597431685142) (lf 16980517101) (lf 16980517101)) (node (lf 3359079) (lf 8117540278809540624454) (lf 3359079) (lf 3359079))) (node (node (lf 12550774955) (lf 138552290541646) (lf 12550774955) (lf 12550774955)) (node (lf 12396716465226540187664) (lf 140752723607612) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 720660608143589402) (lf 2023543) (lf 2023543)) (lf 113258757996598))) (node (node (node (lf 11476787339) (lf 963883575726948380) (lf 11476787339) (lf 11476787339)) (node (lf 1532083) (lf 9150611998930776129622) (lf 1532083) (lf 1532083)) (node (lf 14832853197) (lf 6789194529629104635916) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 990879885126402080) (lf 3514795) (lf 3514795))) (node (node (lf 17044376608787) (lf 1135020364117164062) (lf 17044376608787) (lf 17044376608787)) (node (lf 140200551866543) (lf 1044959917650018318) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642281) (lf 7969741115451901263886) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 1153025970560024632) (lf 3178821) (lf 3178821))) (node (node (lf 10773348923201055662084) (lf 16643981366) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 8117360108436166410262) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 1153049062720471132) (lf 3391859) (lf 3391859))) (node (node (lf 90673421238059478307651620) (lf 131956697071716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777861) (lf 1022438074980466758) (lf 1777861) (lf 1777861)) (node (lf 66527500640313) (lf 828747000140202010) (lf 66527500640313) (lf 66527500640313)) (lf 16107233392)))) (node (node (node (node (lf 286739) (lf 1144027564110495822) (lf 286739) (lf 286739)) (node (lf 1433647) (lf 9298086866831360507980) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 140754334482524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 990876586725834778) (lf 1007675) (lf 1007675))) (node (node (lf 43433863667727) (lf 1080989262411497500) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 9372063007504822370404) (lf 1515577) (lf 1515577)) (node (lf 17248788697) (lf 882782499087351820) (lf 17248788697) (lf 17248788697)) (node (lf 3277079) (lf 828753596270444582) (lf 3277079) (lf 3277079))) (node (node (lf 51131384602653) (lf 963864884029079596) (lf 51131384602653) (lf 51131384602653)) (node (lf 15369543875) (lf 1022407285701640218) (lf 15369543875) (lf 15369543875)) (node (lf 614443) (lf 8117423154432903200782) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 1044938474622943292) (lf 3260753) (lf 3260753))) (node (node (lf 3288670247) (lf 136351925076026) (lf 3288670247) (lf 3288670247)) (node (lf 1062970472097464460) (lf 124806381682736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153054011731837160) (lf 855766398881218582) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3441023))) (node (node (node (lf 1237127) (lf 136347495153692) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 9298276018015710412876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2040025) (lf 6936651388628737638412) (lf 2040025) (lf 2040025)) (node (lf 2089087) (lf 792721501656055840) (lf 2089087) (lf 2089087))) (node (node (lf 2214731789) (lf 112155286749214) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276699) (lf 1022418279878557708) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 846773492338098224) (lf 3309861) (lf 3309861))) (node (node (lf 34636696870935) (lf 11677384750) (lf 34636696870935) (lf 34636696870935)) (node (lf 963883583311200390) (lf 1022407286104293408) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 6936669408524805292054) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 972885277557784644) (lf 3539291) (lf 3539291))) (node (node (lf 12416589993) (lf 119860458373196) (lf 12416589993) (lf 12416589993)) (node (lf 130855776895118) (lf 1022425979681292348) (lf 130855776895118) (lf 130855776895118)) (node (lf 2023635) (lf 990874387702579222) (lf 2023635) (lf 2023635)) (lf 125353386082334))) (node (node (node (lf 1646737) (lf 15301640220) (lf 1646737) (lf 1646737)) (node (lf 132503030849681) (lf 9150611994532729618510) (lf 132503030849681) (lf 132503030849681)) (node (lf 1126020867820241098) (lf 7305631306099873546252) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249067261) (lf 8117423164328507850784) (lf 17249067261) (lf 17249067261))) (node (node (lf 84022336846697872777953286) (lf 16643981342) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138551150198956) (lf 1022405085873045518) (lf 138551150198956) (lf 138551150198956)) (node (lf 108203214782563847118798886) (lf 1153006176531857422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277113) (lf 140749300170800) (lf 3277113) (lf 3277113))) (node (node (lf 1297054836638023696) (lf 8855364992568851546158) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 15638143177) (lf 140754333990944) (lf 15638143177) (lf 15638143177)) (node (lf 15906676941) (lf 8560009908611962896406) (lf 15906676941) (lf 15906676941)) (node (lf 3506535) (lf 990900775981645894) (lf 3506535) (lf 3506535))) (node (node (lf 11745452171) (lf 14362132566) (lf 11745452171) (lf 11745452171)) (node (lf 6107586627) (lf 1044959920871243838) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1153009475872096282) (lf 8121147447) (lf 8121147447)) (lf 131950455947318))) (node (node (node (lf 7453250302387237781643) (lf 1080977167783411740) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515699) (lf 9150666042126304673878) (lf 1515699) (lf 1515699)) (node (lf 1810637) (lf 8117360102938608271372) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 8117540257918819696672) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 1080981565829988382) (lf 50031738740763) (lf 50031738740763)) (node (lf 139650796044462) (lf 1022408384944848918) (lf 139650796044462) (lf 139650796044462)) (node (lf 136905372803241) (lf 6789194530728616263694) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293509) (lf 8117459206319666413624) (lf 3293509) (lf 3293509))) (node (node (lf 15369281699) (lf 1135019264605519926) (lf 15369281699) (lf 15369281699)) (node (lf 14698504331) (lf 846767996055027750) (lf 14698504331) (lf 14698504331)) (node (lf 17114734831) (lf 7305739397988488773654) (lf 17114734831) (lf 17114734831)) (lf 3408249)) (node (node (lf 97318390292621) (lf 16107044966) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587207) (lf 140754334302278) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956300009) (lf 8560136011600552755226) (lf 141303956300009) (lf 141303956300009)) (lf 16912449543)))) (node (node (node (node (lf 1335435) (lf 1117010364392734806) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 8412697194487219961932) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526426882121) (lf 140753059471464) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 140747823890458) (lf 2056379) (lf 2056379))) (node (node (lf 113811198713999) (lf 136347495743516) (lf 113811198713999) (lf 113811198713999)) (node (lf 11511308765289750265880) (lf 1135043453861691494) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17181671640) (lf 990868890010124300) (lf 17181671640) (lf 17181671640)) (node (lf 3490077) (lf 855775194034716710) (lf 3490077) (lf 3490077))) (node (node (lf 10478164998020239958028) (lf 117659287601196) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1026932878649893058) (lf 1022420479841370138) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2056429) (lf 891790797853736974) (lf 2056429) (lf 2056429)) (node (lf 3490135) (lf 1153040264479834172) (lf 3490135) (lf 3490135))) (node (node (lf 3825541157) (lf 8855355991966666555450) (lf 3825541157) (lf 3825541157)) (node (lf 44535523139655) (lf 1022420481854636088) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153054011731804336) (lf 882787996645490710) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 229381))) (node (node (node (lf 139271) (lf 927837185984806940) (lf 139271) (lf 139271)) (node (lf 8781505959233624260750) (lf 8412679181188222074958) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52233044189259) (lf 5903651734897633214476) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544365527102) (lf 8117396142730743578656) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5436088337) (lf 12482723870) (lf 5436088337) (lf 5436088337)) (node (lf 9224218816401005428890) (lf 1022425976460066828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 6936651389728249266190) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325))) (node (node (lf 52231030431771) (lf 112161863598126) (lf 52231030431771) (lf 52231030431771)) (node (lf 5973286983) (lf 846764697520144416) (lf 5973286983) (lf 5973286983)) (node (lf 7584194605) (lf 693636812295585814) (lf 7584194605) (lf 7584194605)) (node (lf 3318163) (lf 972885277960503364) (lf 3318163) (lf 3318163))) (node (node (lf 3154485291) (lf 138552156323916) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434573) (lf 1022435875286089788) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056371) (lf 140747555454998) (lf 2056371) (lf 2056371)) (lf 918828887084204039))) (node (node (node (lf 1006739467) (lf 16912449564) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328744) (lf 9298239990318203011150) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1126020317460381850) (lf 8560009903114404757516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304224751857) (lf 7305793446681575456800) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 14362534022) (lf 981896874993221662) (lf 14362534022) (lf 14362534022)) (node (lf 69823216705591) (lf 1130507969604599822) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 7010483402019495477262) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440955) (lf 8560280138883256778800) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 12482723894) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 846766896543399972) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 747680006884605974) (lf 15906480301) (lf 15906480301)) (node (lf 3457387) (lf 120952588042320) (lf 3457387) (lf 3457387))) (node (node (lf 26941055131685) (lf 139652339056726) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 1022435875822960708) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679)) (lf 13825064965))) (node (node (node (lf 81000833945388945089052676) (lf 981902372551442460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1548473) (lf 9298185953719744233562) (lf 1548473) (lf 1548473)) (node (lf 69825364451415) (lf 8117396131735627300876) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326217) (lf 1044923081460269088) (lf 3326217) (lf 3326217))) (node (node (lf 14631002250) (lf 1080983764853276702) (lf 14631002250) (lf 14631002250)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 1117020815994978472) (lf 8117360104038119899150) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3227975) (lf 8117540271112959230008) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 1135026961187029046) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1022425978204897318) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 828744801116946454) (lf 17114718383) (lf 17114718383)) (lf 3187075)) (node (node (lf 103915728511117) (lf 136355548954736) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 127558583386192) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956185273) (lf 1153025968546758682) (lf 141303956185273) (lf 141303956185273)) (lf 17046757502)))) (node (node (node (node (lf 106501) (lf 3624124444) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 1026932872072429644) (lf 105015240155303) (lf 105015240155303)) (node (lf 1549304248486510616) (lf 6936615359831718608908) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 14020088513050675216444) (lf 8560027928508030550048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 7600842263877932630150) (lf 1144050653250650140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1531963) (lf 9372081028500401651824) (lf 1531963) (lf 1531963)) (node (lf 17181638816) (lf 972854491634925580) (lf 17181638816) (lf 17181638816)) (node (lf 3178785) (lf 1153030367398641702) (lf 3178785) (lf 3178785))) (node (node (lf 52229017165851) (lf 136350985551916) (lf 52229017165851) (lf 52229017165851)) (node (lf 98530627489893313900199942) (lf 124804905173018) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 140747018469390) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 1044938474623057980) (lf 3277145) (lf 3277145))) (node (node (lf 7046897705) (lf 8855401027962940342330) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 1022438074040942648) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 8560181045397803286550) (lf 958515) (lf 958515)) (lf 113258757996572))) (node (node (node (lf 598033) (lf 138546787041308) (lf 598033) (lf 598033)) (node (lf 11215841098488869093392) (lf 9298122896727891165262) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 50033349713947) (lf 8117261023746805940236) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358887615) (lf 7010609512704666730528) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879456911) (lf 1135009369000722462) (lf 11879456911) (lf 11879456911)) (node (lf 68723570860077) (lf 1130524462145044492) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132901) (lf 675618015739559950) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211569) (lf 1153029268558086192) (lf 3211569) (lf 3211569))) (node (node (lf 52231030431759) (lf 125356003328046) (lf 52231030431759) (lf 52231030431759)) (node (lf 7047028805) (lf 1022425977802244128) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 6789122477532624715798) (lf 8389501005) (lf 8389501005)) (node (lf 3391845) (lf 972886377069412422) (lf 3391845) (lf 3391845))) (node (node (lf 3959775267) (lf 125358150811726) (lf 3959775267) (lf 3959775267)) (node (lf 62127843418129) (lf 124807186989116) (lf 62127843418129) (lf 62127843418129)) (node (lf 1126035161941164210) (lf 6936696432321592819738) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1116987273641295879))) (node (node (node (lf 10403029131) (lf 981896874993221660) (lf 10403029131) (lf 10403029131)) (node (lf 1080961228892078224) (lf 9150566962934502342742) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725718605853) (lf 8117315066942334484492) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157564759124410608) (lf 8560172043696106668064) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 3825475609) (lf 963883575726948382) (lf 3825475609) (lf 3825475609)) (node (lf 34638307647519) (lf 1022435872199081998) (lf 34638307647519) (lf 34638307647519)) (node (lf 66528037642341) (lf 720654012013346830) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195197) (lf 8117414170323392626744) (lf 3195197) (lf 3195197))) (node (node (lf 1351717) (lf 14362001462) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 124805576261668) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 6789194535126662774806) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 990910671586295896) (lf 3408241) (lf 3408241))) (node (node (lf 33538393350157) (lf 136354072559706) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777875) (lf 140752723673156) (lf 1777875) (lf 1777875)) (node (lf 16712130775) (lf 792718203121172506) (lf 16712130775) (lf 16712130775)) (lf 15301927012))) (node (node (node (lf 112709673787531) (lf 1135024762163740700) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 9372063002007264231514) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364451359) (lf 8117414146134136815628) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 828752497698340900) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 136347495743518) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1022438071759241238) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 7010591488410552565774) (lf 893027) (lf 893027)) (node (lf 3490125) (lf 1153049060304551992) (lf 3490125) (lf 3490125))) (node (node (lf 96218610196643) (lf 1144052852273938486) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344827885064449117683724) (lf 140752723427366) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 846759198686937110) (lf 62129454063665) (lf 62129454063665)) (lf 3416479)) (node (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415303) (lf 124809066037336) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186360) (lf 8117459189826991996954) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 112159246565452))))))
set_option maxRecDepth 524288 in
private def p24733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d638c85ab8eee1a32294c51f09a6128c294802d00660eb43e385fb0f9216d42d547678efe1d9c2d445b597f62fbc1cd8ae88b5716d401780330b56103c4058c0507ea2fba3e4c02f16111f1e294802d0a3e00cc1d6802f0c2a184c2d586010f8e2c243e48287174d1f260188b808f8f10543e887cb0f9a1f1c2b1847b08521f241e6831d1fc13ebe35181508d43184c7d7467b8d4219ea362c7730d8941ae3b987698ed216a2834c76b0e39418e3bb8682a0c341848318a60a0c311dc2408a469fc3175c1fc8fe10999417e3858fcf8ef219ea5f0c0c500a509d628f827509d6163a596c51f09da163a13ac27517922cb430b8988965b27ac160884e84eb09d42d58aa5885e18024d3c47708f628da13ac51f04ea1652303c0451f9e1c7a13ac61720c209d453b8bfb154a269c15d8529158e2cb45f0838f08b2181a3c4c7890ce11f7e38e87898ed61c32303c5fb09da06cc26986070fbe27943c4878b0ef6188482f8c0f84a6014a3c4c61313da17442b1861513b216d42d587470f121334822831908ee10244e64be193620de41f48c0e8ce70114339875b0e3e108a596cac717f614a41c68be106ee26c253bc51f0b1d1ab63b586ac934f185453b8617134e224c0768b2d20cf185430b80f8a0cb10a4206506388f628fa830c1f7059d417e4f58541123509d62d985ab09d617fc13a84c4a0bb06ec15f82a4a0b7092c82cc57304651b7615286dd0891415e0ca8162a0ab18542ba83690c9216bc227505385f60bdc1f546dd8dba1b9439750518c1e0b5c7e850418bb64102827c61508da189a7ecc6111fb11c4e3b987129ed70f547b547078e761c1a826c6e50db91d363b2874c9fb7183c16b8fdaa097183c13082d5054118ce3c486d30c1618cc2d182a0a0933e5c3bd50479ff614b27f1c4a51fc541162e885630c61410e05f809ca0830334146503f863a13327fec4111ff940f61af8388a0770d3402946938eee1a4a81cc6a5206f3f3c02246cd8ed61b3281ac1ad09f11b4639b86d0a0670f341fd5023884a408a818c61705ce191a817c5490b1d1c962ae8724a05b157431847578eae1442802c56f0c853f762f086428efb185c2de826b200a115a332c6650ef919ae22f860d0f121e3433586650ef61c9c7ee85010c413fbe30683570a7e3fba815c66b0ef61872814c1cd0a59409e30b81cd05ce15dc32485b10571409618a83888e4b183420887251ff9406680c8712a0470f4c20650218c2e07341738577056616c432447258e4a18c4335859b0ef6186a80fc78b0e493ff630684450886141c7fe46378c1618da80ec61703a603cc15b501b8ade191a7e8c5d50c69104630487890f1a19ac332877b0e4e10422cec0451fa20a62208c445088614042ce861a84b70f5c00e425784b6013412b440b882216bc20550198ee61e3a80bc36b06ce007280ac60b0c361af4809c60b0ba2158c31944d1894a1342808c35f1fe11d4e25781828e5b19ac3a985108ccf199c396500f8a7e116c806c47b0c16402c30d877b0cd61c943c48f8ea01711ec1ac85690c16166c2ce86311f261102804c77f0e4d401e036900586da00721b2c36506c200727c9cf930e4d400e16585550409400626a84ce9fff3f943c74ffd8b4218c27fdc4ad095e00727fcc5d3090218c237ec7650df93fde29b83b706aa01cc1c04ff58b061df43bf875e9fe73dc43ae4ff18aae3ee27f7c78d0cca1c9c3c4866b0ef6116c30d859d08813fb62ae8feb8c1618ca7f4c4ab0a9a13127f3c1cd04651af67ea87888cd319a435e4fe58ee61d2a3aac7550a213f8e18e84d09fc31d343b287149fa718e47e982189fbf144439587650ead3f76306845f0882167430f4fdb84c20a82318c60b0c613f6623886269faf1c947eac78b0ef51aee3b286ba9fa71aec3b28790852f0a5c0228fd18d9e3f3e3ad86729f9b0bdc19441818062068c10f81808d431de43504fcb87b211427e4c26705653f1e2b9808b010a152403181cf0a593f167e28e25033e38c27e2c19b033a38ea7dac34b1f693f0e0ac81749f8300cc17c835f064d3efe0d181a104093ef67de8e5f067639aa72bce57066a0ccc72c4e579cc20cec72b4fbd86860cfc72c4fbb868e0e227dcc617038e14b27dac0311f693ede0cd82949f6b061400d832a9cf700cc1a580529cdb39ec2bf8e6c9f6707dc12f4fb187aa03da7d7c61705d93eb62ab82049f5703040a946ab8ef21aaa7d4c1a1006205640c24fa7806206940294fa58062068c0c346f38eee1bca36dc6090da61b6c33586670ef61cb422184450b3a14043114fa38186021a7d0c60b0baa0b8c31c4f9f8ed21dcc36b4f9d88ca10bc24d4f9b87aa11947c3c6151f0d3e662bc83b28857177c21584089f2f1e2c3694f958c1609842ea82a91f0218ca7c9c6650f193e467b784569eff150c7bf44c38956130a0f3c15f0472079a7c7c60b0ad20d6431885a108813e3630582dd01d20af40dd82a49f1703bc1544141819a05027c4c61507b23e1e1b4844e9f0b05cc7c1c4ab062a13227c0c78d0dab1dfc36a4f7f80e607aa7bec34d09f13dee30587250e4e19ac332877b0f1a186c27e86309ef31a0c3bb87089eef14443c687558efe1d527bac5c10a7e18727b9c261054d3dc63c587889edf0f7400e4f6d85f20cba7b5c46d089d13ce2ad855f149513c6278805109e5) (q (ReplayFast.packedGroup 6 0xd8c81f50d188ba1112827cf6b0a32413a80ccf7b08821404283861b0d7a18c21fdd01907f5433e372870ca19b3dc422085070c61432e0478d12a19310542f450c787aa0faa862c6bd0c39430e17b8326a183187482482a2a17f0f4c1f550bd834e060a85dc7850c3542e68048440a16f0c143788044a16b153431350b38efe17a43b6c70f0ed911ae1ea831108d60faa858c28f04f942be032809aa15b19943b750ab88de125a3a7c5c309ae17aa38bc1b309f11c1e1ac83cd0e921d3c80487070e2e11241d1812d07f942a6119823503960612853c7130e514296361866ea147073415950a180ca028a84fc17304f93e2e7c58f68a13b0f54235831507d5426e237831507a610941f5509986be40962a7846f2049425e2a79024a0870194821509580ca0272849c35f075142462bb908f8bba190a846c4d70969422e0d3822ea1130f5422750878aee3f72842c5770c8d420e29f861aa103153c18a84c2a0ff15347ec507d8b8241ee29f845b20ae3f5c30d50778e0a1caa837c5751fb941762a984730c4d415e1e6845b06ae110281fc467089d4006671812319813f4e0d884f49fa30d642204fb38cde1b0c1224fb187b2113a7cac1b109f11c0e2ba864287f31c0c38983f89f2302fc0504f8f836e1d021d5c52107553e2e77e85e71ec13dce17b832a97f7198433146dd8c1e1b72574c60b1fa51f4601690768f1718547c8477f8bae40fa3bcc47b1f1d1dde3078f8a8ee70b5c7ca4771894a41ba3b5c61517f51d9630b87d08d07129434147638c162ba23adc60f20b91d6601090568eaf182c7e8475180be3ec23a3c0c31f6512d625184b4899b12942664165804205920b1c02102c50c1e0118306860b008c182430980460c2203cc01f00f101ee00f807a80eb007c03a4077803e01da068c02701a1034e01380d2819f009c0674093804a024a048c02501210256012809482fb00a40be430b80460c2a0b3c02102cd1cfe3078f72864300ac190432380560c8a18fc02b063d18d63058634899f1294267473b8efe1cfa387c78b0e8d1bb63ad86ec8cff1d6c33f46898eb61a2237cc75b0e1d1bde3ad86f88dd71dac37546e58ed61bda34ec6e50d391a6637286988e2f1cec38b46ff8e761bfa34dc73b0d351a5e39d86968e831d943ab47398eca1d8a39bc7730ee11c8e3b987408dc71b8c39c46f18dc61bc2388c6e30e451bee37187108dd31b8c37d46df8e6e1d42361c7370d851ace39b86b28d5f1cdc35746778ef21ba233ac7790dbd19863bb86608a231d6428840458cee0112337c675008919b633780448cc719b402240138cc6004a2d1c55b094a4002152c47f05ba03bc15185a70c160a9428785a30a1218e4393c78d0efe1c9c22442a18c1e0a82154c60f05510a8e30782a2854f183c153461b8c12186a311c6090c45188630486209eeb18247ba46398c1618e2222c60d0889112630684488883183422044438c1a110a223c60d088d12de25184b68973128c25c44bb894612ea17cc03305f13e7e2a58f9ea08700b482150798a922c2213ac61104e9416e0e1905aa037184c80d50058c264012818c57720613f763098fdc9f9b00cc7e65003838e400a7fcc5691ff13f2e30a8fca9f93185c7e44fc383423f0a7dac1a71f69060e0188182830b00c40c2418980620622195c03306550cbe019832e865300cc194432780660c9a196c03306593db60198f6c8c8b184c32246478c26191a321c6130c8519263098648830f00c40c344538c2a114a228c61508a10ae630b82b888af185422b444f8c2a113a22ac61508a93dae30a8f6a8c571844315415d895e057217ec4ad05f9027e016809e814700b405140d7805e035a050c02d0141026e016809a813b00b404e40d5805e0352262c4ab0989131e25584c68567185c15942b58c2e0ad215bc617056d132625584c88c5b184431646298c2218a2313c6110c4d3f863048fe08ea700c43a946618cc2004a14bc0b9052d41de04d806720eb01a4296507393f2251c11d892085f70cac25682fb0b7d41c6293852500de3fea837c563099d0be617c8328a0db16b42fe502b805a00c41184fe18c1a182c5404fd58066102a7cfc25316113a3668982131d3930562ef84270c0110c62188052980b0d7c1d74bfb87aa16fa5f7c9f3063a27525e8c01501ed1b4e30486d2974f12942b385d902f6133a319c6090c652e062e285390c3b182430e46b78eca1ada5a7c57107612cb60bd8e8c8c3f182430f4b098ae21652574c3cd08ee110a319c61d1faa18ca382c7650e092b1e23b86308da740ac36942d38c1e06f416982a08ed31dcc1e587688b533e7c2d446b98f161ae253bc18d16f91f4610e822305711f362b8858e8f9710a42fe474b8e961dcc3814789884e10223a1c7650e850bbe309861704460bba38ec8b70d4f0b8c4ab468d804a024417280928d07158c26646718ed619c402245298e22053437186a68a3f0f1c3c4804484eb1a345968a7709de147c2ca82750a522f842bd8b4f0e3a17ec34180528f931d043b987808d072e9c06f8bfb016e030c05f824f158e2ba402b80250f92024434187770d3e053a3e4c6130c2e049c1778bd08e3b2fec5f08b4f016e1794602834101c20f1c386876b0e3a108a346cb2d14ee13bc28f859504ea14a434647c7817e014a346cbfb00a602fc574839d1829) (ReplayFast.packedGroup 6 0x48ac085810115553e8e1028fa3041548e60328ffaa46f2f0c0808b2aa46b3efc8fa471d8e3a264c4b5923385aa234a38ec71d24630b5c16e88aca45f02a456e52258afe2d024f2c4d913c928a626a8a28a44348845ee833b17ed29de9128a7716cd003e0078162a45b1634278522b962e03fc5594aaf972e042c55746cfa06e179c3678298a3032e5c0808b1294df11cc18b4a67895629bc8c08a66a453179c4fb522783660a72912c19903262d42911c02300422d6a910c343067e2f5290fc0af016e2ae290ec0bf0446097290dc555059a4866238862c9f7f00540238086972306bc14e4ad1805200945684b6b9f7e0612536ca6d1722063c5be4a6d833a064c5b54a6b980e040c5934a658956299453684df14d53fce2988ff2a42f147429283a90b72113c5818af907320fc451a8aeb08722bfa905c4d513ed16d606885b5083947c61f891f093e313544f8488d89b2137c4464897a416225a33dc67b029948562aa8fd8a42716e41f5521189662cf2905d20b09b22142907c02b004e2be2906c0b51f652e9660b8c030bce2e92905c4ab2413225426b888ea40f12bc0c248998a1e111a129c2530b29225e25588919122226426a8896a40b0114378830aa4071e3436a82a2a40312ac025804909e947fe5aa84b3173147de605810323ed47f633891e6a3f7429411f51f997d22ffc1fa8b02a3ef2cac605810d158647d602f8ffaa23b1e0c3bd87391f2e44742c051f38aba17247f551eb869647aa303c607083947c61a08399063e433c1e14fb78cde1b447db51ef8dee1c7a8f6c55109853f2e2328fcaa3d7069c27b51e9801200e401e841d06121bb6376871e880f0da41d74405880a101c2df51e78d46053a8f2c1a50309478e0618084a3c309ac0e882b2a3bf13240d684c2a3bb155c105519d8b8646728edc0c3071917c62f885bea3b315248ebc0c1071d3dbe05e90ae8efb14ac0e88f6f089d16f62de877c8f1714ac0e881d30f1547561e68448a3a717547f546958d121a528e8c3d30b7d166686286308b2f16642898596a39f12943bf51cd9fae111a8e5c61b1fae3f428e4c61b238f42b42f450bb8cce14cc85d50b38abe129426c90b2a38b1c3c3bd51c38f061ce42c0477d88ae0dbc3be51c187b21022563c5d3158d3ebe3388faea37f154410451bd89be17a28ddc4730c5946e617f84b4a36f41343ca8fea8edf1dbc25b476d8bd21db426651b58bd61cdc3b051b38ade3f728d8c34d062d46be18e8ff909021e448d6c705074146ae26982390b0546a63278fd89fe715742e484df1fe63faa7c2c5571f0905061718140a34f1e443c790b18e861cdc25b85eb02be42c28d2c5b104f9465e8cb8790a3470c542a7827b099146860b9855104091cee39d875ea2c345843c7519f89be12dc3b785eaa33b137c25a476f8e761dba8cdcf711fd54666106820902d6072400e51978e72160a8cac3692111442e2a8910a9fe73fcc2c044ef89de014a8c9c05d01760214043916b013600461af85792231002e008800b0736024418f86e90d150e4e05e815287170e4c28c838a8a5302dc29483c2a32309ac0e882b6a31f007c0598662a31b146c295838ea317151427b43b185e60c121d5c3ab0761462601580271b39461e18286f10d0146161a5832c980b15d460251838a2614841c751198aae446203ac43900e936b61fb8daca3031354536517f8afe3da28bec4c1040d17ee2fd84f89feb14cc7fa517b8a3214ac10251798aaa18b28bbc1970042009c06d9036a2eb10e409888b2834306840c151738802035a8b8c6890e6945be02f8086a2db01ac07b468580ae024403b8fcf0d0901d602c80750cf303c43498678a2d7017405d809ca2d33fac8b3cf81054145961b484569feb3fd430d516387b210328b0c7370bd5437623b90dca2bf13f47f5515d815602a4715515b80b602421e2c0b7015a33421e0c3c1007e0f1236fc571075d13a633786df09d1456657d83f317e9455e028829ca2ab013414e51538ba2404c7ff8682a2a30d1c7b9514f8e6e1e3a8a6c15702c5452e0fa8174a293088c05f8254a28f099c870c2b721c20ad28a2c39b07f9450e060808aa28302f4050513f80be03da89ec15f1efd44ee03280f6a27302ec04551378ad618e289ac12d19ad44ce16482670c52146c15b5131839a0ae2897c357070544b605983c920be01e2895c53f0c4144a62e4910ea24f11143338793224a2592574c56b15d144961718756a247143c154512185ca18d288fc5cb20d5447628182a6a237070c1045119838614b288bc5dd085e17f288ac57705ce1922889c3590ada0e8a334d0170a5914460478355043619a428851118d821b3414c510f8c361af431a5101858203b488050fd8c8a191c2d890fca21b3dec7fe510b82e61312884c2670569104607584110c693e3e2b68f8ea07302dc0a5d0390295441e7eb9056a20b14ac104510384c20a8a880c6db054543fe0d28186a1fb148c159504781e60ac482350fb87aa40fa87ccfd7088943de1fa8f4e861b0c341f550f581d20a8a879c2ab01f143c62f08648a1df05cc876c551099143ae164862ca1d315e429650e785560bb2872c1c70565438e13385bea1c3073417850df8cce1e4c31a50dd8b92170480c50db8a72171430d50d980ce028a86bc1c71f9143560e881d304b5434e0b58204a07f))) (q (ReplayFast.packedGroup 6 0x4c6626c85cb0bd54c5e8e792e90b05114e1b4845286fb0edc1be531586de0db40d0801d02d609f2989c53d09694c461ec85bea61f1594396530d8abe4c2e1db85808e77467439d8580a6131b5c223850b20d54c1e07688faa59309a496453058c1e1ca4397906b209a14341544707863a1c1c8e752c9838a4b22981c5190a56082a512c5350a622892980c35f071d16962d28740a56701cc2a181e89a13150c3a04cd599aa350409d8e4699bb0de41e44cd399ba352c09d8e70996f334c6c28129196d334e09281211a1132d665a8e391a7e04ec6694cb5a56635dc0948cb4a5ff315460d813b18554bf60e38267058e0ada86bc2c721ad44c626c8582953b45540a94a89953a2a2426b8a92952f137c54b4e3785ce44c26cfc31d1b3d31de6f28e3701fe31da8cfc531233d4bee1ab8446a5f3018404352f7a57603da7d1cfa300be082a97ac0c301154bce289852107114a5694a82b6a5e315842c152ef803203da976c0450df60f0a975c04f02a54ba6387875ca5cf08bc116857921293b1667d839f1d893be606281529ddb06c412f4d739df235cc1fb8eec94ff13645434a7380da017c1c74a5994fe296423a8a72a5cb16bc290844ea5c709ac95c82b8a5c3477c27c84c29efb13147be84c88f1708dc05f825e8b7b1e2c2de82b8a5bf1d3426850b9958e0f3423b90b90f194b7602f80888d771aec36350d3838a434a0edc7430e7212dc0ed8582a5b7134c14785eaa5b307347e452d786c6152482352d58a123faa969c5390b8a12da968c369208d4b3e1b7801c87bb0f741b6844ea59b155c1c850f986ae116c87c90daa5970a7413e52c982d60572963c4b7258b134c94f52c38a62137c3a18739233a0dd42c0504b8c3a41248254ffd88fe117c0758ffca583152c0e38204a3234ae48c8516189be45848f951978aba14c48f984df232d4afe26b8ba68dbb070c2a5852c8a0f11fc07786370c6a142428385a10db94af630e86bd2249050e2b58487011e050c31c52bb87b240fa95cc01701ed46d68da8582a56b005c0e28fa2a18b453c8f94511a18a3faa277c56d0a2113b627684eea08f185c8234f778c163dda376c33d0dd9495619992548efb074c3be40038056000a859c5d721651c1e23e870685f700cc17d51b78baa46da951c34125454a861a292a0a537029c94d523d81b248f2048c05b01214a262e49288828312140a0400b815a002a8d7c569235d440622f9100a4ef098495a51d38aba474a928c34524ed493e056924ea49702b49284685815a492a2fdc0a70d0906ce0d985fa8e9f172c3a751178ca6445a3bfc5650efd13060d684c0a56f0d2c194529785924a5a8f7c1a7030945360c6914ca33b14c48ce51cf8aca473a8a5c1a922954576056915c878b02e41e247718ba21dc2341c5d10d051d1e0d78746817702ec8f752478cb2417211ac65b046946ee02e9246a187154c8dd4517868e430a13ac51704e93f361a38fcca36f0b5c8db8fdaa56b06ec16b82a09eef12947bb9012a56704840928d04a237092c88d46518bba1942958cf930c7145a627e850322d14abe0d78052883f06c427d44038806035a20dc41b0086107a260c34d09814ab61f185bea3df01748b5857901350c7e1f8831f23de107218fc3f107320c7a955c4c302e94aa62b8825ca0eb073c1159074a54f15c42c992a58a320eba951c39d07854a860cf80e30ce14a7e2a58592a4ef038c93b400980461bac3388009060902160618084a53b3de41e1529b86f61a12035c06d00d614b20d0c269003905660ac81a0a1c715c41af85490a591bb637683048ca319448024a638c2e438a0f6c1ed148302fc3e8437d86aa0df2474ca4111ea23a423a88fa94834a6c520847d14c54a6e2418479149108d62a38fd8845b08d4291822ca533153431652979f924a5628d862c8283050434e87951f414a0e9418388a5231214948528f8f061d0c25d4143a51e050a41fc5d5107d4a4e05e9094a52344940a0928f8d361e4a946c0c1010b017c042528b8a9206c481d8388a51317042cc5287837a1dca942cd211ea60e6c7a452838aae02141c552818b5e113a210d0370e3e1082634c0a718d149fe2788f838a9e3e0a0f8c1f10a5949b61cc926c891310e4244527d809a054a93dc023067640da33dc67b00ed49e61a48052a49f016c927414b81fe007c05b80d9029549de2f38422a30f0164938420d86ee461c93842038406146c10644c1898213da376c6ed0839490e1919243061149d61a5832aa4e70304043517181820212048c0ad073a10e40489171091549c6059837700ed49be02c8076a4831784920526d866a0c7a368c6d10d2149ae02b80a7012149a61a48326a4cf017405d8086a4cb45bc931c05f21f603da930c3c30e1a1c243759063060a0034048525f87aa114292ec5750c8d496e00a8052a4b30cd41cc83c2a4af0dec03b414b804e04640a5525580560bcc85b5253836613da030c06100c614b2928c39d02520242927c39b01214936096915aa497015c1bb807884a7152c129524988e218aa923c0bb010949160608052a48719dc37a52418aea19221d3c2cd22f108962a287cc843b0e941d3852c83db0874112852c83cb079428181eca47f19bc3688294a47b065c1428294a47706340ab81648def06cc0d584c480071bdc81b8003063d47f605a91fca457) (q (ReplayFast.packedGroup 6 0x4862009c0130a221da416088330026144416085c10f1a19943c787370f221d0c16682d70b9e098430781bf109e128c29c90db20d611641e586ed10a6070442692d5087e211c41a824b05f9070628882c10c1e09842e7878f05ae0b3439b81bf109e1e443a1878d0cca436c22c86ed10a6152c2e084a320d60f2c29c938d106a070c125820502be0e1426992d2837f1e6c2e08f85037e211c96a884c80271e3416b8261002627540e089e10a0e0f3423b912283831e3436a885726ee24843f882cd0bca0f540e085c313d643bc2a8830f0626455437b80528383004c4ea878d0daa215c9bb89210fe21e3c39b87910e9a0b342e78f9b138e06fc4f584a313e6135c3bf41bf87aa442c96d830e80271e3436a885726ee24843c88739059a0b5c13092b50a0e4a1c1548947036a140c284931513d6170c3c686d510ae4ddc49092b50a0e4a1c4a389e10fda09842e782d70f1e1b1414682cd0f221ce415481b50a06142498a89eb272227e41258573037e070428687430c1e46f48358291079e0f4400986af02c64b1a98ad1ab2342092c4fc52b587a61e3436a885726ee24843f882cd0bca11947d883dd0a3214ac9ab8b9126290c3e0b990ef0aa23e14187909f256a06841f4936303923e8c22a51bd8e6e173c2f584d3221627ac3a789f285ef0bdc18b51238daa4024891443b887646f273dc3d522c924962ae8580870f14d449242fd838615cc8158557040a05c4104808305fa4e3c20a92c50bd10e162b9859285fb155c8698573038640ac102820902e2020c0408387070a164c00e8e7b05f946e62c9838909a646e2864d081062a134c86483ea8cd315c433445b581ba16d2146c029004e0a32998c58126620dfa8d5d10b235646829c8c2d723e61e3c39b87910e86173c130860f0946170c8cb91611fe646743ca906b01720a4c148833d079a181a9c7c3eb0622014a9abc205041205ac00e936300be115221fc2610c1e4d5c9438791087e1e3a891d12308914cb629f932ca407128c29d9202887f41ac21f9202a5ab14fc22d910f210613fc21e877b1ee23e5c96a538da4060d4c2275389858214423b4c2bf0a211bb639b876885eb0a4c17a83cd0dd9480e307856b037a1d023b4c4a30b861da462546b18e221ac28dec60f037614dc3a0510385ae098430782a90ee6113c36b85050ed1312e8ce879505fe10541f54a5394a604440878c4a94a7393c0858c868f2b170c8de41db8b86076a25bc5c30a7612da283d20310ad0a961528f810a0d0b363ca8f9b05760b5c28882cd22064e1c3c68a530daa4e229c3c2d7202627ca881c2bb0a220b344f04a61890a29823cac79514a70aec28882cd10ad1e5615d82cd0a220b5c3ca8a530f1a1b54881920381da2782529c2d70b9e480a3cac5cf05760b34288846507aa0b5c130845101ca0a8c82687951fd6404c2b48a52a407271c8b489e0a36f15cc11845118b9e170428842cd859a46dc11a82bb05ae0984901891d08da4e1c8f951b7857606ec8db85630aba4e2e11a89eea71303b4881520385760b34419891d240624629c3c78d0daa440c072925ea40703b490191f2a70b03b497dc45d25f54e0e28c844ea70312044e5537f86ee19ea8b4c56908f618e27edc569090218e2288c26105ae45a430e8fdb0a214df60e18230a6f714642908590a613499c11852d5a5aa0aa2943c56b250d46fe0e391bea33706dc11d92b2a227023c88950c18b5e190a288d1690a213f6e3bd85091f2e3f6a44cc0e921811d9e130860d01de4c14984889889ff1d9c27f85052336186a39dc4df0e75076e26f81daa6f314cc30d44ef85be1294277535785c24d5a9bbc2bd24ed4b7e0dd91b68e2b4b7c38a46bda1061af47fc472d837a1cb28afcfa9045d13be0bd84eea14f070c8d0489991320aa2819c0cd08f203ac81990a70885342630781bb06aa34223bbc1a7030d16a60bd931e8a17143c28585a90eed1d9e304876720d61e343c0915ea60b0b5413080ef26094dd626c84cca6e7172481653718ec63e4e7c98ac6a6df157456345a5857a06ec29b85a4a6db13c460b527380be49ca878d0f10a423ec2396c56d06aa1cb2994c35926514dae2918208a2bf457c30d52cf87ba4b3c22753698ad2121c318477189ae1dc29b3c54b041113462b184d09f6f066c7db5365834609629b1c36d259d018e04492dd00c611529b0d2f50b294d7e15c935d8b6219229adc78521054d6623b90df0ec54d5e2b58feaa6ab15742998510a337466c3bd50298ae640a203cc057014e01e236ec5730db90f6e206840b07b60ca2987c4a506b24c3a9a9c5e10c894d4622785af0c914d3e7908d0d027636229a6c54926014d2e1af838ca69301ac07e50a385ce428a9a3c5e108114d16023801ca6870d8c1c7511f894a447a0f3c5450b26079c26253418ae60bc27ebcfd721b54cfe29285bea67b0d1421045a58b4a0a9a99dc1a10b7d4ce607780e91115458e21485df22c54cde72384931e311c2e33b870aa66b099c15c430789660c1a8a2c0cd0bb645140a253338af20eba998c4d305fe130a997c2f121ad4cb61aa8740a65704b469153298ada1d021cbc3970e814c9e2958206a263156c898532580a2060a991d05f07854c860af84c4a63f156c26c85cb099d4c762f091c08a53036409285288cf7016405780ff0cf54c6e38686eb060d) (ReplayFast.packedGroup 6 0x18243768c4b05020f541e989e301ae117c6d941b98c32179432f909d13c6117c23791a31e39058626990810381045e4dc807113f6170423090830f061ce435b86fd0a661fd43f98fe902c227247cd89e30372248c161807307060e0417f83bf077a045c26981c10afe131c0af81e4822f170423090830f0a1a5c3c087370b9e17a42f58219052249ec30386a520f611e40a781168373170423090830f021cdc3c187430546264c2e781b90bd60a3c13382c704fa427c0af84b713d906e603890f482c327ec7fb855f076e0df4491858105fe134c8f681c080e301c44fa41138cce4d6a038c0710546264c0898923058e4bf42a581c71f46057c0b98fa913da3f7426b92d312921cf438792be822701c44dc84610a7e0a8c4c9857b0b821fdc3fa87f3058601cc31187830f021e143a186fd0d6e1d3439b8697037227242b881e7129207ac4f684d725a6058498983031f36278c1ab83810432147c05b81e9022508662e782930bda038408b41eb839a01cc30b84ab0a8a28941a9838305fe13240b786688373170403889b90a7e118416186230f0a1a5c3c1874d0dfa01cc1aa838305fe07ac4f6854500e226e423085c10a7e0b0c31187830dfa01cc1aa838107720ed41c182ff0c1212947c787850d2e1d3435b857b0b9e06e44f681eb89ae473c4eb842507a60fac232811513c607a607588d283730bfc2b284b10992130c0af84d303ca1334267831b031e0c2412186c30ddd01c603882cd124615042e082c30c3a1e0c3a189f508de0e2c17f8315211a27b2073c3cd08ea3f42038c9f50a920b3449185410586179415189930b82086430e87830d6e1d3403881eb23761e0439b87430c2e1fd43f985cf03ce25240e683630472163404291e303d2079499a805500c214240dc815f11a6087c2558a7713da135c25a874f15ce2fdc2f48b2b099a0cf41798293015a039c5fd43638a92164c11884d302ee069c0c284cf095e159487189c883cf06dc95f8ba713da134c0f341eb8ae616144a489f5036e4afc0f5932113d9086649182c30a821524304843f0a4614842ac851d0ae215cc4e4894913ea06dc252817b06c608642cb84d3174e1d2433287550c460d6422c89e31f620f542f18a62843301c40db8239010a07a499a86b505a21ae410c4363a3060d8c233862313c62a2c3bd443f92460b0c2a085490c2e1fdc817859509a61f24127843f0a4a3f1c1b186230f061d0c237838b05fe0c547ba443f8a921654127846f087d1f260d88923058615042a4894904aa030c1b186230f921e0a7bad31313d90d8e22c845f071e0d8c4f147c989a61d345d389f4859b1524151899321ae0b343e4859504960bc23e4c2a313264d0486b473f88de1272166c2a313260b1c86b92fd0fee0b344f1845f038e1cfc2b98587129227d48d0831313d91cfe3fb90d725fa0b344f1845f038e0b1c2a482f104960814853929f02be27b426982f5a5a61f2486d42cda6824b5a151c01310b23dfc50082c10b821fd43f982610b9e40a449182a313f614cc30e87830f021dec39c87371f2e0b34891873f0a1243d488e85830bd617a41a080b905260a448fd42a3802621647bf8a010b8240a4491854b058209847ba87830ef61d0c7cb82cd1292070c12582f522460a8c168905b24ce081c0b9910313d9448e07280ed13c6442e232925ea207092c0e185730a96416c933820702be4b1496942f5802621647bf8a010b8240a449182c11eea1dec7cb82cd1292092c2b987810e6e1e0c3a1854b04c2183c2e783731f0a11bc4f68593094614e48dc84d320d60d8c2f585e9096a0bd44f14f7597023dd44f68f85137140a61608541037618743bd8f9720521cfc23280ed13c543d6269910b03813fa61ab835513c63e6c4e44f7f802608d44fd847110b2098430785cf2436248c15e81bb20521b6436b87430dfa1adc39c86ed13da153494c8fe909a63dfc8d189b89eff14dc0398f7f02be132417f905113c63e6c98689c8a0a311748974fe9a1023fa489e89b8a05306ec15e873f01ca03b492f89e29fbb15cc0e1824b261208227edc5490b293e261ab8740854b0b741524f6b89564db2545c60d261d289630b9028860f0cfc18347f183a24b8a3bfc0ad2545024609a809080170cd400547698ba63f6a3b3c4ab14c513462e884d08def15249a545118a6628920d9c34f036511a632784688a1b170c8d34507809a13ea282c4d7151511a623486270a07144c28c92810c8513fe2898fdc887f15242c7928b0b29056e0ad8188887b193c32a89f8886b19544e842a985aa0aa21e8cfb11f120be21c2c26105aa43d2189d0db238a4afa187c65523650b4e16a8766859b098416941c193da137c4fd40138382004c16b901323e64e2a146cf6b0a3218b20e0c2d70026404c14682cd08ca070217ec7c90c350b3616b801320260a342e78feb0a120bf418781c1859a0b5c2e780131fd6141427e850920a2098430781c0861f497c1b480e522050bf616b85cf00263fac2b489c727122122166c84d27122782146c5c113e507060e082a90dae41348358787086a186c9c341c185ae173c009905104c210f421c84ff270d004e00981c104c2173c16b878f0d8a0a343c686d5059a08d423892990c5a14647b582fd26ee1ed448c891d2722246a17ec797109a214c9c8884e83830b3400981bf8aaa)))) (q (q (ReplayFast.packedGroup 6 0x7541028ad5229a0974056839b0d52083c8318092a547149c28a8a0124f2216410582c3124507960f2896aa53f147428a824f0b294a2e1a79287836218ca8dec4ab095e46f2940cab506f22f52537c525095614542568a6f14d30e3c18b46258fee216424a8b4d14d247dc3128bc2a4f31fdc29385bb23ea0adc7ee89928383147425584ad00a206bc0e08316a44b2acc5d58377176548665568b3303ba2cba908c4af095a4d12906c2131661480e5758acb02422c2a587cb0f1622077455551d383461d4a5a9c19703362d4a84ec35921392ade25584af0352303c0ba4401895a10041954a9b96a212cc5ba4a91a4222cba543c5d7099d29a608783e51815296e24a848f14ab47dc5a642fd85fa12d2528cbe317a60ddc55b41618cb2134c28e852506960ea40b0475f87e62bc2279c4ab009e013427a442b895a4ada0b0c5b9095611642158161150e2a4452884f314d214cc98b41618ebe2a6c52a85c502c11d7e298855b0b061d843af8fe50cca436c52d91cf14e9471625589ed09aa27d254cc9490476248a53fca7f09be135454c4a7f895629fc5474b938afe2e4a8e1c5ad085e180a0f9c4ab095e07cc8dec1a902e946d65a6922516652d8e5b184b317b146ce300834f1fa50a5e0cd8296a07b15cc81e4c439886373c0838c589887040c0868c4289a341147ff84d0a35724f411d89189d033b3c74081dd1935469e28992a4a34319647ec519f8ca6190a86ec3cd21b945e629f85c109b2470c841516781f203d41ea8017259d453e7ab8d2307363d3a7a2cd1f073e3d1234bc5c10d2d44f67ae8f510736349a1ecc5e107b2104a891c355235d0b362b482cc8eab15043aa503d8a96092c2ca4435886a27ec81e88cc882700bc0198412a07b0c7c2438369138540a606a840c9f97155c81e4435931a3e6c21a88cc8fcf3fec3b54435886a270c24189d10fce17847e582af01e63fec8144435886a11948784435a246233424184350c8e44be290831ea2473e6c4e1414385ca050a88ec3f107ea36da2fdc379073a17ea88dc03324f11aee0cd920c8437410435d821aa1a30d5c868510386be0eb287ac2bf03760b6c2cfc56b0b3d43a622d9082a1c715041618622a1bf120c0668d9c87470d6407390770745433608d8d10a18b174c24286389fc7175c7f1436f8c2a14941b7933aa163185499f8456a13f480c3c845d18ba218e23b1c5410ec5427623e84448da702fc12e42a78da60a9a319c4ab09ed167e319909d0b3e459a84ecfeb0b3618ca846c2d723a541ee2cf82a6a0cb05640c181a504f9416e0d6817483a309ac0e882b89fc715947f1504b879a11dc2e99018965b0b7c5965049a1be111235ac2c70d6940a630a93109f5b071c1638faca00b137c26b89eea007065411f86c10d5a19c400381629fef0f3407784488eb70afc3ad904917013fd62e6831d0aca1db235ac6b525f9226616088989eff157c7bf4fe98a96446a396c60f0e593f7616088588d6b1ad486b4fd78a560e22008c01112d53f460478cc09f1f0b8c4b447718b923e3a3a7c7830f021d3439b877105061d3a7e3c2e312c13e5e8a989da9f1f43143ca476d89ae1db27bfc4df26153dd67ae84951cd136ce80f90cc98974b0c85c481f85ca0b8440f4325864a0ea25fdcfef22492e9e2e49373229e1e52546cf29024e348a43ec5d310f91d560db8754951706f49944a419fae110a3fac65520091c5638a83fc8f9313c47b447758baa259a3b1c1bb057e412a39ec4d5239d1c1e2eb87068ddb11e482b46b985a2435a35ac2b1208e3e8c0b590068d4b152451246978b9614cc26c91c88bdb14cc98f91c50c3517ae23b92b10ec50ed61ac83b48b0f136426a8a8c8b0b15d41d445598aba12142e986308a770ea4284c349065512de03280f488cf177c301443f88ca0f46212931d07a2013c0a98498877f0c541c543b99a4e04846db43b58ad242e21bec5d320590d8e22f80e6863f0f54232844e863711d483d42cd8b9218c2165c3d320c90a4e1d7836724e90a462ee864885031c141d1408583ee0212121c0bf14824aa4050421f859645e210cc0c304bd07062a485928023004450082a3132607044f1846d07aa0b249c1862c8383004450082a3132607044f681eb8a9a0b2490c41e981124b740e982b683cb05ec4fa41d78b0e01820e0c011140208d4151899304ce004450082c90382039415b851b243107062e7801114020a8c4c982c904ce430c4dc853b096207040f289fb06ae216422e85c3094618342238445079e27d42ad81e9233e17ac8da815f0eea08e43a0900303ae248a0f4c55b0a76170c2e7828f052609f40af84b70e7a1c8c3a1870f0ec21dd426685810bd2079e19b831e83cb170c39590b10e5105862af8ff48023004442c411788f241ea038c571205d00462e086190546264c30b85e500e227ec32f8533022e079c49181610c3607943c189c90e9a27d426c85a91ed600444a44161822e01c430c85e50cbe117c4f192bb02c2275c46980d7021e04440668d511f5630d20f2c07113f614cc2e0861b0f061ce403889fb0abe0a8c4c981e71246071c08b853302c20aec8d581e483cf0b0c0b041b9839a43a20b0c07113f614cc2e0861d0f021cdc08b85cf02c217a420a81b903cb27b423787810e6e01c44fd811702c217042e785eb0f061d0c30c85e50cbe) (q (ReplayFast.packedGroup 6 0x7c1bc811107862efc386827725422e8214cc51514e603da12ec14d04ba14941f4808d0a3a0ebc7e681f307ce16e42d68fcd081212ac28a84af095a2ff45f383f11472202c7fd8a73062e01441a68c0b099606145bd425d8a4a16e422c844f04ba2f448fa425d8a4a11640a683e7011a147428a83af071e3f340f9814f8b7216b40a68fcd0812053a0f9c39d073e2f8a0a7c5250b72116422789bd0a2a117422f8a03141e11dc8d4807e829b16b428e85250b7214540a68bd9029e097456c81f316362f6c2278299167a12542128fd917aa0e241d78643073a48d403f928120c2281422f885a853307cc58d814d17b21d9412e8ad917b604a4292851517aa0e242fd875283e705345ec81f3167a040c12e8ad917b610e42dc852501ca115428e8bd5075e0e7443441f383e6053a12ecbdb04ba053428a8525071200b491c8b1b17b2041c198425d829a2f640169239163610e428a8525071216e422a92672502217a0c6c3490801053e909814d8b222f540a68b1b031a2f6a0a6c5ff07ca2f5c0a7846f005e3fec02a8bdb023e2f5414c825d016e107438c906920c61a8c925814d15b203fc198414f97b6047c2ff8af70b1a16ac34f8bd5016e053a207c5ad0b7200bc019840e8ecb043c0868bab156a09dc8fa8b99005e00c457b8b75050e1f123a9d23515691c8e47f88f1063a239236cc2851f6d1b3601692388b1b03242c680d08bff03841f28bd685332f6c1f6858d01ae2bda0c6c0b709560f945eb80e106821b640a786a30d9a41a414c8b990bfe09e45ad92230ce2108c20e818d033217941f88b7517ba47ac5e946d9824a04a457b8ad9005e48e214cc0e1095e0a640c58191030a2dd214cc2950532179c5ee8a9916ea0a1c06a8af68b23164459e4629834608843a94331a4ce2ad212ec33106820cd412e8bd68c4b088c85745ff80522dfc5ba459189262f7a2c6c3ed095a0fcc1fb8bd70a122f4a282c029032619b2175c01f247d09762008bd283e712545ef417d83220a1c0be41e589ae482a0e0cb6902c3046408d8ac880ff25ac0f2807f05be234a03fc94916f20794168851d0a4e12ac03f8fa9045e08dc11c91bd0496091c124802d0382197c28285f51fa640ec4fd8161242501fe4b581e505a201fc86b9233132501fe03f85bb04fa2de40f282d10a3a149c0f980310bb208cc91c82b9059d07ce03f85bb04fa2de40f282d10a3a149c1178237005a48e43b282ce83cb25ac00881e51292164417587230fee17fc4fa84ab13da280429c85d903e608e415d807f0b5a2e043c187390c4a27ec2c6824d049e180c31483e701aa446c54d91ff050e0972314c07f17462df414380d5160d18964fa91c50c5117fe0e0929f0b5a01fc27685fe838301fc255862509e20702312c5ad095646cc2ff45d9895e168e0d181848b23168c2c8862505da1b622c8c5a30c4a1b6403f85270a3a40ac39185ad0556004446982c710b2248c2ec8b0f14b61642587c51d0a4e12ac2578a9920b613cc1188153237603545b88b0e8bb315ec28e85150bb216525b8d219023203fc5544b6995da04b4567459180fe16b428e85150bfe16440e04a5b94b6180a2ecc5d9002127fe99c930710611b6628e8527045e2a645e7462589a601fc2d68011238a17fc2ecc65d13f5168e0f2894885d71c8c90d82c916e2168c17589ff04ae2e222d1c01116e21c8c164921b057601fc2d684ab13ea27b4491899313f6176426a81bb04c20a8436c874d0b4605dc5b98b690bfe18943014b738a3a149c176822e96e32dc403f85ad0a2a189c00883e50c012dc632b801096d313cc7764a99895e47ba391c7231532035457a4aaf8b7612ac257827d229641c254cc07f172e16ec1438b711f5209f2391c9f503ca01fc29385bb09561454257827d02be25244f6850509a6416c90d8a010a7249e496982091fd21c8c11c89fb0ec218a62ad85828a0b004403f91c284bb2bbc58384cb15f1079610781e5095e083c0c482f116e5078659a91f5155d01fe314807f03c207045b4904683c310bc83641c18a0a305a03fcb790c5207840e0829b0cba01fc1f4825c93ff2a644fd425d83c212ac2568317068e0cc4027804b16f209e45bf86290a4e16ec28a82771ff6015412e820b04be2ebc56a89ff05e20aca5d7cbc317762d645c38ab317660de40ee857f2259097629385bb23ea0adc56a8baf16e209745d9407f83c2149428a831108de4684908807f071d46863fb80528383197c0e0829c96f3004428a91a0952b2de45f14a7fa44e2cfa282ca7f095627dc2828a9496f32fdc2658b78a44f2cc42658b4c8bf317e460b514d8a72171494790da96ff12bc8f24b5d97a612cc5ae41e183c22dfc32e801096ff2dfc0f08629208f16b428e85150b2217f45c84b7f83c218a45b4c51d0a2a10bc5c885928bf32dfc2658bec83c309e44fd91c510b218a45b385bb04ee2f0c2fc921b21862da415e81e1132607a45614b69a436248a2fcc62916d209dc5e188590b72149c2dd85150cbe2b542fc82b707d6124c2378b4d1f464b740858ac29fbb2a445a64b698c5212ac60b8bdf16d212cc4f649ff8a4e1474118822f0576147429285270b76145456a82b7208e44ea008c01113fd07960f289488c53489c2fb827704f218a256ac9931fba2802314c5150c524a8c5e3425d96b2149c28a808b24ce) (ReplayFast.packedGroup 6 0x15242a78fc30072354c6da803d1ad207743de815b1b4900f605f9364806b027c8c480350a8a089c6d280291ab600ec04f80350a8a3f0c6a9803718660ddc3db87fb03ba12cc6b485891b6900d66d280351b6a056c01e4035806a00ec01b8c33000e027c0128cbf0052356c0d384bd097e365c6a983770f6e07746b480bf04b100f601d803718661ef440080730f4500d601d8037186600a46ad91891f8600e46a98db502b6206c40084b3006a0bdc6cb403b806e30cc04f80291ab646242ab854b0aa200e46da803b006a36940ad88008077027c2a8855723120bdc6cb8da5231200a46ad809f0a96154401c8db50aae00dc619815b06ee200201bc09f0052356c8c48da5006e155c0ff854b0aa2354c01c8db502b608ac40d4039834e0d2c27a4037804a46ec65f4035868e36941bb8d96800f001c0ea80291ab63ea46a98025197e08846b4820f006a00dc01c803d2005001e0148d5b1f52354c0128cbf044235a400381dd237630ca003c007004a32fc0148d5b0452027c28991890f761ef401d87c10c920a442f087bf1f6a13646da403b805200ac26840078052356c7d48d53004a32fc1108d69041e027c28c8007006e00ec5828b030af61b742a491391866077412086c10d5a058a115c4b3044f365c10ec34705ed027e0128cbf0052356c8c48b051606027c027821d044e08ac04b82f90a59087604f804d0052061c6ad415b8da615fc6b4409fa31200a46ad88f1160a009465f809f1606056c10e409f813e006400b9325065123c60128cbf0052356c8c48b051606089c83a821d01391b4e2bd80291ab6009465f822103461b4a438c213047d20de1ef85be8fef024c17f9212807f00fc0528152807f0c445a0803f062202b43e28ace807f1fdc01f80b306222d0424a8bf8807f1fdc05380b3007e2bec56e8bf117ea1f7c3668b1e8fef2ae40568aa706222ab401f87f7092a2b123fbcac115522aec3ef86cd15551f7e1f980c9026216d2188d21f06221f16016805d1ff51e7e2dd827c8eff1abc91d414d824a2c9a049c14d07ce024a3b2c4ab095e29b48a58a768c4b02fc31247538cda3f3c39dc0ff24dd024e0a683e901251a7e0ce819503362d9c13c8ba28127024c0a384988d1b00bc7fd468b86820f0c3ef841c8bff038406c8afc8bf300ac0148b76869b037c5ce4311816e48ba049c68b0726024a14ccb211656179c5894093829a024c2ff834d0a4a16e41f38adf07d20c448a88adb0bf2113c14c45f987e22b92188c3e70d1a1a7a14ccae70a3a1494255915115b60a6432c823515ba0eb45728a6714ca0e6426b8a368533454456d83e915c2147425584ad06220c5c14c8acb220617e456e4311a2a22b6c28e852500960c4456e83ad0bf22b2c8fa8aa706f2217450a845f142117e65728439073228d21a6c68b029a12ac256834d062e0fa42fc81528d1705341f383e9093117fe0a685fb07ce14740a685ad0a4a16e425584ad08de0c5c1a3840907522fb45fc8c0318260e6434545fb87ce125a2fcc5250a2a475a244c51d0956145427892870b29024e24480928b1b14c439d44898b1a053217ecbf707362faa12ec5f91025024e049814d04ba0bf43a98b3e886f147429283ae85fb02340a6851d0a4a1224046851d0a4a12ac1d6886b0a4a147404683ad029a10dc2fd814d069a12ac27a879f095a0c5c2698525207649148ec8a6f08b20bf22fdc08d0a3a149c0d881a717162ddc1188213106d10de046851d0a4a1a341d68beb0a3a12ac28a886d10d6135426b886f10e219742c742fd85fa21ca12ec0930a4a0c6428e808d075a2122049c14d0a4a16e412e8093161617ec5a083e9168a11542ff83730ea62cfc21b8b488ea7023434645ff9682023428e8525095612b418b804f068e022c1d68b3f243617fa2fdcb0b155a041c1f48b44812709740a6809307d217ea371cc1717262fe234fc5ad0b721022346c51d0a4a1222345c3f1137517ee04685fb009641c22ffc39b029d17ee29284ab0a2a12b4534459181ba0fd43034093811a053428e8525012612261d78fcc81270974049414f829e283c22f8a04829f11742308a46812714940a6851d011a0eb42c685ad0b7216ec858859107ce0fa420480930bfe0dcc34685fb029a12ac2568317069a04d492786870d1641a43718489029e2ff2244c4ab07e2122451b8a390836135c605468d829e2f9a2ffc5b90b5a10242dd90b10a4a147404683ad0d1a2f8c5f285ff1ef21dfa346c4370bf72fc45f983f1087228d221bc1350bf5024e2dc85ad081216ec85885250a3a02341d684ab0a2a2c8458e8b1f16460fc40568a37147228d422e845f086e125c8f8877f147e0034384921b2352196c831892700fe28ec049853d036e15743468f768bf702b4927868b0df649622c8cb270b222efc5f48bf5066a02b42d685b90b1a12ac25683e707d210245ff85ff0d161bec1e18373062e0d342fd45ff815a493406b92168bf730445fa8bff018216b428e8515011607dc5c7859304ee15fc30192291741164608483e9180d16361ca8fcd03e510066038be707ee2bfa0f9c1f317ea0e6c5f442fd8b8a14e417e4331a3f20cc41f883f315f10cc65f283f715f909760a6825d07d20f9c012808d0a3a14942dc84ab095a2ffc603844f17ea0ebc1a080ad1f9a2fa41cd8299062e48d41a68ac11822))) (q (ReplayFast.packedGroup 6 0x3240988074841b0bcc10646cb8a2a14941c646c998aa372c0828e46833b1b24365819d031e3a4a365c6c91d0a064c75546c98322067c0cd8e8a819f08840d18182801f065c142923d0d921b2c2d586ab001e033a14ac6d105292dce7548ef30afe3bea1fdc5d307f52dc66988dc10242331a5b4c2df12692d9e5b38133023a04bc6584b678072046c08c8cb8807b00ec01e8119023e32fa5adc843104203bc426403b96b600f401d4b5b998634ac09d8dca967b2cf45ad8ca706ea324a5adc37706f23cf259ecf3519360dec7ad4b23a27a0e741cc8d1889a30bcc268421b82f6120c18e821a963b099c42147339cea044462c42d38bb60f3422d82d28e630d947f846c7879a11e42214693908e116c231cf9b10990a062a090f48437023c2b6904104361b1c287828081e3118c39987310dd61a4c182800d01e12c6e292851d07592c4e46288d308ee231a374c33305e60e6c34283210dd21a0239dc0af0cf61cec02193228fab05640d387d4807b046c01e4aff998a36ec0908d2c8b4b03b445e457d8682108a1c0c72b0e5e1bf435b904d07024acc2be85a4946b037c51a494d8ac2157c2ad894c95ef11dc23d88668597177c16547f39bc638242bf8e1887470c741d147e18046008400f8c5a8fbb34dc0908cca8c7315a431c87690ba217544b944e989660cfc27447db84ce0b2494a436f88be412a1b6c36d06dd1f660ce86068bd316fc1f582ff012513368d6872a87df17347f28737223e13341f785e8835706bc0d5820280eb041c03a47d584fa09a40c147d386ae15745638c4b0f211ee6064812d01e11ed64d9823b126d0b6e16d91368ba3158c2e847a181c648fa3a2c35721d2116c8e6470184764bc234cc60d1f1112e625c8e630212390225cc10302023c1a1c1c01f0046324463a85e719190dfe3d082c30f7105ce1ab90b8822b0dfc3a2801f0f2e117c3ec87dd02e612e43ea83830e021a6408a80eb0f4912e63cb87d90fba05cc22f84b8870714fc1c141738f2e0aec16082c30fa61ed40b98f85038e15447d192fc8fb3117c57b44b988de12e23ebc42f0ca61774300429b8536014a3a2c7db0fd210bc1bf87e11f3611941ea90c71f9a2bfc3cb87d70fb20c743a287e30fe640fc3ea47f388c20edc7a047458fc21fa42178465218e3e6c7e68aff06fe1f643eb831d0f2e0f5432887f3090240fc3ea84611e9d1bfe02f80f48973008c18a91a31e010dfe3f087ed0fd20dfc32c92150f690dfe32c9247003e008c11a87e30faa14dc23890b50fba12e43a286ff06fe1f5c7cd879720a21f6a2a1c54320a113b62a5865d1f3e13b43e644b98a6212e21bfc01f00460d5429a83b706fd2be68e78fff1ff10fee24280cd07f62be2587c31d21bd2c16275822495ff177c8e04af9890a3e8257bc021004645321c1c01f00460d5c22d83828973008401184d509712b6e2a881c7058e4bf40b98f851f450fe62eb831d0aca11d41ac83cd07f20e822f5c56b0bd5096656d82591d920ddc75d425986f6096256dcc6f18da0dd46354ad988b62132565c46108ba2782564ceaf1d5a0e6c6784ac58ade4d021b8c06d06e11d3e29c85c321b61d3c80a4ab59fc63ffc3b44aab830e43fc0d386049553400409c81271aa12a9e06d80ce951703741fa839b0d150f0e1ce813b07863de493541db8a7a076a443c541110d0e8e23a83a28eab18243aa4a7d8a623dfa539c5c31fe917ae2e985ea94df18345454a678bb6299a3b6c3b70ed906e630b81b88e0f159438345ed8b8217b252dc5c314b5073e13381ce80df0dac0374007804e001a536c549237129a624191448b4b183c2d24a67879a40ca532c6092659296e2e49160948f008c92a4a3f869e06c45f04a35833647f2517c377001219f403b8005001a134250dca1b1caa39e409f8ce29437286c79581271a4d286e09581291a2528562ef91d0870b0b041c24391862a096c1b28081072121c60c790a510e1283e230908294070b2494c49f59b3a0e6c6d2496b824e048c65f48ff806600b4478ce6919be0e6c73240bba1260eac05d9182910f06ec15f907b0c39206e15188ce80e301c483c81b10a9215c41af934d0712030c17f80932022289412a48018872041c1bc885e8ea7007c3a947fb823203422a7c54f113a29f422e8a2e8a9f153c230845b110d1f2e19d8023016e037c336478987a6177c3c447c1809e013427c474b8b9a157c18e84d9099a1d2c1d0473b815e1cea3dfc33b06863cb23dec3cd08ea117c8e547bb918a23344608355076e1eec46991af11951eee4668535076e157c3dd87390b02194c46784d911951eee46685350f06193c32988d1119e170430d87b788c220823d1c45f10411db61aa855f07411b4e7cd88c28d83063c1a080e30172181a356c21504263a622cfccf719d2084468745898bbe1f2a07ec01901f9073e163827c8133017c97b916e80df073c04c806e8a9f218c22f8a1a89a3008c1bb833b216d12f667d8eb7042e3a2a223c127027234f217cc5dd0ca61c0a17bc3cd088d0a460bd8fe284b30de475c424185b606f42cf422b885e19742fe4227830a08b20adc5c30ab61db204fc5330c4100f609a812d1a9900ee66f8131196100e66e091351a8500de2418f8a806b00d43d684810f5500d624284871015001e01480252312356c65f809f000e00dc619803b006a) (q (ReplayFast.packedGroup 6 0x2b9c6058bf717d60e6494d4a4793ca22464488a471906043c6524a478216043478d489198ae39240888e72911b435c8b347c5a506021a39dcc130db320b44158827104a29cc41744e79b9a39dc62b8e6b100239ca26ec5192209100e5e880528403144c9b541fd89be136450f41f98af62234448418186920cb20bec4e502fa38aa03ac03b122637347358e7319c2024473b40398aee457a004c57b085a12541ef83e700ea07dc10081fd21da09dc13882c709e21bfc88580090a4a1f14626838901ae31aa004c32d0af613c426d86130c5e10542df863d080645ac00480390f56060439d8bbb0106014c0c584e70af613c45b48ed702062d6a0c0c57b09e222bc3a98e5f177e300c7298e311c76008c0a6c0db0db101d61f383df092a10b40ea827704e209ec877832d03f2442c0a680750a2a149c10340758af613c41c586130b7e100c633807482c3070c86c407589ca15ec278838b09ba22bc03a8be117fa2fb41ba80db148e39946e28801189d05362bd81f907be09c41f390ef09e210b419682c7071612540ea8415175e12bc28e85ad0c92035c0c08c9120e21ba43d58161029a2baa5d7c57b0c2616fc31e840317dd07e613d82c703f22a145d741f987be09c416381f9192614945d746e9812629fc5678b41167e1ba45564c938c2616fc31d806b01e9322e2ab838e98d72bfc3dd4c6793ca304c3dd4bef848e00e43dd4bbb80721eba5d7c31f01f12e5e5cb891e8edf14c42e1876f0f291a9e16e86a6972f2434151891096ef2e5c48f4b6993ca378254bc2d516d107fe6ed8bbb19e907c60ff81f0950b146499349f1927208ec48a48b59d52375467780911d4d22ce5f789c68beb17d44f848af93ca39aa2c3cec51db50eee7348cdb073e39821c3c5330a6e0e1a006c587152e2a12002c19d0716193c885800d000a0eec3d98c1d122622cc45a88af08b63d621ddc73b0afe0eec60984e78f4e1e948fe400d89ca06742738fbd001a3dd460e8e671a9245d46e3400d97da009c006478b83521e2c12b49f1869e40d2006cbe117fa2fb42bf80db18ae003472f44e5975e322a26dc4db09ca3d0c1998f32877b00ac5bb417d82fa395c7308e591cce314471a8d4905e60dec0cd80db216d05f601580271b31002601c8912800b1cec5d7800502fa00241de8ea493cb27c44f289e896eb2dd46928c1b825604946c843bd8e762ebc63583bc848f02fc3e382470136028400c8bdd80d228be19585848e77324c60d43bd9d4628bc63343bb82fa136c19d83bb077a304c185873b17b9324e06c80df1abe15fc6bc4c6b975e0014004430b861631aa626c57b09e246d203acdc3189a39746a280751cb5324611182e8991b00ec3d74baf816a2eba645cbaf017202c46284c759c4e38bc09e8d3c92f3135426f897898db22a411d88a089cf3f145d784e71c49304e6098119023e36d2609cd39024a385257fc03d15fe304c62dc57f0f65312e1d5834917b530b65ba8ae698433f7490c891a973301941d74aa99ca615fc7264a8395522e623dfcce11a9e04e472944e5866a1efa26dc4e109ca136c5414c1d983a3b846c582871d2d307660e8d710506355a60ec28505123a3a5b8c28505123a4201ccb7100712f6628d8fd689bb15ec2788bd909ba38ea60dc0d901be35c260bc19b031e38824f8c4df13e1304e5ba8ccc9807352c6a68d2b012232c23d9c7b30232047c6d2448b9f7a2f845fe848b17db34f42bf8d4e8917009c06d8bed0e6a122c011837525d92ff6716857f1ce5122e72e8e5b1b8610e42454bed81b649ec8bb8e1a97cb04a46574bdd9bfa15fc6fc4bdb8aea0d9e1d783ab06ce0caa3d9ce05024a34ca3d8c02717b91ebe2bd87ba8f5b0e7c77547ab8f621eb43d987ab14e61eba1e2c0b507892d9e2bb90a8807300e45b38cc3027234aa3a9c75307892f56696811f1ad12e3e08c8123024a37d2554caa9174204a46b4475381722e3a185cc910afe322a006c0230ce219f41bd9257001a42da002c17d004e00146168d651ad60c2c6b1417d97ca05f2004c0df04b21d4c0118009216e19f40068bd500ee31b25eac02301be28bc61c8bd517b51d4e63587531bb1139e6228e291a7a3ef42738e2a97cb0cec1a18ebc97c338942bf8e3a97bf0084259833f24092f7601580291aa92f6e06f903897b3065c0cf8e1e977f009c5df41a38062068c0294bd7804a32f25eacc45023230b25e9cbd31bae04e46964bd3826604b46b04bcf983a30b40968c38888f111c554cba11965138e5548d131caa04846c9430b86ee49c4517867d09c61bac18541cb8a36072c0e192aa977f009465846cf833e1b3a184c33b0611139e06d8a2e89bb139c27184dd15051f1e01687c682fb3b3419f8eb882af055c0be4b7196ce2dc40938123195d2eee0968d64975f2ebc05780b718d92ebe62280b31c5502a60548baf016602b460d4baf98a2029c66d40a9815e02dc0548c209757373c671812d1aa12e86090812519f12bfe01e8afe878b45741e28cf4973b22dc16b88d29733334469e813b1c5d111e22381211ac11eee3dd88c29227233c26f88c88f6b1ed44894b97847625125c9c19b222208fa5c7c0ab19b52e2e4db82f513612e2619a8f4a96f300cc1a3805296ef009465d4591804e164249fc91b047624fa5bac129024236d2368c12118651b3e1a286ce80eb) (ReplayFast.packedGroup 6 0x10bc8ca849501ae0e5431784150af6409c9af8a2f056a095c123851b057609ec26181b3091600143b7810316d10e9601583e5232a15d45e892b925de03dc80b80650a120eb21c7c613097216fa1b5c0f7202e2e62139d0270aea184c9af8c4b0f82146c3e842478aea184c8aa8c4b0fa2026c28c80190a75053620a814c836715ec5bb9073127e16143ca85c3215a1872044d1bb0aea0ebc602836b0111068616781cb029b215c42886930d2e215207dc35f0aa60e3a03ac3dd25dd00ae004802b00ea498c96e407581ae002401591bb085e12540d983e50af618bc20a80fb029a420403a89e518261b640d082470202043c70842479e3e37bc78d80911a1506ce1f283e70012184c07d8bd9111a09c42d8863d0572193c16740fb81ae002401591bb0af610bc045914325ea03ea0a6c5f524fd03ee3e080fa8057123c01583e7071500ae0a683e507ce15ec2178495082a193c01582790366131c4a641cb8396082e26883a518fe03fc6f541cb8b0622bc37f81498212044461b402b829a193c21683e7092a10bc004857b0056095c7ca8577029218f48d28fa90352072c3c541498af610b47ca83e504e500ae0c0814d0c9e10b406b83e507ce0f7c2bd842f092a105401584f90bea13c4024818b034e1f848d2876722ce1ec492f87af09ce13944b9820b0292091c268c101021e1c8a123c3a51e023c1c2688c7e841722bc37f86c9029e04241cc8dc4805706040a6864f085a035c1f283e7085e125420a84db0c7a2534123857b25c2146428d831f1f9203e43d7820b1f7a00aa26dc14d0c9e0f94217849504e7184c20a8273129905360c083e704f609dc15d80d707ca15ec217849500121054216864f059e1eec2e3863b0c7a053412b8f95204e131c82187bf0f5d0536327857b029a134c27c87c109e2069c8ef85190a360c7c99a822f212a139c1c3857b0f5e111c5bb90732356170422f91c70c4105f646d845f11ad05363f084c709b6139c3d7802b13ca306c654810d1ec500ae272802b02fa2f845f68c75029a2aa23dfc9e50f7d28be81381d103111eee004864f059e0f7c06b857b085e12543098271222a1d9c28e825709e219248da87ab04161eba2c1c7bb0b06043c0888c508b071eec2c181031bd125ce0be87bb021e043463e494d948e139a139c3e7095609cc2634823904a0edc41148af9b7e391c72288011891139e42b88551092212c27388508f7f2dd43df4447888e31d2446c5150a4a0e223e2c851109a21241fc884a8f77399c785810b192d1eae15582ce8edf09647598ea71ace0a144ad4761906608ec41a473d842e3a1a39dcd4f1cee04c46e645858b9a172c4e744e78b8242ca20fcb49166a2cfc5768b3114fe0fdc1438972877b009c1de402b8056009c6a3430b833a1ec433842478046007c185420b9826316c5ea81250232377a004c48f0011056e17e8ae681fb208445b82c111a10026004842d07ce03f47e5873c81fb056c004842d0c262f6c07e863d048e082a1d2c10d020630f207ec009085a056c5ed83a50b0a0cac2bd842f07ce1cec27880d71f36125486b80fd048e080c7d48279083d056e06b83e700123e6c217842d092a184c2bd841517b61cec25c82710c7a091c0ad427184e220da25cc4ad0a4a28ba0adc4b90aea0e5431786490b8e09dc163827b150a161418c832b01fa056c245c57b09e23f14245415b8af613c44f28c131192232c0ad88ce891713942bd84f1115e139c245857f18e91cf69338bda8e77154497046ad83621f1a1d2c3a50d5a1372391c10b187d1bfe2c186e998a604146e446ad8b0a0eac98181a90f8d16766a58e4f025e372226ac6ad0b3d12e61af92cc8493232c26a88c8840f09ec103420b8406100c13941fb81be1672004c42f001107be28a8527041506867038f0f02123d620b0c1ef03f614b2004c57b07ce00242a891ed23be0d3c27c40fb98d63232004c495034200241ef80d707ce184c2bd84f1049203ec8b58203080609cc31e8fa902c200e40509155083f291c00244038a2a149c104427384e620da07dc0650d9a03ec0e38fc90c7a298a07dc0fb0dfe137418f42498af613c424a842d03420f7c06b80090c2618bc20a824900ea2bfc48987ab0db247dc201863f0c7a20dc133827305d245ec88c87ba880718bc24a83df01ae15ec2788009034210b4124807515fe244c1f38403082a060425c8723083e1d8448987c50a4245ec324815f0b8e1dbc464441f81062eea201c57b07161eea124c24900be1bfc0e38fc90c7a1ba2124c20309ba031c0b8831f08050686124916b0af61254124842d0e7a107c06b862f082a01d439d862f092a035c2bd842d083e002412480c30e7a01d40fa841513ca304c91b87ab255e06843b0c0810f7506861f38613010e1f1429083610ec218f40d088368ec3469432444b98972380239ec0c324c9092621682470491160e62486c91c8636fc4008e44849306042bd842d083e12541ef80d707ce002431784150492160c03a8a470e7707e439d4583885a0f7c2c1863d0dd2005492d92af22ce06a40e746e981ee03d418f852514c5160e86b888d0a23005407a42498c9e0e2c288823901ae18bc0268047049225343748075148e07e42c18c130ec220ac4168827104a3f9439e46e983aa223431e916714c6061c04986e9148e07e46168c111586))))) (q (q (q (ReplayFast.packedGroup 6 0x27944f3900513ed2e664fc914d13cd17a62dd85b90bd1291e0d88602825f04bc6878d8d025a37ca097ca47199204bc65e4b7584f2080a5a5cb4b160604bc65f4b698b5a180a5a5c13316052ae634a8ab8960734446fa812d1b1d049e19887f316050476093811d2199049e6fa812719951a5634a8b8f1a6e04ac6984b478be616fa59dc131026e350a34ac11d0232363a02dc05b0d2a4932553c285154d2c8e12d830d00391b4662a86d118452c366888d8f02423942582cf191c8e043464044df89be1432120c2c104812bfe62481071b7d2bde0868e4a95d7170495e4abf81ba038c69f41f583ea322a55ccdcb025e3532418c5af07d51cce399810b021e329a40fc835103e20c2420c5ef0b7d141e027850686730ce479f46cf81c61b3a418c83105be21020ebc1d723c52abe2e09128955315747c98448951b01cc0669291185e043c6184911821a38fa26dca8d09b624441618990951b210c41982bf10ad13a60cc84e8838b071400e482f8b8a1662393c3590e4e45a2415c82b105e135c4164a8599be04e46a64a7f8a3214842ca41ed8ae207b483c4a73968e03fc55f481b915a206c45b4a6b90862154009883894bf00444c389610026277a1bdc09306f60dd455c44898a3a1454244858e94b336bc9958e0e948f04cc09c8d348b3b16745238123023237ca523cd35023a3632522ccc104263572517cda502463c92514ca291c5a02c46294a29816a02bc6374779869e165a1d6c4d705e9093e4c682a312c907b60f683ac849b0934127805284a3094460742dd85ba264230fd00b0c3e1dec80f8f710ef1288e00b80f48297024c17f9221169a2fdc5618b2b02962c1a27fc4ff0c4d0906299824092ef0e741cc8cd892e70f9c59e47258a661c923f0ccd30fc236bc0908d22920315742ad8900929b04d466b493f9d1a084410a8cec900304f409f8cc08fbb1f74400812f02663302400cccf027234ea3eecd131b2604b46fb403d97a6200201dc03d00761f740928be48ff71b243d447f381921fea39dc7f316962c3409b8b3a8d931b241dcc73b0771243e65b8cd48a0743fc281403d81ca00f2484c47d22251c0629b87008ff703643fd48db88f64e02457c65d160921c629a9330905300a44384825805e2aba411c55b22f120066798cb3025e33123f9c7f3023e04ac58c47f3979a047459447c98f92334c09581251b191f86092812919791f265468e708f8b0d2419447b99b3a36d42658d5a80b7016c3dc4283850a0a0c6ac47bfa2163e6c94947bb9eba45fc76e47b18a56057480b45b78b6e16ec13847678ece3d5c65183771e751ebe0068461036507f60fe8af710d2120443b41fd9102222c23a8874836707f40d9479594b21e5423d847714791e56522848114bd161606f80d91aed160e2c285110b06464a272c4e51c051dbe64b857f19491d9e3b38c8f06ea32623b3c37906f63cc2288c5110ece040c0868c408ecf372c0838c548ea7216439ec84d08ee212a36cce711cd20de462a463b9d623c7c2bf8f0c8b0b29ac5a44583969630240818b288a23328c70780ff1ce1140e0ac818904d209f2272cddd0afe3842263c5310a6e246a004c4c70012047c0928d34898f37246a581311ce10e3e1c78dcf1aa204c473c438f89ca046408f8db68397310c73a8ca701fe384a0d9ca29144500160e580050726312a002c1cb1df200141f2849d1f5606ca123c51122cd06ce1f283e7071606cc0e5c3e50b0506ce06b83e5085e001420a857b02a602f43e081b3048e131c85a862b08d2189c289864721e61fcc08381cb03f20e3c40087c8898f10bc002857b02a61f0412383e5036602f421680d707ce060420a863b25c2131c281858504f6347c3e2811102fa35fc09d8f0c8c77054c8aa857b0f82091c0d980bd008e013406b86d90222041c3f991672062061c31d82ab1e464d3c489463ba062035c32390fd21ae148413d90890c7605f2374c3e50939161637485848aa315447a0473b8252049466047239bbe0e74662471796463d1489e46ff815a02e467e46e99646053a36cc57b02a61b640fc80bd1a5236e409d87c88d93354473c813b19c51a4e230845d12ed18ee31d913d1646120c60e8e81121d18ee0a7814d1db2329c74181dd121117d6609873a8b3f02c40598ece8b0b2c8c1bc885a8b07001424e4551873e346a29dc84709cf0edc42444e59a76049470b44db857a0b0449044d58aa24d22135c26b0039086e16f821a89a30d7c7cc41c18382480a261d20d159d12e62ab8208891736e46b6857f1b4d0f161e2875287f30a241438ee6874b364c6ae82831af50e3e68f8e09025a369a0bec17d08c205f422e88f8870f33dc6b3812d1bb90ad61118f90805700ac3f98103036509ce10586e91c89091e6398cad0afe326a0e5c825104620a441383f9105906ce7ad8ed90afe3d9a0d0c1f725e9046e5d5811b199e048469d411b82360464660414d89aa167c39e8eb281134cd4167402b9cda38ca004ce0f023236ba002c02b07be0e9421680050c7a0e3c30985bb04e20f9c1f2800901120e2c327842f232a12540e5814c800b0e94327842f085a00ac2ba80090af6192425c800504e61c5c2fa82cf2349001601583a507ce0f9400480890716193c2179195092a10540d0802b0aea0e9432485b1085a12e4004864f07ce0f94044838b070e) (q (ReplayFast.packedGroup 6 0x12bc24f86590bee479453b838d0d9a02a45608ad10ce603540fb438d83de024c17f85250a2a0e340b385270b760adc26d8b39244a2f0c5ac85ff06221e745ef429b8fee0a6c23792348537127c2fb86590a4e049c2dd82b704f2179404980230a2a12bc8f2829b040a46ec26d83c515a22ecc5e18b8716b217fc2bf84e8853717dc25791e50eca09e40b385e501260bfc25584ad018611bc7df9267010e0a6c21b805506a20cbc1f68c7f158203845a08b491fba21ac5674ac1886e024c2558bf116c22ffc6008adf096621ae1ce886a8bff2ce40708bb6841b0bd446441fd8d4e2082093cb1102ce024c2d9849f0cba194c093827716d248042ff86cd1ff617a42328055086e10ac3c481fd17ea2fa41068ac08bff09dc5b4849f024e17fa358c6b116a606545aa45ff8a2a197404982ff0a4a0e3432981670b5a14742dc84ad08ae0354206927507520cc40fe886710ba21ec1db8bf483ef17fc5764127893e194c32e81670b5a16e40fb827716d2480413d91f5069a2a6459a81270d1a2d4406b41278b72149422b8b110126008c2d6851d095a00fc2068aef24ea40dc1d4868f03fa049a1a6cb27069a2d0a588c09306760cf45f84101970e2c440808b3296a30174204843708552aee55d8b42966b2d443584b2f8126008c8fd8c17033646020b3c42f0b6617a40b384f38b5a124c27941678b7216b48148166964f038c0708b34957f2d2459380ff1581059e24f865300fe12b406b81670d9a10dc197833115231194211c4ad086e0cbc21089ba82cf059c2d68c4d084609dc30144238126059c5b8833d0b7616e42d690b1093e194c06b807f0a4a179428e84ad0bee49d455f83a908461c642d589bd024f2d240938b268d632d4c5c144f38bfa147428a84f302a5059e2178166884307cc46d8ae482cf16cc0b391f51f7e11bc2f4441b94ee2bbc21041678b6631f40b384930bd1059e2d985e918fa194c32c816716d211bc9338437085623520b3cc7d0ca619642f2809305fe12b42fb827908de499c21b88d5065e0ca41f682cb009e2dfc3468277011629dc02a81d518fe32045a18b4d15222cbc20d86b102cd32060708b2102022eda63fcad101260bfc9108023004a2d0c5a68b41159e02b499e402595a2024c0118311004a181c3438bff17e2492c56f48d580fe16ec2dc85ad2162102406b803b066223cc46f88eb201e2352576cb4301ba2bb2210c03f01260bfc910802325da2fc48ac842095df00a40138aee98fb3eac24f4abb9576042c5db4b51832a063c5a84c4da45631345568105161513ce77c859509e507c696e837103e131ee4bb862c8097012c3e44a5381f245b47e44911857a0b0c45f404b94a6244463d4049809601243194af195e22cd406d8aec95e3036406f8af098ef15bc5bb4c75a686131418b4c6b81d603a44c343a586ae4122144c3a5050a0a22633c19f0322065c73e4c5f81fe317a2dbc5b10b6d2bde63688cc8e671ccc57b4c5ba5720612628c3350642433c1e34c4f81da231a5c4c54b0ade094c97c43f99d3a0fe46c947758eea39ba5bbc5972316165237bc34306822e220f6c6f706be45440f64b7196862c8407f8aba95ff1bdc1f4934c948f48dc5a6473586764c6c1e4420b84160042144c2891d291a260e69058891b123434487348987130c599477581fe32723a3c19917bd0fae1e983eb1f9a102a141cb71050635d2225c44b063d1a2e1bb868a84e70ca4205421996ee27da105c5c90ee907de0fb8747148e08620a4c2730416052457f49778aaa154c96e45518aa20e641ce8d14877725dc1dd43838bce4cf219fcc51189e3d5419f8f2e822b0e0c08a4c578afe0f22012d0690ce21074014802519cd31461a08c50957f038455f4c5593062714151895c98a30cec1a18f388843108499e833d1e65313e19e83451e6531369158b389053038c055882898933c541fa8d848d131a249354a11925201cc5084537830214da623d1ab13b90b861708960988b0fc41fb8d8095530f345544be587362f924dec9bd08f6310e23b89ba9873310c622810d020630e2622cddd01fe31ba621cdbb1c5a041c6224c3b98ee310c08681031875310e6de8107188d22d645a8ea4937b4e044de4921887a25a44f989fd1242251c1f7c4d907dd30f625285670d3130de374849e985f0b0c48f401b80360caa29bd053065d0e0629b81bb01da2f6422e835700e60e02616c2bd25bd307611d893a8a8f151c32d8626983711c4544c65910e100360068a88872310bc855416d9f0643240b68390982711848874923a1de248a607cfbb0659300e2328871885e125a380cf091e0a0fcc6be461f88be187a326c10d10e10e462ab83908c3b4ba4898450f8c9a413a221c3f307e2366a1f7c5a925d21c0213fd31904fe0fba153c61d0ef6407c076845f088a110c28785a7054d2ff6333878522552fbe1ac8fdf01cd0c361eb830c97db11b48634be5815a4a748ad4be19e2e36241f98f2097b30f349c245e98b5a17a25eac66b20892f4e2e083cd0e89176e2ed826120d52f367338e0301fe325a239c45d02e503ee23980fa95ef321457b8f1c977f41343c3809e97773b946c782871d35085e10a82171d11148628c85210b1d2ebe295935e851b11b41464ab99b7e04c46a0469595721a547284bab9676370409e8d2a8d97024c17f86ca93cb) (ReplayFast.packedGroup 6 0x9422780a901260bcc39a830716ca1e541cc84d718a10406054809309560dd402e8a21144e1c340f286eb07622faa014c07d004a024c17f888d00a202a4011851d0a4a16e42558515251613c41a78595024e15ec32a92530c6601fc0c581a7089e04045a08b4916620cec1ba805d00521c34372867115e206341d48b3f05e60e6493684771409040602884ad018e02a4028834f0c66069c0c5851d095613c428a928b0b2a195403f92530af6049c03e80930046149417a83a90bf21094080837500ba1c343758671060a037c1798b9a820314942dc8025089e02564de8bf480fb009402884ad168a0c4403e849d012a031e2128508812b009460385251816024c5f9833b0a3a14545f383a905e60e64063857b0caa164c1e38c5100fe1c3438484cb0dca418c5bd926d23a618a4242820f012a2b82063c02517e60e6460580c701521094002865e818f024c17980a9095627dc62884d7149901f6049802517e60cec18880a9004614742558515251613c41a78595171a15ec32a92530c6601fc5cf818b034e301c06f8b7b005228d4243851e80bb0dd41e440518b6600942f44031981a0096028849100a20094249840f015201240198031005e0cc412e40518a3a0094016852500660ecc2dc85ad082602a4024802f095601442478331102e2044409880b09ae056a028c3e5093d00fe26b850c804b0f9423880d5007e0094249805100fa1b34232805d095a16e42d6840d086e0cbc198851d0c8601fc05485270b7612ac28a829905660b4477c84210b2a0ccc51e8a3714760a3c52d407d804a124c01f80510a4e16ec15b829900a2017677c840280a33be41e2403f9f56009606a805d0d96014404982ff0b5a16e425584ad03ee127c206807d02021b3421b832f0662009442e886710f229440f9830115be2b740f38ae4804b127c25685b90b5a1034028805d00fa04043668437065e0cc40fb803f16222aec0a88025237a106c0f085d918ce052a012c4ad0b7216b420686cd086e0cbc04982ff06a22aec198920f095e007402a81f7007e2c4401184ab004a07843cf8fc306161b3c20f8687033d009636680c7095e12b400e80551622024c17f84ab04f2014c6108fa7031600920a8c6cd015212ac2788655152201fa080c1f70a4e16ec15b84db053501f62dc85ad081a07dc01f8b110152024c01185270956145425784ad080607bc916827916d62bbc0c886630ce2418c351807d0d9a007421b8055065e0cc420f8151033e2aec1c181e080fb12ac0548403245a149c28a84af16d60644577803f189a0e3202ec05108b202a48fa849f03821a34237805d00fa2e44412407d8d1a017421b85bb095612bc17d827d00fa05d4026808a80fb16ec13e815f075a16ec13e817100fa07541a68127086e1a3402a8b1101260bfc25784ad020210241a8869f065e0fb40c28ad1165e00942614409815212ac278842b0caa235217dc5ad0b72149c28a84ad04f20814045804f0652102406b41c1893e47d402880a90a4e12ac28a84af007e070417d922d08362dac0c8846f09e5106e0548b9085f701448fa849f038211642938515040a057c17d83ad815212ac4288857109e0eb442a42fba3ea16ec2dc85ad216202a428e84ab0a2a0bec2c989e5148d0bee2dc85ad081a02a428e8525095612b427892750caa0ea4198807f22d6108a0e0c5b90b5a10342dd90b10a4e0adc25691bb038210dc19783311146209c47588bb122203b458b429989b62f1a028c0d500a1067e5fb8c1124962b9a0a5c09300460bfc3038029033e47a2028c49f0b7216b420681f700a22c4405484ab095e12b40a586cd04ee007421b8055065e0cc414c922d0bb2107c0c88024853312bc256814b003a015405485ad0a3a149c28a82990b26197c32482070f550a6625685b90b5a10343668437065e0cc4907827703ee00fc5888093004609ec3588607153200945a1414b83ee2c4405484ab053248b413b85d915de06440a5907105f6106c2bd803f0152024c0118527095620ac27483950a3e1ecc5a044e99f220ad41258088883707dc01f8093004601143888b71157e181c928875e85f712ac054922d0bb206444f2814a853307dc58880930a3a145413b82990b260bec5a68bf716562b0c2fa937e85f702a425589e4853316e42d6840d03ee00fc0498023095a09ec93a86b1241e0cc433186070b562d0c57e87f3164101468fa805108de0682028c0d504f609dc358812709e613a48b583730b7216b420681f70d62049c5888093004614742dd85b3095a0e54849927505f601449038aef0836198c97682990b562d0457d8bf122b21fca274c5b90b5a103425684e889e716e42d6840d03ee2c440498023095a499c21b803b065e483c198860711be07cc56f44e9807610dc197833111890f1613b83338152147425585150b2a13c43718ba513ed067e54d8b7c83270dd45fc40a9885e1fdc27980a8832306440cf819316d906465d1819116f901f620181711f7e014c03e8ffa85eb024c199833b17c5059e0028852815310bc054412786222d0405c8b32815316b4054860116d2049c0b3865909a616ec13e815f09561fdc22c885705ea213a1c6c093004619b47d78fcf16822c2c8c38aac85372ce458b8af50232024c17f8b39244a2acc33d8b168153049c13c829b1622059c2f280930046))) (q (ReplayFast.packedGroup 6 0xb0c15d8267071a009430b90e125de0dc48b682b305e2289436e852f1232403448a438d857615c40c890e08667009416082bb0666263c2a581c70c2e3f2497e80f7158a01aa1c0c465070205e4089838d1fc2116446888c1119e231c30f853f22560d5c2e088c30f0615c40c888cb094a158c80a874105a206d499a881a871b234c1c0c46506f605e422c838113c227f44db847f01d60d5c2e48f8f20910e061c089af136a0dae23f836a870344ac3bd901f1ee23ff44ed8fc720250dee0bc801086d717242e08f7b1ff90d4686b8ac50d690d3624389ba866730bc4fe420791420b0c46841c38a96070c12582071fd10cc653a847915010cbe479847711f10c460fb8b12860f0aec8a341e7937a23a20c8d2b906d505e6089865d093d05ce34b83f10615044e232811302e629ec44d8a2b06ae05e454f843d093d05e648180eb08b211fc8934173822611940b989dc82ef0e144b2417382e6044c0bb88cd13ee0a6c0bc847913a105e64e8907d136505de0b98190822705cc089885708ca21340c888551042211c22c829b0b824de43bd901f0dda212a089c17308ca079c4f081e711a2064418381e708b226dc14d896901d6275436387290e261cac2e683cd08f2033453383fd082e10644f987390e9a27542e685350fde1fb4252855b09b22a1c89885a911661a640bc858102ee08e405c894723f615d40da822f02260b9c4c8430793fa079e0f3819108ca277c232829b1396258422c89db04ff17049bc87810e6e18242ad84d904fe17b20f3c459060e127c32f829b03ce23040f383570b824de43bd901f0f061d344628bd905ee22dc0729027115a22a42d488ca83cf0a6c0f3430b8b9607ca0f3c5c126f21dec80f80eb0d8e26b42e093790ef6407c07586c706ae4bec22285a1079e273c2e093790f021cdc3c1874d0d2e208c0f9931901c6079a183c459093e197c46783070537178414d430781d626d4183847913a50c1e1ab90f9088a199c3c2809f058627a4877891e860b1b042c0430188fe1c9217ec0f905fa268c4ff8e0885fb28741db8a4885f703ac85d909c82e705cc42982f507c20bec232845912ca27ec2ea89dd05fa240c515825d05c603ac1d242fd85fa11dc23f88ee85fb23345fd89b282e70f840b982fb8c26445c15e87d682e705cc17ac5df05370354811419f98d62ca20b9c46508b205cc2328459033e2c4c14d855d118a231c179c47311810a6e47a88fb120a237488382f2833f067c0fb89e308f20a6c53a419f85ea0bec4f0855d1f8e18dc3c68665033e436c16189d921de246217dc55d01d64dc439289d485eb280414dc29b05e7027c86d82c3124627b215ec02504de2d1a154c02514c505e60bc84ce85371dec80f88d313ae278c37689b882e721642ae884d108e05cc42542998532220423c888a853311fc242887684bb11fc53041f788fe12144e541f38ab64dd201ccfa90f1600e20f7c369266507863c6866521b6213a0e0d08d108506ce42584811091069e160898c833f027c3bd8f710ab244944af4193983a245a08fcab9023e049469741918cbe127a04ac695012a2eac5c78d30831b172443e413382562eaa08ec18d023a04dc095813f198504760c6811d1b9604cc66f418d831a06444a68dc08323047c0948cc6831b0474728415b90420b8c41c4151890e1214433414b81ae00ea018c33b0061049e1a18c56824711dc5544113857a0e02080cf6d181d031e0728b4a801f0364007405186f20142054c46f077d025608f8b3a81270984154407f88b63fbc816859b06ae1684089844080fb099c3f3400f8246003a02ec5d70e29014605983c2809302b45454029866e1642012c025005100c61bb80b324e2417c1e44025804a024c17f888c805300c401480930a3a145402884950092163c0c9807c8063014401484950061012605484ab09e200a424a834f091100a6014802501260bfc446805d009201fc7df837a80ff02a425588050ffe135c3fe4049805a00cc58d802501260bfc44680a900922fdc573837505fa1fe202ec029005a00cc58d802f004a16b42dc8c0708021544209880a805300a40128547015212ac028807f13ca02a425584f101260bfc012888d0a3a149452a8b4d17ee02541ca83a9031a017204ac4ad0f8a024c1ba80a9095613c46088beb073226aa03fc02501260bfc44680a90956151c27885150c5a2fcc6038c0b00fe0ddc55e926715c210dc1ce809504f62d8a04ac0a90956292c52784d9149901f6054807f1ed500a602884ad018e00a202ec09305fe48845fb8c11160e0dd42944029805201f4012809305fe2234054851d0a4a12ac02e8b4d16822cfc1ba83a916920e645048a0709ae283203fc0a9095606cc51081e5144d0176014807d004a024c028851d0a4a16e428a8311093a113c1d48425085a04042bd86550b262adc126807f23a601741ba809480bb149428e83a901260bfc9108025111a12ac02e8bf702962d7a02ec09300ba1c343758305024e0bcc5f54101862202a4049810106f60dd48fa8bf7163e040c44b41018a4a14741d485b9004a113c04982ff2442223405484ab02022fdc5fa81b31426282c23a8a18820302a404984ab020206cc5f58c1105e649643858304829712cc54a8a1e824f01fc29285b9004a113c04982ff0956049c5f48b5d134e285a093c5250b72) (q (ReplayFast.packedGroup 6 0x155656c884686574bac19545538ad643122a3c181230a17f22a1c6ed08b62ff229dc0cd09d101be1ff827080c30184037452d84ae002a08ccd850232391a293c0d500750dde1ce8d0c86970d048c742e18682038c33740d387e6034a00dc34b003642f203bc2e113c5002e00580d51ad9002e767852d1da60d041bb8cfd00ee38cc293849d022600cc76383f5001616d2296c0770dd10dde01680770a12127203bcecf06ee378c064807709223b74769813107e60d042da40779db20ddc6f180c91d9e3b74098843900ee3eac63943778a5a0ddc2fd8ebe8a5b0ddc1f48ebe86ef3b747678377067614a467e86ff02760e74930437786e60ddc9398c728a5301943df80f680ef167c083805906f219e403b452781aa35b40928edc8a4b14946828ef307363bc2292c5251a020e646814525873a1eb228ec51d1ae513a64fa8cbe898715cc1268594893f26b423c88dc88cf1974233858884630bc4562823088cf177c32e8275154a0f4c15e41618a920d7c2b8907900c205848f143918cba0e42213c42708cd0fee5ce82e305aa264a1c4c57521823e1a1a6c4d912e90bf6837800505190a962148004851b044c24d41cb8c3a16a20e4c5c108c2438a0d0c02f1fa9064629a930c82cf17042e4935482371724081c4df23e5028e089849880d3436403480a28117442c2328246805711c4081862b059211c408186270a3242240b3842508e2040c31385550c56417483f82350c2210bc07c81910826068404591430a0e035c015811b11b223dc22e84c31c2506460b3842501f211c4081862720ba41fc11a842f0322072c77c8153017a141c8d3828d12e60722146c0050f7613a417e41c99426286446c84c3095506460b380f908e2040c31582bb20ba41fc11a842f082a25cc4d788c10c5e03ac0e48191132d072631782a5117226544cd899908fe2e9a0c8c2a51c2611745164167846a10940b384710206189c28c907f046a10bc2128415063e21643a9885310aa2e9c4274103884a193c081823508e210540c880e524be214c42c8821109621342ae83cd07f620e20c8c1030c9e08d4238842f084a10540e48190843f063444085cd113d0726081864f092a08d4238842f084a43ec1ea8451051a3e6c06b8371043e4b7415588531042211c29d834d145e1b620c8c84d10a6215442c884b0ea6048c5d3835306ae213c84b88468207193c21780110c9e1254238842502061494238814a82071094081849f084a040c32786d30621052e844851907aa06442284103885e233c0a58103092a08d42388415119a2304463855d174e4dcc8448f9b11921e4428c835311861bf439c83b71eae19347344191a1d6091a0a5c1030c9e12542388425039243ec0f3814b118d040e327852911a610942168471046a125432785290a5a064429385530866072427483e707123f041a9858306e6040c466452791a61f6c460847708e611742ae84c31c1d040e24a855d024642e40818f7519be399472b8be4832310cc23880f90a4e1094238864f0a5210b42198bd125de03e450190eb0a26154c18b819109d21d9c460452d8a52109446245298866193c24a8471084a1496188814b8c221494209814b01f2149e4bb90ea8a4b144407c92ef17a24ae406b82c9003a2c1403287e10a3f044408792fe8393184421280fb082602ee237835f01760ebc8d38fbb1ee64bca0e2c1c9038914761fa83f31de114562e091c886230c44589450d9dfa38f40928d7a8a130f9408944f7834a4b9a279c77918ed0d360d98858826711e42418a42812b1a54099809483db0d340f644e991d2236c62144098a96102226ac4f70b1d0c9680b83250039132e4c7898d13162604265882280d301a4201411388e2044a244c56f09124d82265c983076e2632261c0eb0b4912ce3808c45189112be1e99346895b03344b444ab88f2385a1a6c4850699127e24088c483db275c24189c881db03ac07688be804b00940f64489804a2e22222c025168d075e01281d6888300944204161804a058221ec0250be109c60128270886f009426a442b804a1cc20dcc0250371108e01286a48843009450a441f804a20da121c0250485106e012901080d700940354419804a4ab2030c02500c110160128404882f00948e84413804a464a207c0250fa11036012876a881300947dc4403804a14b2200c0250b7d0fbe2998924879f03ac84e43c7a07a20ca089c46f02250f164e08915138625744e283ef12710f0e18e8908877f26fc56d891487672b6c10342a785820a9a180c36b13ee03ac18043b1905a11fc44143ad8b92175441e411387d2044a13fc8df04fe22c2170c2e112790cc6039854286230c444f1847913ad097612e8330874b05ec6ae405d8b4e01720bcccff19ca0a1c65c411382f2044c1c6c655093d0e06635837b989e22da1a8c56902b63faa0bcc46502f2215c089849f0cba05e41a8837a86e3215442182a310710d4622c885506a2208423f884c86a3211c29f815b155d0cce0ad863485bb18e42e8886c82f311940bc41f18a960d420bcc02507020aec089817901fa081c30b919125fa435c2a581c71f464bbc1788ac50cd207c40e14179870205e408983330576116450089e113fa26dc2e4847f01d60d5c22286670f2644844a3904905a24b6416e433388b20b04199801106e20dac4c3437188b2) (ReplayFast.packedGroup 6 0x63e5d8834101aa2bcc2da80e181aa0fbc579405781aa2bcc02b80e11761043625384a507ea0c8a070c0b7068203545798041177a0fcc07040439762010c25384a30611015e0928bbc808710fc1a48b370086008c37880d515e6009c020804500ae063c5c2405781aa2bcc01380410de2008c022818b080a2ed433b8bb100ae2b4c3e3834f178214140cc8b6f16ae08840ac4057880a2ed41a48b370dd619f437386f3004606545d681a301862ac402b927107ca04345dc4195894e12941cd8320831f063c0ca8b6f1f522d5a257c41d07df0fcc5de4349887e0fba0d1c6f10dde035457980270082128c1a4911b0316011405c8b85034606a45b7877f16ad10fe19d8bb087df0fbc202cbbd0cee1c6c06a8af300820fcc20e40e1883a41a48f34043816e2ec2020c041166e036457980e1176a010c25384a50946035c8b983ed07ce2eb49218ba8808301045ca80db01aa2bca020c0431546129c25280410dea10fc57980d707da09bc1918405175910fe06e83ef976a12545e2404180821aac1f7440d87ce2ea21f7c4a9094609e40b28b5687432c0c1d08135026232e21d0ccc7027634c21b9c5df07a60aa21a8c76110a506ce0d9885506e6212427388510b9214d426c89250eba3dc41a8437383e62162166c487090622020d9c1f310b206cc273884906aa0b341d08373201e21321b9c46506e50e861e985df074211ec2a688888743157c1f787910e0a0e8418c878887df20fc31841b3859a06cc42b84e710920fbc2e383550abe40b43c887050742165442543ef9096403c2178ff922461e4439c83ef09a6180c441826f08190dce1ea85df04370db47d841f383e60a9442485dd0ca6125c08990912282035438b82cb0a8d017610d80cd09060c7402e41f3859a21244288373113a172c0f98319063a21fc21284ae86e7139c424885110aa0dcc41185cb03e60c742aa843f109507ce29a84d903e64ba4986454d86da0c7a27fc64f24910b362388c1b10920d542738855059a153432784ff10a21d2c425454d9092306c166854d08d221322a6c4751096193c27f42cd90b20b342438820859b215442c82cd0f221ce453e884f0a9a43ac1b84087863e021c8854599986a309c0908c58883715d420d407da03a01f22cac849063a2142265c0a31f560e2a1c4c4791fed02ee05d81e6830344cc0d787da822f03ac86840ed81da0dcc32786530caa0a6c4c78991130a210c2e08461116e045c4c38f9b099503b62bb908f01da2644238818083df135c26c89a4830316541f688b712ae210c06680d708d203e44c38c6b08ba34d2076c98f0c3206040768983071213540f7809702a506062ca8599072a0fb44c5831d1ea20cb40c0918522ae3e2a2ccc595090622da076c59501da268407c859881db16544c385a701f203b22d3c9870b2a170408b88b68b330fb445b89571086035c23c80cd01d634da076c3ed12b2211445f80cd01da11e406b8d368b2b421c4c2458f81d6117c3634583884a3e6c232857381aa0faa079c0f30039149e2c185268a77277423f88cc8a13192c31541f18ade07c2235cc470a59073e1a083451e8506be249848f014500d60e392fd1f5a073c8ee80c3035e00d489f842d08d5140e30a84ed87ba497c84483d5080201b400a41f1a5fa184c2a5802d00d607c407b426b88ca125a00ac01504d505b600a816c85fb005417e40a3802a028a261c01509850a3600a828c838b00540e24325802a0c920f8c01503e1135600a85088227005408944c1802a2c8a126c0150499094600a8250889700543d84431802a13b2215c015147d01f600a807c86db00541b64403802a16f21ecc015271d0eae00a92ce86cb00549684361802a491212dc0150ef9068600a919882c3005486a414b802a10c2043c015200d014e00a8364808f005412d4035802a014a00ec015003900b632a802d058e15bc2a485950b1e06c439f80c520620952017c6130bc2105a016c02d0ade3f6a016c65104ce428c2b78549005a4bf415b852b172209f40d4825523b613042c7402da0360054309856f0a920ac4201836100d6099c8518503005a4b24215402d802a15245c8827d0352007412a816f009e1352012c161004900563d48015005a00bc2b9803b093211945e84033986604b46114015806643ec0238015005a00bc07b8153007500ce2b9802d005e00ec5e88f9b002a00bc016803b01ea0a7c5e8844b006600d41ec8005102a203421a853b0f9d00d6023802f005a00ec5e883ab002a021c1f283e7029606842d380350ecd0eae017802d075616b43cd802f005a10bc40283ab00762f4400a80f50896200c3f083df0552052c0d08f9b0b8e201c4d680050ff214cc2e084831012157c2cc810f11fd0eae019802d092a0eac38b87f88b4f00b401983ab0f36207440785a588c21542226c1391a6d112e2b985a517a2112c22c90890b4a11340d085a70cba3e72225c7a90b4a00b4017844b0fc116b624786c88b4f169400a80f50552169c2f145a9824a335a2d3c02d005e19542b987fa8b4b00b4017803b0f5116867b0911d1ea1167e2e993588b37084c0054591819a29122c0c1b7187905e604782df02f10afe15f8ec2834310940d04573808e054a135c26b01e915462a8914e857f33e41cd8eca8543359c76a83f31da106ee0dd82bf177e0a822acc2190a59)))) (q (q (ReplayFast.packedGroup 6 0x4d9c0ee81af040646fc26e84b904ce0adc03a902102b2075400b84951ede4bac93e83af09f60c5c14e832907b60034410808300a306cc423400d822a0cfc0aa8051001a1ebc22f8461063e2862028c20d1e3e3c3c6c38c8300a2342a106c11118f232846388c63105230920aac551041a271a057c15509663b7c78980af1e3508364ae89bf138227141898938840b08142a888e511c2239c13f88e2840b0c7c0be401784ce185c00b41e58fc2147c48741dd8402467a0ebc20d11a1065620083df0c0502ae9ae90e4814f4784511405784ba0cbc4824027804e073c6c14027857602646188ef90a52015c01380ab16ea35d202bc09918623be46b3820f00ae029c87f8d58815714a412382671b5e3be46b380991862077c58080ab004e0b9c6ba927d053a10bc1658497032a0f5421e40ab9df2359c15d80991862077c7b780271aea09e41018906804f3be46b3819b197a02ac0ef823f004e368a053ccbd042a36340e780a71b05073e1558246814f35d465e80a700ae35646d1820f03360aec0ef8027048a15fc3ea8db0804f1afc7e786c3003e32f4013868505c236541f38da8838b26b4242847711ad009e0138bd6835319741468ef90cba09d40d4822b057a06e61f08496835319742f985968347197422c8870832f155442b4195832a065c23f84851251065e49684791255065645388a508ee228a0c9c2670831063e87d884c82e314f44174083907621bc43d888f09e2033444a81e51b3d02062e983cd1b661dec31084fd0a0242e2023c30d038a155c8698205041205c40408083008e0f62012c5490049062e4638961019a272a0b4c0110aba260496f895a82cb00ac24b415784ae0d44005415582aa02ac634415599e202c460f41279d363ad41098d10821b183c2ed40ff83262742078c0cb0a390366309848881a7162c0eb406b87022d6a030c06b00c1034622f836a819f02e409340c987be0aa205fc337039d02ee2d79114816f193c49040af81c60e0a048c60d17dd01be14483f880b70a0c08640218856125a00dc5570c26301420981af2601000e00184131812000c209801b17962c9409b86150c2e0dea00dc0030d42104a00bc41f0145003e21283ea80070e4c0378003029209dc6f2827b1ba2065c6e48b2501aa34d461f8e030042016c7058271001e377405f82210136005c067400f832e02bc06c8027003e077491f800f066a0d0c6f98dff1c2208a41ff801a8043000c701806f029209dc6f2827b1ba2065c61f8dc9015e035469a80d9004e007c1428df30452024400b8155013602fc61c81dd00421d6470586ab07ce1f2c6fd40918006380c6e48c3f003e033c85e8c391c2213940ee83430d7501be001814904ee379413d8dd1187e372406a8d3501b2009c6e9828700de382c701809106760f9c6fd4091832e02bc175406f9a6a374c143819700b730fc6e48d3501b2009c00f8e031c1e002405b80d280430364013834100b6181a001c393029209dc1c98c3b14e6052404881650a32035405d80c901b601bc15a8c391452066c5e6816900420f7c138845501c20fb41ff8511001203fc1cc80d1066a000c34740e183ce1442010ca7302d2066c15a8a2901aa02ec013877504f6038401082e10d6603c4178406f872629cc0b285190a2605240ab849900de0ea20abc39302ae114c188851082af0e4c539814902d2024207fce6301fe3252078c20f0452055c0784165872629cc0a4809102ca05a624c849d0c7a09c20b2c0910726059461d80d50176036c06481490a22002424c83df08a2079c1f680d105e21a44107822904f61acc078815701c10596048839314e6052424c827102ca16dc17682f104f608a422581b882cb18f424e40b786821a3c2d59037069602dc629410d821a3a62048c393012104361418d8d050e3b8a048c14904ee30ec13d80e1032e03542ce80bb0122321c07f83931c9d03c662f8e2281c3387407f8c5c817730c407f8d4a80f301e4618409181920a1406d8295154d01e60828d8280b70fcc7074057841e084c7b78cbc80833c4461b80790922038468680ad00ae37c406a8d89025a01e40208f1d1e4210e4048839d0c5e016c1ef8451017618ac0be40e180f230dc2488f1d1e42015c6f8843901aa362409880c917920f9c781833b06ea03c40838413190901e678b834101aa362403c805780ae125c61b8099190a3c8402b8f1d01aa36241f38f03067601442948d0c81330304932405781aa362461b83e51e2e03741f48f030a5211bc7908be11a1a49cc0708c84808330dc06a8d8907da015c78184251e2e037404c8041190a3c4405985290d160ddc79040e1814e0e74345409980ae3c0c2128f17067a03546c480799be21f7c790405787ce0fa424b4043884a035a020c0c1013100060008bb500861032000cbb100ae2cdc00080e100862ea402083e91771010620a810d0682010403c841c821b010c5d480d515e62a8c010801f16ae2ac41f480c108262b4c0968b1524e6017c3a883d902d21302000c04317520fa402b8b3717620d0406a8af300822ee40c78001095e01e61a0804317520354579802700821c6438d871f0de63f3c37c810d175a0d1c0b2836116f22ac405280c5017a0de481b8b8515a60f2411e807882cb1c84357871101aa2bcc01380410952128c0c5804502ca02e45ab81a91709) (q (ReplayFast.packedGroup 6 0x234c01788cd042a02a4461802f119a03644638651119e17041878655118a11d418d88cb11820c742a4846f02023d42054c073005e233417c8655071a406c975927d032a080c63b4073805e233406c88c7082a10b411a8425085e234446288cf0b9a170405488d30caa055403988c10a7e0c6c28a88c31196134c11284d7119102a601788cd046a234421788cf0b82109446280d901ce231a048c207104101ce01788cd0ade03644638fdb205e094412686ad036222844548255180a15040db80c3118602a42b688c909460242017c02f0056234406c88c70f46234401780d9118e109421788c5000a233c86e88d2805f0364463807311a203ec462802f11a61574563878d20120594461817386c620820b2c02f11a601cc46880d9118e03ec188807f1182231484c88c90b8a039e1b78820805f039c3ae802f119e445c17c865309a6230c0c890ab1181039e03980e702ab036446387a311a1039e7b8901f005e233c06c88c701f623149b780e711a60be446140fb805e0bd4467402f80e605543c087370f061ce43a688d10b8214cc06c88c70f4e1e9401788b71042117c15388cb0b9613642ad84cf22624c6434b8173060900be0b2846f00e6234406c88c71042117c0aa877b01f617042998267005e23143de88c3180a028c294800282cb01cc46880d9118e208422f81550ef603ec80f87830d6e23041ab8267005e231417b80e5204e4bf445488a1040e466a0aac8d10b8214cc06c88c70f46186a07dc8d301b23dc438793730622232c185831901aa102a039c471151201cc23881650c9e206a039c18101b24bbc0728821118e44fc0aa820d2186230422e84ff11a603ec4628471037e42fc94c88a1122646c40398ca481f7157406c88c708e6048c460835901f6230a0aac0d901f2208430881550842231410d85dd1202234c16481a08437184421088c501b245b407c80e51042231c20083e1041a430c159850911820b44469845d0b3d083606c82c901f1068606c88c721860bca0aac5b104de196430040d982aa11941ea80d90bc2086a06cc15508d2234406c88cd08ca465446183d5207e230400280a30f7e431c28b85a5104103660aa850f11a211948ca88c307aa0f7487d908908a214641a98583118a195480d826b119622b421684a50aca083445482e905220aac3a480d90eaa228412881a0841b195428c84c281fb0aa407e415588ca08840aa820d1f36230c46688d301aa458c46284811ff21e4438288cb063a2be43b684d3049242044604155841a233411488d10a66234c467865f0b92010441080fd040e099c1d986b902a9088615d820d119a08a446885331f36230c469855d047a233c94484810442231211ec2bb041a233411488d11f36230c469882101aa458c4628ff90f1a199404f90fb08c22302114c22910363e6c46188d3041a23342ae8229119e43ec46083b700562fb417f858d03d62322114c46d151108361068215846a2342106c20d1f36085446785c111a6230c11188c50f6e1af2111c46504430354007421588ca3e6c46188d30c2a10bc8638215084203544628517115a232c18e81a30352366c7778287050a2ad210ac5b10cba06a4552421385d2191a106d0fb118108262498c3484070bbc8a4921d0446152c12142018af2018419241fb93fa11844da41f9825a349a0eec3a1027a04fc09b8cae83af04fc09e8cbc838b0fac0f341b9872a0ca42a841ad98de3274652876f245106ae664813b1a6900a66ba8eef00523bda0cad06f17b5057e238816482b33ca409d8d0e828341cc22f8c4681bf013427b40b5a5fa005e04c800d801a10bc00b400d814602d40e3820304da0acc0a980bd001a0804101816b05e247949be40b58146071c05a81af002e0034101815f0972486c26e8201237e185c97e826701aa14a49758075059642241d7831703ce20c43b3819509a6211c4d789b708be2e2a05ac017038e080c9b391bf0c0a06b497584f4810725a450088d113aa15740a04017801a071c04185b10566005c16885c70b5e0824297820302be4d9c25c921b09ba46fc14f865f0016055405a815902a6035405e8507035627dc4fc89b313ce27ec06f88530b86304a0d5c65f09161eec09d89e51a5105660aa865f053e39e406f80111cf23fb423f815909aa113a0acc9df09be276206fc9fb086a14ea05ac65f0082066c14f81d5016a037c0ac89f90fc626cc4f387e51f66091418186bf173219d423082c482b3071c2d882b305a2171c0ac8fed002105663c6866502b227ac4d889e90b82283c42741598f221d0c26f87eb13fa1fa40fd84e125a5055646988c9119a040c4674017802e071c04185b105660b4400693672436137410091bf01aa197c0058d7b02aa143400888c9119a296c46741559dfa054c05e8507075e3bd46838eff073a04ec2bf88e28157071424f8a1c810700340e393672436185c13382a9083e197c0dc403783f248244fb400d8406057c0e393672436137410091bf015600342d885af0bba178431e82b701ae020c00b90211ede13c40aa849708b20ebc4f280370f76122c0eb813b1a5100de4fb89d1138600dc4664155800a312c248844f13ca27444e188cd13ba1c1c4f74083838e4d9c00685dd237e13c410080ab0bc218f44f2828d07ca00144488852802f06ac14e400d81aa0804321921b038e) (ReplayFast.packedGroup 6 0x277c012806784c211f416a80668037194c014898f0c9e27f44b38f9b0152277c16a80ef0112426400d89e90eb6247a044c6530c9e27f432a80a90052263c7cd89df01de259c16a857504c227dc0d789b508b606ec48f808908f20a6c4e9408993be116c30990f91c1e10dc4f440859ede101a033d10110a900e638384d3210207ba01bc359063a11d426691d4805300dc01480d50072013e04a80248093001405140398052035401b8655035e193c329803920aa44ec920857520aa03946028049039a0222024d0d704ae012454180248093053c10c40398052435c06a803700ce028401c865504ae06bc3298025016e1f84024846121f6037a01cc03700ce028401481af07ba03cc8f0825b21e2435c14f86550ca615dc11b8155017600e40bf9351022a021481f825f0a3212640278c75013902860d7802921e20a7c32a90a122d602ec24c903f07ce027600284350ece26ca033c02900ce42848219095039a15dc117804d18b5019e0148067039a15dc044c23702aa4ae42d14067806e035401490d70caa06bc32781410049016e06c8126806f03540148655035e193c329803725d649f486b8ef90a5205f45b383c50ca6193c0d786550052027424a8037051e01d497590d71df214a40be927d16ce061c02d8329081613e405080af12ca019c11d890c80cf19544b280290ca6193c0d7809d24fa01d49758ef90a522d9c0c3817d0652099c27c828f097a0afc044897904fa258c1568f8302ba03cc03340af851e05e401240a1881624bc454893b1282120c06687b8811319544b280290ca6193c0d7927d00ea4bac86b8ef90a522d9c0c3817d06524a3427c84bd057e25e44b1816f01e606d4033c54f069a136423e847511d9016e0dc814d00b624c201ec0c707421134665403780ce028481381d10312100c975927d1df213e486b91090112146c291852b03a619248b885e1231a0cb413d8f7d006e081409781b1007902760148655035e194c04e826701aa03c403382b924fa148c14e80ae81e3027406a8029092a06bc329927d1df203c42948b6681e33dbc03a92eb24fa05f4194829d030e102c292816101e2252a057c403204e18bc324935f0bc2071c05740a18aea2ebc1d74067a04e02f4050809b0aea019c9af417da4822f6a0b0c329081603c42928a3912e22cb446f41558aee3f9a0a7d07301fe311c5e987b4823b109405140f181e235cc6bb83f11add045608a8f95211613e208ac34f0145037e3da8447004902760128029029e045414f8655035e194c309815500ca035404e811d01ee43c482a9095014a1f0424c800507ce10d477487671c72001c2c28e7f0e8e3bea04ec06517224554857809d039a15dc11790552572037c0c24155805219540d7864f0ca6035486b87e1196a055412b844720e60584024846121f61ed20b0d0d7028105560e68577172208ca0a0c2570f920504223414f805204540d7814f0a4614ac9a8916c829f09ec7e4411d8826035465a40398052435c32a81cd0aee00e201bc83506a200dc25e41158052442413382b91c6e435c32a81af022a047486c924101ae025208ac2671c6e095c309862f10422bdc61c841304ee22d2064c131026a32f2057c257116a311c57b80ff08f2379c048cd05025a35da024c25706a22a0a014c029014618f4064402981aa18f4154826705ce06548a0865324fa0a7497584950caa06bc32786130a06105c1eb832702aa0aac95c8751032641940a9838b09f2045477c80a5033a064407384b10052153c0d8814f04b214942c38ac9135a179c0488483250900a615583bd0aa2009c0578029035a058467b8ec11da23b2412c804882c3077c1df4155a5d618f415483d704ce184c20b832702c2140c06a82e7228249f431792fd056e095c15d8fab02aa15440d09073188e03fc0be87b50a8631b4471417d87c60e2a0aac50302aa05060a0835082ab0f5c3098417064e140c0aa81b5032e05f40ff8bcf020e1c8a0dac38b062a13ec4f2858682ab0f8c0da414f829e0554439845b10b506d61c58259029e216a0cad2eb05ce18f431f861304ce0aa420b83d7032a0d9a0d8c35115961ed20d0cc6f19ee0e1c76a82a1091906563098417017a2f7404d419184ce0b1c20f80b5014506063d98da5145e04843128d1c82cb22f4047899c816302c40ef8b9282ab217c0d9888480c315e40304101843a102a07ed13f03c903ee25689d481cf05d496540d9842e33ac1088cf880e70b3c020402f83fa2162012c82101ce030c01788cd01b2231c03980fb118a0ed446180fd04ea232c012856305e503f601788cd0cba01ca07dc0d9118e00bc46680c300e603ec41083d30bbe055432b88d101fa19ac080415580e60f4c01788cd182a162413a82bc81f718bc233831080e7030c3178073005e233406c88c70c1a233c0aa847b0622230c11a857101f6234405188c9119617042a29099094a158c46083570a7e43a43c186fd0e8206d40b281af1df22c220b2c02f119a1514410807301b2231c85f8fab05fe3be4198859322fa22820aac0c3119e172407380d9118e055446885c1221a039403588d11042030c06c88c725fa232c1038bd482ab00bc11a88cc8203411446540fb805e233411a88d101ce030c06c88c70b8a412c4628467119e232c3a788ac81cf208401788cd01b2231c22f82148187))) (q (q (ReplayFast.packedGroup 6 0x6741a882c3120e16444864019804a442c03785e101ae0b9c00d802d010a0014061818b08f2385c2d0812d1a4e02f404d80190655030e6db847925fa11aa042c965019a36dc23c89dc80df006c81885e1010a035c012801b01a2428427180c3051e49f477c8187001601bc49f892e81870214068801b0bba178406280d7214200942718a9d1dce341c09c8d7a810b034400d85e10b6218bc71b80850186027606b87dc811302842ac402d803640c42f0893b0bc2006c044809d0c26190401689170232152c03484091eda05740dc8ced1d3e3a841cf89ba83731c5c51c817b12e105763bb8fa526f504662f085dd005a006c48b811902ba257c4e789d313a214cc00281cb051a08e416380b48233178449d409d8bc224ec30985e10036022432085dd005a245c015841b135a05744af89cf13a627440bd82fd0bda027422d89ca8057152c129840f0055022600d802d0bc216c40688089010a435c48588a32196249a068c01b24b90226462893b05be257a042c11921420ae2016c5e10bba075406280890bc2273c062893b0ace06dc252815d0a82182400d884b0bba274c4af85af0ade00b401289ad09de07244dd87830b021d0461b89cb06a6021422b40c585ce006c84240898142022202ec17b0ace0172060c0c11b52110c6d740c181823d7c1fb8f468183110c87b404d892a054c05e80c5018201341f383e5071610bc06b8025167a26d44d68847032606e44dc848501a23d946558db71a4e26bc0888139221601040e78f2a8373001427989b2836b385c0fc8db6836334ec09d8cce833b0674296411f827616a208cc1cd21b102c677e8cab016236da03ec26700f9015e08f81191bd9004e0098056832f004c0cb40fb802603ea041c013010506b60098206834b004c34941a180262b520cec01320e5028600980a0832b004c1674193802626da0c8c013128d0626009881882ff004c42b417d802624ca0bcc01312fd05b6009897a82d7004c55041698026271a0b0c0131205057e009895482bb004c4ea4155802629c20a8c01314ad053e0098952829b004c5194145802627e20a0c013135104be0098a92824f004c4b741178026224a08ac343068a0ce2081c151059a21d2080c01309b503fe00989fc81e3109400d906f0bc24bac06a83da81db0b3414c8f9b02a221d2007c07500ca005407b8f9b001e126424e841f085e006c2f1409581ae428404a40df9c2e06bc70740d988be278a063d141094102ee00989e08163036c0584073802601ca05bc571003640f4109408984ae0222057c0af1071023606683fd028a0c6404684d0815f0b5c93b8f810ead02a6219818e80571f341498b4e8027004c0af4021893a29fc0108520804706cc43140138cb606bc00d86590022004c011802b015e274490d82c90fb6430c48e80e501ae26cc4298c7b015102be01580230026196400d820b002206bc90d82c90fb64a5c13381eb2186131c07280d705a23fb405784df123e26d44e992dd01522152057c0e5123627344d892dd109e02a654680248057006c32c80110416004c32d896512ce06bc90d82c9252e099c0f584c705a2040c4b1402380260b240d790c3004600ac85f80d50201008e00981af1405004e32c801b015e0fec05b8c550026160c0088025090e0bb405d4013803619640088025016e315424380af07f60bb4011865b035e4a6415d80a90026261406680d71b1d02de00d80af004a1964011865b035e4a6415d80a9049e0e9c5cb80b70f1a40240088013018e26142428f9b2132297c0b4811706e1031e00d80af07f60bb401286590022160c52f847f017703e40358df4816f00441fd91f2815f196400d865b035e008c94c82bb0152093c1d38b970022255c1b880af246247ca057c95700221e3436a8f8d004902a6008898f12ce27dc2ae92df074e247a011c01b0cb20044011865b13ee157490d8b9701520dc2011c01b0cb2004432d81af049e02bc01286a714b647cc8cb8ff30ee21e440cd8341017210543a1919d05fe008c86390bf14be02dc05d8013130a1f4c4c040bb8f861e8205bc1af099502be4c482a312c502a64c78c2d12cd028600d865e813b1c0c2d7925d0aea45941b28f6f234d01ce26d8072811303fc005406788be0bea014c269259205ac13e81a52595006e01481af0c9e006c4c8802510ae03a414d80d713aa03ec033808913c1019e219847901f234da00dc01b005219540d7806712ca0a6c4af853312ae00942e088390112258423c82a68113091c88540678caa019c0d7801b004a00a4044809d0536212a04ec5c10ec6098416a85cf070a226436b853f0a6614e439b891d136605b44f34067835e1954014801b0112098401282d50b9e1704304809d21f6019c4ee884d0a662262033c26105aa019a04ec01b035e19540148089004a0b541f682610b82035c04e89b30a662264423409d80360b5406682610b8206bc309853f05a6027431e889909da213204ecd8f1b1a120c2308463109102260128089130e43ec7cd83d101ae26044c1898501da120c06682e9152e363a044c0250536261423c80cd01aa36bc22f884280cf0f342858389079a4c1200dc6530052263c32789fd12ce19544fb81af0036271404489b5004a019c4ef83d101ae274c24180cd1b5e07ec0f940898ca6259c32789fd0052263c00d89c521f6) (ReplayFast.packedGroup 6 0x70c02e410ba07a0172084caff00b90416344805c82034d9c02e40d381a6017207fc8af00b901c6038805c81eb108c02e40f194da017205fd2c100b90286953805c813f476402e40978af60282049c65d00b9023e2b8805c80fb15bc02e407b8a960172033c54900b90156125805c8073005c3fa8028806f252449e8939201e24da014c01700de024c04b802905ce20d401c8029106a005c033807b004a03ac03e87290e5e1c4c34e893900de0aa4168892f0796015449d8a69006e250203ec029106a0f3c2c7894b00ab006c02a407b805224f2033c0290321015607880f4807324f422f8190805b35a46ef812d19f100a600d802905f2083c02e82a505ea009401689bb12ba033406b8aab074a2702016c02905f2083c02e82a5017e0bd400b85470e2d00a602e80ff000a083c00b829f013e02fc01282a904ce035c01681570366075416392fd00520104832807d01ee1d4402a82c50dc219fc03d859918ca309c77c859a805b03fc00b80d7004a027c02e8005041e02fc080800b047600e401685c1020a019c0478cc10316349c03e8483122d041602e8267041e26ec4f8895d058e00a406690651489040602e80051df20a3207fc20f20de03c401280f581aa0e3c85086c8816f024c05b40ef88f61c9a074c45f0601034609e811e80fb0b1c03e40378aca00da064c37f031103161728552814f006c321409f80361c0a01ac2c700690176429805d0192009404f814508be03ac068898d0db605da02ec0a713f6024c14d805d004a027c23c847d14750176012809f0866032400d804100de43cc4b2829b018a024c02e80eb1c2d032604f81450192117c42940c990a60324068c025013e11e405389fb05362742064c1450586009404f80eb014e03244fd891d002e2b6c15489e707962902064c1a70289029e429802512ca1754171809f08fe051422f8410813f27747cd8465013e259406a8537004a27444e18b0f13dd027e2c189dc812f006c897864280f3023c0a1809f1a45014e7c1816f00a6409202bc097234d0036133827c8007015c1c984d50726000c15d8413029201d43998065002a007407a80f7014e1894006849907ce107c84490fb0c7a0da40d6822300f21d9c4d680cd12b501e60f681ac8007035420980c90a5201e408881050006124c69d4079857630a4084820900f1032606a8413019230ac08784d51861032606a810b022213546a540c781aa001a049c01b012502be7958d27027236da054d27d085e0a7204fc14709a902760ac8d8c8127005c38140018002212a045ca59019206aa040c5330a62045a000c08b108605fc42c8001106a020414088328103022c42c83ed01021d4c240809c81030204252885081030204426808b10b2174c000883510860b6c3c8856b037a05fc049884714ca02767cd88488127063c040c001106a210c0bf808b10b2174c16d878d0cca40243c887430f1e07542b581bd0f2e1e6430783cd20ae211c7c2884f094614e42e290db0e8229bc835845906ba0d6c424826504c619847e586a905fe12d425d819902c50006045885902fe0fb44218093109a1d4c1e6809d10a64dbc03f878f108e00047c2884f0946171408688388003022c04e8093109a2164429936f0f1a199436a87910aba0fb43a9817f108604040ca88330102000421d8886813b022c1f680930ea6027404583ed01261d4c426885902fe02a404f8080815305fc04588590126213412583cd07da1d4c2e982bb214e213c2e29019013f068c1b8409d90b2210c08080af1065024e0498f9b013a214a049c08b10b2210c04f83910cba211c0178851094a158c7cd88490ed2024c3c8409f86e2022e00d8821011603e4426806b0955027605480508113006c42c40738cba0224218807281130e44423817f1092119c42581a31086022442784a30b8a0274421810106aa1fd40d0882103fa40f42b490c5213e20d204ec53f0c461e0c3bd87f50e5a216441a8569012734241e3408989d608aa01cc855011200e4049932e812b06bc364409381fe00e400b8089038e08e497e82c715b60aa407289e9079601f407b85c513be017c3a284b9136900e64a28025011200e44c7809302da09044be409381d206f42b080930ee641340b587870582027c5c08461151e3e14518403985d200e2044c57b01110216010908880df006c84280398036406c0128039018e006c9a980d100de0274042896480df006c9a980d100de124404a8a1a8073006c01c80170c8900e6063801b26a6034408c8039115623f447188ef01de1d24148896481df40240b9403981a2006c9a980c7086600e44a78a3b133a04cc16c8f2a8073031c4a180d100364d4c06381190ada023c077898b133e0454383845b09a6260401c911713ed03be16c80ef1a2642846fb411982c205440aa814f025e05041ac83c320ee0e2208ac935131605944ce83a3133d03ee22f896c810b021447b405d904221bc44a887b00ba20d2063c02500364d4c002806e813b006c32292e50c8d01be00d80d1017e4d4c322809d00de030e04580f8817f031c8a0811281371bdc08a80bf1ea9021652e89511486017453c402d82d203ec7e88190803300ec15581e4802f006c61b801700de190400d85dd24fa4bac77c8b76802f009403782e700323dbc15585e101ae006c016804124fa3be40c3800b002e)) (q (ReplayFast.packedGroup 6 0x9417288330a8200b4002873d0002063489087910e8621542e08aaf109a212c22c8197079a00fc424800301ca03ba01fc02100ce185c047909926020d7c038884f01a603c201dc02d109500d6016802310ee26b4807886680630014426402d805a02aa017c0e5000500b60118021022a0eb40168021022a01544198023004a11fc199802d053e2c74011847f1fde150401081150046215442388511072426c575884f057600fa016c023004201cc5354023804200cc42c4021804600040148859005a009441c80cd090a008c01080d71b6d00b642580238046160c018402386e600b4055817f004a11fc03f855d004601541d688330c621e440ad8855108e059c02981db109d00b6011802910b1008e14d83708043006c011884b004a00040bf80ed00424bf4419802d00a602242ae85d3109e0c1c0b8402d80460094076817f00a2211c7cd885900fe2132010c02f00420394011802501da212c0bf81af00a602241be87930d361e34332878f0e26174c04b842f0002213c5c082bb031e10cc1e6812306a60d6442480351072056c046802c806b011c0fa8034805f008c01280ed109605fc0178053011207841be402f81ca008c01280ed02fe01447cd88590e4a2132016c81f106a025c011800104ce185c3b081428047025c011884310b200bc41c81c10baa09843c8878f0e9a1b14165878901960c64145828f084e134c341885080470dcc04b402180a23e6c0cb4017800a44ea007c1410b4236841f98f4c800b160c1ea846521120db400780050042024c2f1400f801e4bac87d801708ca422421780871806431c28183dd0a320c5c2f7816f0989005e04b8583001e01341354015815e2004689813b1b25003e2c18465002a035c30a800f0005005600a8049004a035c04a80d7001200ec87383dd0146035c00482d1007600547cd8045055e03cc00b83df07ce40fc2278063085e14640f2802302de132200bc0d7009e011200ac0d7004a002406b803b000a3e6c0518059035e024c1ee926900b6243c00a802d008a07940808103043e0224424883326d2182c2b4801709d2077c0ec81e30f222e84090818115c60e5c68b4015800a017c00a82ed020243ec0f4405b80760014873405981ae1b22022c03b14460f7c1d5403985ca0b8c0be4033807200ca021c45f08c226ba01ec1a501f6049a019c005006303e4001402da5fe1b4409281291831005e1dd88f08013034405f4005800a01bc31e84650109001603e80a68007000c01e8009007a00940028003026204d406a8cc0800703540018025007a00c400b84930369005e00b80050006009404581b5008600cc022834101660de493786810df60f2404b85e51df200b4067805901c6037404885f71b6901661bc80b324de19f4834857c808b34740968da480873eac0014031807a00140018025036a06bc04581071f5600ca00bc017000649f40128031092a052c21480bd01ae06d2018c0d50085005e01880171ea5010e0028003004a36ac09683931a4100c60018005002e3d840d780971ebe010c7d58c9f00b202cc1bc803124de3cdc34086fb07920f0419a83951e9215cc28b4043820e3eac64f40178006054c05e8495004a03540da40058006005c0028e0d092a385a002c017000a016c0218e05015a02cc66584131881010e03480430006005c02e80c71f5601ac6208e05008a1bec70b809719ba037a035c043002e000c93e8ef91bbe066c14e8de680d3005c06e80d51a6d016e00b83411c09010e001801700ba031c2f28043092a024c7068e050682016c6ef80b90afe38542fb8de701c6066c339405d803e3eac620405b9df2000a021ce17002f035401e80170362009201ec3930005005e00183930013009406a803d05a206bc045800300120b2c00b4009803606bc01280092216004a00bc097003606bc24a858308160c640e28fab02123be405084d3002e21648a983b0802f0094040847f1f2d004e012801303ee0362004c29908a6040a002c6a1000a185c30a8025033e000c0128009026e04d41c98ad68013000c0128b19027e0e4c56640058c2e18543098025109a2164035847f1651000e01280030c2e184c176873a8007028c0128003008600ea001c11d0006028c1ef82a9002e009406a80a307be104c1f3838f091e0e2c0048451000a065a027c42f00a9000e00180a2800b0174070400381aa009402d800100060654027841305da001403e80b7021a01ec034405b81aa013c21281130936006c1764037845a079c02d80370321034609580d1197204a46a1403d83ba00f208cc169076e064a080c09300a902fe09c8b0c8157160c426408193c6117c22e814c80bb0094293813d08c202aa02ac1c70c2e0b1c040809700aa040405f841302323ea402e40558102025c02a8119838e0b1c7e4811905e1046e1638ef90169020661b8ef9058e02d461b40238366020401188610236219209cc96b1509027604e81d71a4604e46d7412b81a204ac09f8cb080e700042ef8072828720cc42c8839084206dc2ea875315d205ec4284141863244746d685a0827b39ec009405da36e0172014c57b00510216042805c805700ac02e407380e6017205bc0b700b90086010805c8267068c02e412f8462017208fc1a900b904660f8805c822f0e4402e411588ce0172087c6df00b903a62bd80e8821b) (ReplayFast.packedGroup 5 0x1001200ac0018007000a0aac158800b00663be400683931f5204ba005c0a9000e49f408f829c800b000c1c980d50056001c77c927d25d6041401980050fe203dc977818300da043c016800b08de00da005c005000e000c06a839301ee01b40a98025013e002c04e40098012001c019400989aa009400780d50012005c001400f8006005c176800301aa0094155800501f9002e02180bb08ba064a003c0030016006c00a802501ae06bc04b85e50032125404c852924fa001477c92b9002209dc873809d044e004c0078183000e32246c78f271e4a3ad47728bbb003e036c1a082968023002c00d80150032001407b806d257200ac08d826724fa054c04c8495012e419c06b81af14a60bc400881c5003a008c4d6876707c610f422080208047002c0d7801b002a419c04b8019013249f401582670236001495c80f700da0074975807502a6294c1788011064e12540a3802501ae03940608081252200f2010c00b0036005400c8005257249f424a80970056046c0c281af20ce026413380f700da0074975807502a6294c1788011064e035c0e280a51df218ec0138b730222008c01e401d8716425c1f1841902ea10f48d240198032001489f4019802e002c0d78015004a007406b8018803b0074005801b002a009406b81af05da1c7425b804a803b002c00d801521ce009406b800501ee0194004401581aa002c1658096801f008422f807680170354002800b004a00ac001861700524bbc95c913f003a019436480151df20aac17880b502a64bac4f18011005a01340fb8327092e32ac007846f142100b621282728023015c030400b805e035400280250056000c07586170052015497792b9003a01b403286c9002a00b41dc8ef905560bc4157800b24fa00442bf92cb01ce03a423f8f69097e40940418201023100be06a80050bca00ac30b8029004a000c97792b9227e007403286c9002a3be415582f1055e0bd4217800b0082083c188849701621eec1f08444805b369c68f813b1eb9006600c8008804f125404d8007028e4cdc0138f5f1daa3d8c06080c901ba1f62015c0c30005008e619828718c1008601c815f05be05e2000c17f004200b4000802300aa04cc08b80930c2e042c01a808f0055008e0168023000a1cf40008021007e00ec0c683330f1a40240188fef1096211c1e680f506a600bc224403b800a21340108133022e00b401180050e7a00ec42390570cce1e143c990db109e03fc0ad82dc807f00b40108835007e045c018884b004a008c062878d20121bb442340358046009441a82e5005a001439e80350006174c07290a10bd601e4434403f8046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24733 : (runProg 6 (evenMask 217) (s24733,get4 s24733 0) p24733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h90 h91 h96 h104 h106 h111 h112 h115
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s24733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4499,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1122,(R (R Z5652 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2224,Z6682,Z2224,Z2224⟩,⟨(R Z3101 u122 122),Z7381,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z264,(R Z4875 u78 78),Z264,Z264⟩,⟨Z1344,Z5837,Z1344,Z1344⟩,⟨Z2418,(R Z6845 u111 111),Z2418,Z2418⟩,⟨Z3380,(R (R Z7556 u64 64) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z655,(R (R Z5050 u79 79) u115 115),Z655,Z655⟩,⟨Z1718,Z6220,Z1718,Z1718⟩,⟨(R u53 Z2724 53),Z6985,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3679,Z7744,Z3679,Z3679⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5509 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1948,(R Z6448 u64 64),Z1948,Z1948⟩,⟨(R Z2880 u64 64),Z7252,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,Z5694,Z1161,Z1161⟩,⟨(R Z2267 u48 48),(R Z6725 u104 104),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3182 u64 64),Z7412,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1469,Z5872,Z1469,Z1469⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6876,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3470,(R (R Z7631 u64 64) u111 111),Z3470,Z3470⟩⟩,⟨⟨Z710,(R (R Z5125 u32 32) u96 96),Z710,Z710⟩,⟨Z1788,Z6274,Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z7028 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3730,(R (R Z7767 u64 64) u111 111),Z3730,Z3730⟩⟩,⟨⟨(R u68 Z999 68),Z5563,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,(R Z6522 u111 111),Z1998,Z1998⟩,⟨(R u57 Z2921 57),(R Z7277 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4812 u78 78) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1205,Z5724,Z1205,Z1205⟩,⟨Z2316,(R Z6776 u111 111),Z2316,Z2316⟩,⟨Z3255,Z7446,Z3255,Z3255⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1510,(R Z6018 u111 111),Z1510,Z1510⟩,⟨Z2602,(R Z6916 u64 64),Z2602,Z2602⟩,⟨Z3547,Z7669,Z3547,Z3547⟩⟩,⟨⟨Z728,(R (R (R Z5242 u32 32) u96 96) u115 115),Z728,Z728⟩,⟨(R u4 Z1836 4),(R Z6326 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z7192,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3778,(R Z7819 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2051 u48 48),Z6561,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4843 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2368,(R Z6815 u111 111),Z2368,Z2368⟩,⟨Z3317,(R Z7468 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5007 u79 79) u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z6086,Z1571,Z1571⟩,⟨Z2678,Z6944,Z2678,Z2678⟩,⟨Z3602,(R Z7699 u104 104),Z3602,Z3602⟩⟩,⟨⟨Z877,(R (R (R Z5435 u32 32) u91 91) u96 96),Z877,Z877⟩,⟨(R u117 Z1903 117),Z6382,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),Z7229,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3828,(R (R Z7847 u64 64) u111 111),Z3828,Z3828⟩⟩,⟨⟨Z1093,(R (R Z5630 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6628 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u121 Z3037 121),Z7341,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R (R Z4449 u32 32) u96 96) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4512,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1126,(R Z5658 u115 115),Z1126,Z1126⟩,⟨(R Z2236 u111 111),(R Z6692 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7387 u64 64) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z4881 u78 78),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1358,Z5858,Z1358,Z1358⟩,⟨(R Z2423 u48 48),(R Z6853 u111 111),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3386,(R Z7575 u111 111),Z3386,Z3386⟩⟩,⟨⟨Z662,Z5062,Z662,Z662⟩,⟨(R Z1736 u42 42),(R Z6232 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),(R Z6998 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3689,(R Z7751 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5515 u32 32) u96 96),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R Z1971 u104 104),Z6458,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2898,(R Z7256 u64 64),Z2898,Z2898⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4743 u78 78) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1172,(R Z5699 u115 115),Z1172,Z1172⟩,⟨(R u112 Z2274 112),Z6748,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3206 u122 122),Z7426,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6881 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3488,(R Z7640 u111 111),Z3488,Z3488⟩⟩,⟨⟨Z714,Z5157,Z714,Z714⟩,⟨(R Z1814 u115 115),(R Z6284 u111 111),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2749 117),(R Z7036 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3737,(R Z7791 u111 111),Z3737,Z3737⟩⟩,⟨⟨(R u68 Z1008 68),Z5582,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6537,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2929 57),Z7283,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1211,Z5731,Z1211,Z1211⟩,⟨Z2321,Z6783,Z2321,Z2321⟩,⟨(R Z3263 u111 111),Z7451,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1533 90),Z6034,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2611 u122 122),Z6928,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3581,(R Z7674 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z759,(R (R Z5246 u32 32) u96 96),Z759,Z759⟩,⟨(R u68 Z1853 68),(R Z6338 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),(R Z7196 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3786,(R Z7824 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2056 u48 48),(R Z6568 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3000 57),Z7303,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4851 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5806,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u112 Z2377 112),Z6819,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3339,(R (R Z7476 u104 104) u111 111),Z3339,Z3339⟩⟩,⟨⟨Z602,(R Z5011 u79 79),Z602,Z602⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z6100 u64 64),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2692,Z6967,Z2692,Z2692⟩,⟨Z3633,(R Z7709 u111 111),Z3633,Z3633⟩⟩,⟨⟨(R u90 Z892 90),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u117 Z1911 117),(R Z6398 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),(R Z7235 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R (R Z7852 u64 64) u111 111),Z3837,Z3837⟩⟩,⟨⟨Z1100,(R (R Z5640 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6642 u111 111),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R Z3073 u64 64),(R Z7356 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4457 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4600,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1134,Z5672,Z1134,Z1134⟩,⟨(R Z2240 u111 111),(R Z6702 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7393,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z303,(R Z4891 u78 78),Z303,Z303⟩,⟨Z1403,Z5862,Z1403,Z1403⟩,⟨(R u112 Z2493 112),Z6861,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3428,Z7584,Z3428,Z3428⟩⟩,⟨⟨Z672,(R (R Z5102 u32 32) u96 96),Z672,Z672⟩,⟨(R u106 Z1749 106),Z6246,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2736 53),(R Z7006 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R (R Z7758 u64 64) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5519 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨Z2907,Z7263,Z2907,Z2907⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4750 u78 78) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z5706,Z1178,Z1178⟩,⟨(R u112 Z2285 112),Z6760,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3232 u64 64),Z7432,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4955 u79 79) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1487,Z5989,Z1487,Z1487⟩,⟨Z2560,Z6902,Z2560,Z2560⟩,⟨Z3496,(R Z7649 u111 111),Z3496,Z3496⟩⟩,⟨⟨Z718,(R Z5211 u91 91),Z718,Z718⟩,⟨Z1818,Z6298,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z7179,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3742,(R (R Z7805 u104 104) u111 111),Z3742,Z3742⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6545 u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2938 121),Z7288,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4104 u79 79) u115 115)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,Z5742,Z1221,Z1221⟩,⟨(R Z2344 u111 111),(R Z6787 u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3295,(R Z7458 u111 111),Z3295,Z3295⟩⟩,⟨⟨Z515,(R (R (R Z4989 u32 32) u79 79) u96 96),Z515,Z515⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨Z2639,Z6934,Z2639,Z2639⟩,⟨Z3586,Z7678,Z3586,Z3586⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z5288,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R Z1865 u104 104),Z6350,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2786 117),(R Z7201 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3799,(R (R Z7831 u64 64) u111 111),Z3799,Z3799⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2102 57),(R Z6600 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),Z7316,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨Z228,(R Z4856 u78 78),Z228,Z228⟩,⟨(R u90 (R u74 Z1320 74) 90),Z5812,(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6827,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3353,(R Z7483 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z621,(R Z5026 u79 79),Z621,Z621⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6190,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R Z2713 u115 115),Z6972,(R Z2713 u115 115),(R Z2713 u115 115)⟩,⟨Z3641,(R Z7715 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u90 Z901 90),(R Z5455 u91 91),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1919,Z6410,Z1919,Z1919⟩,⟨(R u117 Z2835 117),(R Z7242 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3860⟩,⟨⟨Z1108,(R (R (R Z5644 u32 32) u96 96) u115 115),Z1108,Z1108⟩,⟨Z2194,(R Z6654 u104 104),Z2194,Z2194⟩,⟨Z3085,(R Z7361 u64 64),Z3085,Z3085⟩,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,Z5683,Z1151,Z1151⟩,⟨Z2252,Z6714,Z2252,Z2252⟩,⟨Z3158,(R Z7397 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z323,(R Z4898 u78 78),Z323,Z323⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5867 u115 115),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z6871 u104 104) u111 111),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3458,Z7601,Z3458,Z3458⟩⟩,⟨⟨Z706,(R (R Z5119 u32 32) u96 96),Z706,Z706⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z7021 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,(R Z7763 u111 111),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z986 4),Z5529,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,Z6502,Z1982,Z1982⟩,⟨(R Z2911 u104 104),(R Z7272 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1182,(R Z5720 u115 115),Z1182,Z1182⟩,⟨Z2299,Z6767,Z2299,Z2299⟩,⟨Z3237,(R Z7441 u111 111),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z353 4),(R Z4967 u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1499,(R Z6006 u104 104),Z1499,Z1499⟩,⟨Z2583,Z6908,Z2583,Z2583⟩,⟨Z3536,(R Z7661 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z722,(R (R Z5236 u32 32) u96 96),Z722,Z722⟩,⟨(R u4 Z1828 4),Z6310,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z7186,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3757,Z7810,Z3757,Z3757⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2034,Z6553,Z2034,Z2034⟩,⟨(R u121 Z2942 121),(R Z7292 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4153⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1231,Z5751,Z1231,Z1231⟩,⟨Z2348,(R Z6792 u64 64),Z2348,Z2348⟩,⟨(R u112 Z3302 112),(R Z7462 u104 104),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4998 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1567,Z6070,Z1567,Z1567⟩,⟨Z2671,Z6939,Z2671,Z2671⟩,⟨Z3594,(R Z7684 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z840 65),(R Z5429 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z6362,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z7223,Z2806,Z2806⟩,⟨Z3809,(R Z7838 u104 104),Z3809,Z3809⟩⟩,⟨⟨Z1084,(R (R Z5626 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u121 Z2121 121),Z6614,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3014 57),Z7335,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨Z251,(R Z4870 u78 78),Z251,Z251⟩,⟨(R u90 (R u74 Z1328 74) 90),(R Z5828 u115 115),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,⟨Z3372,(R (R Z7487 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z648 u73 73) u78 78) u79 79),(R Z5034 u79 79),(R (R (R Z648 u73 73) u78 78) u79 79),(R (R (R Z648 u73 73) u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z6206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u115 115),(R Z6979 u111 111),(R Z2717 u115 115),(R Z2717 u115 115)⟩,⟨Z3647,(R Z7724 u111 111),Z3647,Z3647⟩⟩,⟨⟨Z926,(R (R Z5500 u91 91) u115 115),Z926,Z926⟩,⟨Z1939,(R Z6426 u104 104),Z1939,Z1939⟩,⟨(R u117 Z2848 117),Z7246,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3868⟩,⟨⟨Z1117,(R (R Z5648 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2210,(R (R Z6670 u64 64) u104 104),Z2210,Z2210⟩,⟨Z3097,(R Z7371 u104 104),Z3097,Z3097⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4500,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1123,Z5654,Z1123,Z1123⟩,⟨Z2225,(R Z6686 u64 64),Z2225,Z2225⟩,⟨(R Z3102 u122 122),(R Z7384 u104 104),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z270,(R (R Z4878 u78 78) u115 115),Z270,Z270⟩,⟨Z1346,(R Z5854 u115 115),Z1346,Z1346⟩,⟨Z2419,Z6846,Z2419,Z2419⟩,⟨Z3382,(R Z7563 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z656,(R Z5052 u79 79),Z656,Z656⟩,⟨Z1724,(R Z6222 u111 111),Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z6986 u104 104),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3683,(R Z7747 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R Z966 u115 115),(R (R Z5510 u32 32) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1949,Z6450,Z1949,Z1949⟩,⟨(R Z2881 u64 64),Z7253,(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4739 u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,Z5695,Z1163,Z1163⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6728 u111 111),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3183,Z7419,Z3183,Z3183⟩⟩,⟨⟨(R Z333 u79 79),(R Z4912 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1470,Z5914,Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6878 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,Z7635,Z3471,Z3471⟩⟩,⟨⟨Z711,(R (R Z5126 u32 32) u96 96),Z711,Z711⟩,⟨Z1789,Z6278,Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R Z7031 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3732,(R Z7768 u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u68 Z1002 68),Z5565,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2003,Z6526,Z2003,Z2003⟩,⟨(R u57 Z2922 57),(R Z7279 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4035 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1207 u32 32),Z5728,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2318,(R Z6778 u64 64),Z2318,Z2318⟩,⟨(R Z3258 u111 111),(R Z7447 u104 104),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1520,Z6022,Z1520,Z1520⟩,⟨(R Z2607 u122 122),Z6917,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3550,(R Z7670 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z729,(R (R Z5243 u32 32) u96 96),Z729,Z729⟩,⟨(R u4 Z1837 4),Z6330,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),Z7193,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3780,(R Z7821 u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2052 u48 48),Z6562,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2948 57),Z7299,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4319 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4846 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1253 57),Z5795,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6816,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3325,Z7470,Z3325,Z3325⟩⟩,⟨⟨(R u4 Z566 4),(R Z5008 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1572,(R Z6089 u111 111),Z1572,Z1572⟩,⟨Z2679,(R Z6945 u64 64),Z2679,Z2679⟩,⟨Z3613,Z7701,Z3613,Z3613⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1905 117),Z6386,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),Z7230,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3829,(R Z7849 u111 111),Z3829,Z3829⟩⟩,⟨⟨Z1096,(R (R Z5631 u32 32) u96 96),Z1096,Z1096⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6630 u104 104),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R (R Z3050 u91 91) u115 115),(R Z7342 u64 64),(R (R Z3050 u91 91) u115 115),(R (R Z3050 u91 91) u115 115)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4520,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,Z5659,Z1127,Z1127⟩,⟨(R Z2237 u111 111),Z6694,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7388,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4882 u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1364,Z5859,Z1364,Z1364⟩,⟨(R Z2425 u48 48),(R Z6857 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3390,Z7576,Z3390,Z3390⟩⟩,⟨⟨Z666,Z5064,Z666,Z666⟩,⟨(R Z1738 u42 42),Z6234,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2731 53),Z6999,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3690,(R Z7755 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z970,(R (R (R Z5516 u32 32) u96 96) u115 115),Z970,Z970⟩,⟨(R Z1972 u104 104),Z6466,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2900,(R Z7259 u104 104),Z2900,Z2900⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4745 u78 78) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1174,Z5703,Z1174,Z1174⟩,⟨Z2276,Z6749,Z2276,Z2276⟩,⟨(R Z3207 u122 122),(R Z7428 u104 104),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4933 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6882 u64 64) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩,⟨⟨Z715,Z5164,Z715,Z715⟩,⟨(R Z1815 u115 115),Z6286,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3738,(R (R Z7795 u64 64) u111 111),Z3738,Z3738⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6538,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2935 121),(R Z7284 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1212,(R Z5738 u115 115),Z1212,Z1212⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,⟨Z3291,(R Z7452 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z493,(R (R (R (R Z4986 u32 32) u79 79) u96 96) u115 115),Z493,Z493⟩,⟨Z1535,Z6038,Z1535,Z1535⟩,⟨Z2623,(R Z6929 u111 111),Z2623,Z2623⟩,⟨Z3582,(R (R Z7675 u104 104) u111 111),Z3582,Z3582⟩⟩,⟨⟨(R Z779 u32 32),Z5259,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u68 Z1854 68),(R Z6340 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2783 117),Z7198,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3787,Z7825,Z3787,Z3787⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u57 Z3001 57),(R Z7304 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4853 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5807 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2379 106),Z6821,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3341,(R Z7477 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z603,(R Z5021 u79 79),Z603,Z603⟩,⟨(R (R Z1601 u91 91) u96 96),Z6170,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2703,(R Z6968 u111 111),Z2703,Z2703⟩,⟨Z3635,(R Z7712 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1913 117),Z6402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),Z7236,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩,⟨⟨Z1101,(R (R Z5641 u32 32) u96 96),Z1101,Z1101⟩,⟨(R (R u106 Z2183 106) u122 122),Z6646,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3074 u64 64),Z7358,(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4604 u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,Z5676,Z1135,Z1135⟩,⟨(R Z2241 u111 111),(R (R Z6706 u64 64) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7394 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z304,(R Z4892 u78 78),Z304,Z304⟩,⟨Z1404,(R Z5864 u115 115),Z1404,Z1404⟩,⟨(R u112 Z2496 112),(R Z6862 u64 64),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3441,Z7586,Z3441,Z3441⟩⟩,⟨⟨Z676,(R (R Z5115 u32 32) u96 96),Z676,Z676⟩,⟨(R u106 Z1752 106),Z6250,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2737 117),(R Z7008 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3719,Z7759,Z3719,Z3719⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5520 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1976 u104 104),(R Z6490 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2908 u104 104),(R Z7264 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,Z5707,Z1179,Z1179⟩,⟨Z2295,(R Z6761 u111 111),Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z7433 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4958 u79 79) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1495,Z5990,Z1495,Z1495⟩,⟨Z2576,Z6905,Z2576,Z2576⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩,⟨⟨Z719,(R Z5220 u91 91),Z719,Z719⟩,⟨(R u4 Z1822 4),Z6302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z7182 u104 104),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3745,(R Z7806 u104 104),Z3745,Z3745⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2029 u111 111),(R Z6546 u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7289 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4112 u79 79)⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1224,(R Z5745 u115 115),Z1224,Z1224⟩,⟨(R Z2345 u111 111),Z6789,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u112 Z3296 112),Z7459,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z518,(R (R (R Z4990 u32 32) u79 79) u96 96),Z518,Z518⟩,⟨Z1564,Z6061,Z1564,Z1564⟩,⟨Z2666,Z6935,Z2666,Z2666⟩,⟨Z3589,(R Z7681 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),Z5308,(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96),(R (R (R (R Z805 u76 76) u78 78) u79 79) u96 96)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u117 Z2787 117),(R Z7212 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3801,(R (R Z7834 u104 104) u111 111),Z3801,Z3801⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6602,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),Z7328,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩,⟨⟨⟨Z248,(R Z4857 u78 78),Z248,Z248⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5815,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u106 Z2391 106),(R Z6828 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,Z7484,Z3355,Z3355⟩⟩,⟨⟨Z645,(R Z5027 u79 79),Z645,Z645⟩,⟨(R u1 Z1663 1),Z6193,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2714 u115 115),Z6973,(R Z2714 u115 115),(R Z2714 u115 115)⟩,⟨Z3642,(R (R Z7720 u104 104) u111 111),Z3642,Z3642⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5476 u91 91) u115 115),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,Z6414,Z1924,Z1924⟩,⟨(R u117 Z2836 117),Z7243,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3861⟩,⟨⟨Z1113,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1113,Z1113⟩,⟨Z2196,(R Z6658 u104 104),Z2196,Z2196⟩,⟨Z3087,Z7366,Z3087,Z3087⟩,(R (R Z4465 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4679,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1155,Z5684,Z1155,Z1155⟩,⟨(R (R Z2263 u42 42) u48 48),Z6716,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R Z3179 u64 64),Z7403,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4899 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u90 Z1435 90),(R Z5868 u115 115),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z6873 u64 64) u104 104),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3465,(R Z7602 u111 111),Z3465,Z3465⟩⟩,⟨⟨Z707,(R (R Z5121 u32 32) u96 96),Z707,Z707⟩,⟨Z1777,Z6262,Z1777,Z1777⟩,⟨(R u117 Z2741 117),(R Z7023 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,Z7764,Z3726,Z3726⟩⟩,⟨⟨(R u4 Z987 4),Z5531,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z6506,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z7274,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4809 u78 78) u91 91),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1186,Z5721,Z1186,Z1186⟩,⟨Z2304,Z6768,Z2304,Z2304⟩,⟨Z3242,Z7442,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z361 68),(R Z4970 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,⟨Z3540,Z7663,Z3540,Z3540⟩⟩,⟨⟨Z723,(R (R Z5238 u32 32) u96 96),Z723,Z723⟩,⟨(R u4 Z1831 4),Z6316,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),(R Z7187 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3763,(R Z7812 u111 111),Z3763,Z3763⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2036,Z6554,Z2036,Z2036⟩,⟨(R u121 Z2943 121),Z7295,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4171 u115 115)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4838 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1232 u96 96),Z5752,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2356,Z6798,Z2356,Z2356⟩,⟨(R u112 Z3304 112),Z7464,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u4 Z554 4),(R Z5000 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,Z6074,Z1568,Z1568⟩,⟨Z2672,(R Z6940 u104 104),Z2672,Z2672⟩,⟨Z3595,(R Z7685 u111 111),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1888 53),Z6370,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z7224 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3823,(R (R Z7839 u64 64) u104 104),Z3823,Z3823⟩⟩,⟨⟨Z1087,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1087,Z1087⟩,⟨(R u121 Z2123 121),(R Z6618 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R Z7337 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4437 u32 32) u96 96)⟩⟩,⟨⟨⟨Z253,(R Z4872 u78 78),Z253,Z253⟩,⟨(R u90 (R u74 Z1331 74) 90),Z5833,(R u90 (R u74 Z1331 74) 90),(R u90 (R u74 Z1331 74) 90)⟩,⟨Z2415,Z6839,Z2415,Z2415⟩,⟨Z3373,(R Z7488 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R Z5035 u79 79),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u65 Z1700 65),(R Z6210 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2718,Z6980,Z2718,Z2718⟩,⟨Z3651,(R Z7730 u111 111),Z3651,Z3651⟩⟩,⟨⟨Z935,(R Z5506 u91 91),Z935,Z935⟩,⟨Z1942,Z6434,Z1942,Z1942⟩,⟨Z2859,(R Z7247 u64 64),Z2859,Z2859⟩,Z3873⟩,⟨⟨Z1118,(R (R Z5649 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2212,(R (R Z6672 u64 64) u104 104),Z2212,Z2212⟩,⟨Z3098,Z7373,Z3098,Z3098⟩,Z4491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4504,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,Z5655,Z1124,Z1124⟩,⟨Z2230,(R Z6688 u64 64),Z2230,Z2230⟩,⟨(R Z3104 u122 122),(R (R Z7385 u104 104) u111 111),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R Z4879 u78 78),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1347,(R Z5855 u115 115),Z1347,Z1347⟩,⟨Z2420,(R Z6847 u64 64),Z2420,Z2420⟩,⟨Z3384,Z7567,Z3384,Z3384⟩⟩,⟨⟨Z660,(R Z5056 u79 79),Z660,Z660⟩,⟨(R Z1734 u42 42),(R Z6224 u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),(R Z6989 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3684,Z7749,Z3684,Z3684⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5512 u32 32) u96 96),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1959,Z6453,Z1959,Z1959⟩,⟨Z2890,(R Z7254 u111 111),Z2890,Z2890⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4740 u78 78) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,Z5696,Z1165,Z1165⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6729,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3200,Z7423,Z3200,Z3200⟩⟩,⟨⟨Z334,(R Z4913 u79 79),Z334,Z334⟩,⟨Z1471,(R Z5950 u64 64),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6879,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,(R Z7637 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z712,Z5136,Z712,Z712⟩,⟨Z1802,Z6280,Z1802,Z1802⟩,⟨(R u117 Z2747 117),(R Z7034 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3733,(R (R Z7784 u104 104) u111 111),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z1004 68),Z5573,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2016,(R Z6530 u64 64),Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R (R Z7280 u104 104) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4824 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1208 u32 32),Z5729,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2319,Z6781,Z2319,Z2319⟩,⟨(R Z3260 u111 111),Z7449,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z6026 u64 64),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2608 u122 122),Z6920,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3575,Z7671,Z3575,Z3575⟩⟩,⟨⟨Z731,(R (R Z5244 u32 32) u96 96),Z731,Z731⟩,⟨(R u4 Z1838 4),Z6334,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),Z7194,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3782,(R (R Z7822 u64 64) u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2054 u48 48),(R Z6565 u64 64),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u57 Z2951 57),Z7300,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4848 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),(R Z5802 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z6817 u64 64),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3331,(R Z7471 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z599,(R Z5009 u79 79),Z599,Z599⟩,⟨Z1573,(R Z6090 u111 111),Z1573,Z1573⟩,⟨Z2683,Z6962,Z2683,Z2683⟩,⟨Z3620,(R Z7702 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1907 117),(R Z6390 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7232 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R (R Z7850 u64 64) u111 111),Z3830,Z3830⟩⟩,⟨⟨Z1097,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1097,Z1097⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6634,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨Z3052,Z7349,Z3052,Z3052⟩,(R (R Z4455 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4540,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1128,Z5660,Z1128,Z1128⟩,⟨(R Z2238 u111 111),(R Z6698 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7389 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z281,(R (R Z4889 u78 78) u115 115),Z281,Z281⟩,⟨Z1367,Z5860,Z1367,Z1367⟩,⟨(R Z2426 u48 48),Z6858,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3422,Z7579,Z3422,Z3422⟩⟩,⟨⟨Z667,(R (R (R Z5089 u32 32) u91 91) u96 96),Z667,Z667⟩,⟨(R u106 Z1743 106),Z6236,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),(R Z7000 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R (R Z7756 u104 104) u111 111),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5517 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1973 u104 104),Z6478,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2903,Z7261,Z2903,Z2903⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4746 u78 78) u79 79) u115 115),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,Z5704,Z1176,Z1176⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6752,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3209 u122 122),Z7430,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1481,Z5970,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z7645,Z3491,Z3491⟩⟩,⟨⟨Z716,Z5171,Z716,Z716⟩,⟨(R Z1816 u115 115),(R Z6292 u64 64),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2752 117),Z7176,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3739,Z7801,Z3739,Z3739⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2026 u104 104),Z6541,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2936 121),(R Z7286 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4088 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1215,Z5739,Z1215,Z1215⟩,⟨Z2339,Z6785,Z2339,Z2339⟩,⟨Z3292,(R Z7455 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z512,(R (R (R Z4987 u32 32) u79 79) u96 96),Z512,Z512⟩,⟨(R u90 Z1544 90),Z6040,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2634,Z6930,Z2634,Z2634⟩,⟨Z3583,(R Z7676 u104 104),Z3583,Z3583⟩⟩,⟨⟨(R Z780 u48 48),(R Z5263 u115 115),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u68 Z1860 68),Z6342,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R Z7199 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3789,(R Z7826 u64 64),Z3789,Z3789⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2095 57),(R Z6592 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z7305,(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R (R Z4352 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4854 u78 78) u115 115),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u90 Z1316 90),(R Z5808 u115 115),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u106 Z2380 106),(R Z6823 u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3351,(R (R Z7478 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z609,(R (R Z5024 u79 79) u115 115),Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6174,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2709,(R Z6970 u64 64),Z2709,Z2709⟩,⟨Z3637,Z7713,Z3637,Z3637⟩⟩,⟨⟨Z897,(R Z5446 u91 91),Z897,Z897⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),(R Z7237 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3858⟩,⟨⟨Z1102,(R (R Z5642 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2189,(R Z6650 u64 64),Z2189,Z2189⟩,⟨Z3076,(R Z7359 u111 111),Z3076,Z3076⟩,(R (R Z4461 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4608,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z5678,Z1137,Z1137⟩,⟨Z2242,(R (R Z6708 u64 64) u111 111),Z2242,Z2242⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7395 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z306,(R (R Z4894 u78 78) u115 115),Z306,Z306⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5865 u115 115),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u112 Z2499 112),Z6865,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3446,(R Z7587 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z5116 u32 32) u96 96),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u106 Z1755 106),Z6253,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2738 117),Z7018,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3721,(R Z7760 u111 111),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z982 4),Z5526,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1977,Z6493,Z1977,Z1977⟩,⟨(R Z2909 u104 104),Z7268,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1180,Z5717,Z1180,Z1180⟩,⟨Z2296,(R Z6763 u64 64),Z2296,Z2296⟩,⟨(R Z3234 u64 64),(R Z7438 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4964 u79 79) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1496,Z5998,Z1496,Z1496⟩,⟨Z2581,Z6906,Z2581,Z2581⟩,⟨Z3527,(R Z7657 u111 111),Z3527,Z3527⟩⟩,⟨⟨Z720,(R (R Z5222 u32 32) u96 96),Z720,Z720⟩,⟨(R u4 Z1825 4),Z6306,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z7184,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3754,(R (R Z7807 u64 64) u104 104),Z3754,Z3754⟩⟩,⟨⟨Z1023,(R (R Z5595 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2031,Z6549,Z2031,Z2031⟩,⟨(R u121 Z2940 121),(R Z7290 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4835 u32 32) u78 78) u96 96),Z175,Z175⟩,⟨(R Z1229 u96 96),(R Z5746 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2346,(R Z6790 u111 111),Z2346,Z2346⟩,⟨(R u112 Z3298 112),(R Z7460 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R Z4993 u79 79),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨Z1565,Z6062,Z1565,Z1565⟩,⟨Z2667,Z6936,Z2667,Z2667⟩,⟨Z3591,(R Z7682 u111 111),Z3591,Z3591⟩⟩,⟨⟨Z811,Z5312,Z811,Z811⟩,⟨(R u53 Z1874 53),Z6358,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z7220,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3803,(R Z7835 u104 104),Z3803,Z3803⟩⟩,⟨⟨Z1076,(R (R Z5623 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6606 u104 104),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3012 57),Z7332,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4421 u32 32) u96 96)⟩⟩,⟨⟨⟨Z249,(R Z4858 u78 78),Z249,Z249⟩,⟨(R u90 Z1325 90),Z5816,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2412,Z6831,Z2412,Z2412⟩,⟨Z3357,(R Z7485 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z646 u73 73) u78 78) u79 79),(R Z5028 u79 79),(R (R (R Z646 u73 73) u78 78) u79 79),(R (R (R Z646 u73 73) u78 78) u79 79)⟩,⟨(R u1 Z1668 1),Z6194,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2715 u115 115),(R Z6976 u104 104),(R Z2715 u115 115),(R Z2715 u115 115)⟩,⟨Z3644,(R (R Z7722 u64 64) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z5483 u91 91) u115 115),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1935,Z6418,Z1935,Z1935⟩,⟨(R u117 Z2846 117),Z7244,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3862⟩,⟨⟨Z1114,(R (R (R Z5646 u32 32) u96 96) u115 115),Z1114,Z1114⟩,⟨Z2198,(R (R Z6662 u104 104) u111 111),Z2198,Z2198⟩,⟨Z3095,(R Z7367 u111 111),Z3095,Z3095⟩,(R (R Z4467 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4732,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1158,Z5686,Z1158,Z1158⟩,⟨(R (R Z2264 u42 42) u48 48),Z6719,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3180 u64 64),Z7407,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4901 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5869,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6874,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3467,(R Z7604 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z708,(R (R Z5123 u32 32) u96 96),Z708,Z708⟩,⟨Z1782,Z6266,Z1782,Z1782⟩,⟨(R u117 Z2742 117),(R (R Z7024 u104 104) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R Z7765 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z989 4),Z5538,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,Z6514,Z1986,Z1986⟩,⟨(R u57 Z2917 57),(R Z7275 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4810 u78 78) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1195,Z5722,Z1195,Z1195⟩,⟨Z2308,Z6769,Z2308,Z2308⟩,⟨Z3244,(R Z7443 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z365 68),(R Z4975 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1508,Z6014,Z1508,Z1508⟩,⟨Z2598,Z6913,Z2598,Z2598⟩,⟨Z3543,Z7665,Z3543,Z3543⟩⟩,⟨⟨Z724,(R (R Z5239 u32 32) u96 96),Z724,Z724⟩,⟨(R u4 Z1833 4),Z6318,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),Z7190,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3775,(R Z7814 u64 64),Z3775,Z3775⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2042,(R Z6557 u111 111),Z2042,Z2042⟩,⟨(R u121 Z2944 121),Z7296,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4175⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4840 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1233 u96 96),Z5792,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2357,Z6802,Z2357,Z2357⟩,⟨(R u112 Z3307 112),(R Z7465 u111 111),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5001 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1569,(R Z6078 u104 104),Z1569,Z1569⟩,⟨Z2673,Z6942,Z2673,Z2673⟩,⟨Z3596,(R (R Z7686 u64 64) u111 111),Z3596,Z3596⟩⟩,⟨⟨Z859,(R (R (R Z5432 u32 32) u91 91) u96 96),Z859,Z859⟩,⟨(R u53 Z1891 53),Z6374,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R Z7226 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3826,(R (R (R Z7841 u64 64) u104 104) u111 111),Z3826,Z3826⟩⟩,⟨⟨Z1088,(R (R Z5628 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6622,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3026 121),Z7339,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨Z257,(R Z4873 u78 78),Z257,Z257⟩,⟨(R (R u90 Z1336 90) u122 122),Z5835,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2416,(R Z6842 u104 104),Z2416,Z2416⟩,⟨Z3375,Z7499,Z3375,Z3375⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5047 u79 79) u115 115),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1706,Z6214,Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z6981 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3675,(R (R Z7731 u64 64) u111 111),Z3675,Z3675⟩⟩,⟨⟨Z938,(R Z5507 u91 91),Z938,Z938⟩,⟨Z1945,Z6442,Z1945,Z1945⟩,⟨Z2869,Z7250,Z2869,Z2869⟩,Z3874⟩,⟨⟨Z1119,(R (R Z5650 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2215,Z6674,Z2215,Z2215⟩,⟨(R Z3099 u122 122),Z7375,(R Z3099 u122 122),(R Z3099 u122 122)⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1125,Z5657,Z1125,Z1125⟩,⟨Z2235,(R Z6690 u111 111),Z2235,Z2235⟩,⟨Z3105,(R Z7386 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4880 u78 78),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1349,(R Z5856 u115 115),Z1349,Z1349⟩,⟨Z2421,Z6852,Z2421,Z2421⟩,⟨Z3385,Z7574,Z3385,Z3385⟩⟩,⟨⟨Z661,(R (R Z5060 u32 32) u96 96),Z661,Z661⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨(R u53 Z2728 53),(R Z6991 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3686,Z7750,Z3686,Z3686⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z5513 u32 32) u96 96),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1968,Z6454,Z1968,Z1968⟩,⟨Z2894,Z7255,Z2894,Z2894⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4742 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1167,(R Z5698 u115 115),Z1167,Z1167⟩,⟨(R u106 Z2271 106),(R Z6730 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3205 u122 122),Z7425,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4920 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1472,Z5954,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6880 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3475,Z7639,Z3475,Z3475⟩⟩,⟨⟨Z713,Z5139,Z713,Z713⟩,⟨Z1813,(R Z6282 u111 111),Z1813,Z1813⟩,⟨(R u117 Z2748 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3735,(R Z7788 u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z1006 68),Z5575,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2022,(R Z6532 u64 64),Z2022,Z2022⟩,⟨(R u57 Z2928 57),(R (R Z7282 u64 64) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R Z4071 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1209,Z5730,Z1209,Z1209⟩,⟨Z2320,Z6782,Z2320,Z2320⟩,⟨(R Z3261 u111 111),(R Z7450 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4983 u32 32) u79 79) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u90 Z1531 90),(R Z6028 u64 64),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2610 u122 122),Z6923,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3577,(R Z7672 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z5245 u32 32) u96 96),Z758,Z758⟩,⟨(R u68 Z1848 68),Z6336,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),Z7195,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3784,Z7823,Z3784,Z3784⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2055 u48 48),(R Z6566 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2999,(R Z7301 u104 104),Z2999,Z2999⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4850 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5804,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u112 Z2376 112),Z6818,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3337,(R Z7475 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z600,(R Z5010 u79 79),Z600,Z600⟩,⟨Z1594,Z6094,Z1594,Z1594⟩,⟨Z2684,Z6966,Z2684,Z2684⟩,⟨Z3632,(R Z7704 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z890 u26 26),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),Z7234,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3835,(R Z7851 u64 64),Z3835,Z3835⟩⟩,⟨⟨Z1098,(R (R Z5639 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6638,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨Z3072,(R Z7350 u111 111),Z3072,Z3072⟩,(R (R Z4456 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4552,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1129,Z5661,Z1129,Z1129⟩,⟨Z2239,(R Z6700 u64 64),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7392 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z301,(R Z4890 u78 78),Z301,Z301⟩,⟨Z1394,Z5861,Z1394,Z1394⟩,⟨(R u112 Z2492 112),(R Z6860 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3427,(R Z7582 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z668,(R Z5093 u91 91),Z668,Z668⟩,⟨(R u106 Z1746 106),Z6238,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2735 53),Z7005,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,(R Z7757 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5518 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1974 u104 104),(R Z6482 u111 111),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7262 u111 111),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4748 u78 78) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z5705,Z1177,Z1177⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6754,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3211,(R Z7431 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4954 u79 79) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1485,Z5986,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R Z7646 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z717,(R (R (R Z5209 u32 32) u91 91) u96 96),Z717,Z717⟩,⟨(R Z1817 u115 115),Z6294,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2753,Z7178,Z2753,Z2753⟩,⟨Z3741,(R Z7803 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6542,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2937 121),(R Z7287 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4100 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1218,Z5740,Z1218,Z1218⟩,⟨(R Z2342 u111 111),Z6786,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u112 Z3293 112),Z7457,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z514,(R (R (R Z4988 u32 32) u79 79) u96 96),Z514,Z514⟩,⟨(R (R Z1550 u78 78) u96 96),Z6042,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2635,(R Z6931 u64 64),Z2635,Z2635⟩,⟨Z3585,(R (R Z7677 u64 64) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z5264,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u68 Z1864 68),(R Z6348 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2785 117),Z7200,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3791,(R Z7827 u111 111),Z3791,Z3791⟩⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2100 57),Z6594,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3003 57),(R Z7306 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨Z225,(R Z4855 u78 78),Z225,Z225⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5811,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6825,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3352,Z7479,Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z5025 u79 79),Z615,Z615⟩,⟨(R (R Z1603 u79 79) u96 96),Z6182,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2710,Z6971,Z2710,Z2710⟩,⟨Z3639,Z7714,Z3639,Z3639⟩⟩,⟨⟨(R u90 Z899 90),(R Z5452 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1917 117),Z6409,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2834 117),Z7241,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3859⟩,⟨⟨Z1105,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1105,Z1105⟩,⟨Z2191,(R Z6652 u64 64),Z2191,Z2191⟩,⟨Z3083,Z7360,Z3083,Z3083⟩,(R (R Z4463 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4612,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z5681,Z1146,Z1146⟩,⟨Z2250,(R Z6710 u64 64),Z2250,Z2250⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7396 u64 64) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z317,(R (R Z4895 u78 78) u115 115),Z317,Z317⟩,⟨(R Z1419 u32 32),(R Z5866 u115 115),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6870 u104 104),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3456,(R Z7599 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z678 u10 10),(R (R Z5118 u32 32) u96 96),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R Z1761 u66 66),Z6254,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u117 Z2739 117),(R Z7019 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3722,(R Z7762 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z984 4),Z5528,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1978,Z6494,Z1978,Z1978⟩,⟨(R Z2910 u104 104),(R Z7269 u111 111),(R Z2910 u104 104),(R Z2910 u104 104)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4773 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1181,Z5719,Z1181,Z1181⟩,⟨Z2297,Z6764,Z2297,Z2297⟩,⟨(R Z3235 u64 64),Z7440,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1498,Z6002,Z1498,Z1498⟩,⟨Z2582,Z6907,Z2582,Z2582⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩,⟨⟨Z721,(R (R Z5235 u32 32) u96 96),Z721,Z721⟩,⟨(R u4 Z1827 4),Z6309,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2757 53),(R Z7185 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3756,(R Z7809 u111 111),Z3756,Z3756⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2033,Z6550,Z2033,Z2033⟩,⟨(R u121 Z2941 121),(R (R Z7291 u64 64) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4143⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1230 u96 96),Z5748,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2347 u111 111),Z6791,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3301,Z7461,Z3301,Z3301⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4994 u79 79),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1566,Z6068,Z1566,Z1566⟩,⟨Z2668,Z6937,Z2668,Z2668⟩,⟨Z3593,Z7683,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z6361,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),(R Z7221 u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3806,(R (R Z7837 u104 104) u111 111),Z3806,Z3806⟩⟩,⟨⟨Z1077,(R (R Z5624 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6610,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),Z7334,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨Z250,(R Z4868 u78 78),Z250,Z250⟩,⟨(R u90 (R u74 Z1326 74) 90),Z5826,(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨Z2413,Z6835,Z2413,Z2413⟩,⟨Z3359,(R Z7486 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u79 79),(R Z5032 u79 79),(R (R (R Z647 u73 73) u78 78) u79 79),(R (R (R Z647 u73 73) u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u115 115),Z6978,(R Z2716 u115 115),(R Z2716 u115 115)⟩,⟨Z3645,Z7723,Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5486 u91 91),Z917,Z917⟩,⟨Z1937,Z6422,Z1937,Z1937⟩,⟨(R u117 Z2847 117),(R Z7245 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3866⟩,⟨⟨Z1116,(R (R Z5647 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2207,(R Z6666 u104 104),Z2207,Z2207⟩,⟨Z3096,(R Z7369 u64 64),Z3096,Z3096⟩,(R (R Z4468 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,(R Z5693 u115 115),Z1160,Z1160⟩,⟨(R (R Z2265 u42 42) u48 48),Z6721,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3181 u64 64),Z7409,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z330,(R Z4902 u78 78),Z330,Z330⟩,⟨Z1447,Z5871,Z1447,Z1447⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6875 u111 111),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3469,(R Z7617 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z709,(R (R Z5124 u32 32) u96 96),Z709,Z709⟩,⟨Z1787,(R Z6270 u104 104),Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R (R Z7026 u64 64) u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7766 u111 111),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z990 4),Z5555,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,Z6518,Z1995,Z1995⟩,⟨(R u57 Z2918 57),Z7276,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4811 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1203 u32 32),Z5723,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2313,Z6775,Z2313,Z2313⟩,⟨Z3246,Z7444,Z3246,Z3246⟩⟩,⟨⟨(R u68 Z366 68),(R Z4977 u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1509,Z6016,Z1509,Z1509⟩,⟨Z2599,(R Z6914 u111 111),Z2599,Z2599⟩,⟨Z3546,(R Z7666 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z725,(R (R Z5241 u32 32) u96 96),Z725,Z725⟩,⟨(R u4 Z1834 4),Z6322,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),Z7191,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3776,(R Z7818 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2046,(R Z6558 u111 111),Z2046,Z2046⟩,⟨(R (R u121 Z2945 121) u122 122),Z7297,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4179⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4841 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1234 u96 96),Z5793,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2358,Z6814,Z2358,Z2358⟩,⟨(R Z3312 u96 96),Z7466,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5003 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1570,Z6082,Z1570,Z1570⟩,⟨Z2677,(R Z6943 u111 111),Z2677,Z2677⟩,⟨Z3599,Z7693,Z3599,Z3599⟩⟩,⟨⟨Z864,(R (R (R Z5434 u32 32) u91 91) u96 96),Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z6378 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),Z7227,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3827,(R Z7843 u111 111),Z3827,Z3827⟩⟩,⟨⟨Z1090,(R (R Z5629 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6626 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u121 Z3028 121),(R Z7340 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨Z258,(R Z4874 u78 78),Z258,Z258⟩,⟨Z1343,Z5836,Z1343,Z1343⟩,⟨Z2417,Z6844,Z2417,Z2417⟩,⟨Z3376,(R Z7519 u111 111),Z3376,Z3376⟩⟩,⟨⟨Z654,(R (R Z5048 u79 79) u115 115),Z654,Z654⟩,⟨Z1712,Z6218,Z1712,Z1712⟩,⟨(R u53 Z2722 53),Z6983,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3677,(R Z7732 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z944,(R Z5508 u91 91),Z944,Z944⟩,⟨Z1947,(R Z6446 u64 64),Z1947,Z1947⟩,⟨Z2878,(R Z7251 u104 104),Z2878,Z2878⟩,Z3875⟩,⟨⟨Z1121,(R (R Z5651 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2223,(R Z6678 u111 111),Z2223,Z2223⟩,⟨(R Z3100 u122 122),Z7379,(R Z3100 u122 122),(R Z3100 u122 122)⟩,(R Z4496 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24733 ok24733)
