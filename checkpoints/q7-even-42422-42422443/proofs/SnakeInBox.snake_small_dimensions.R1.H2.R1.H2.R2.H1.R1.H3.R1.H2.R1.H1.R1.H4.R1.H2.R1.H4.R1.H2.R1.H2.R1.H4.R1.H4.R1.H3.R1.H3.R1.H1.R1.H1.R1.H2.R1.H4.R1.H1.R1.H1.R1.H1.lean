import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37034 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211543) (lf 107761535320076) (lf 90117)) (node (lf 1368103) (lf 123154228576310) (lf 101166076067876) (lf 1368103)) (node (lf 55530505150531) (lf 737310) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563297027211302) (lf 8412724217184495861838) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384601) (lf 3227975) (lf 693636807732150292) (lf 1384601)) (node (lf 103915728511147) (lf 1035945570965700694) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 125355869110316) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 16845488142) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3506547) (lf 7674539171474529533974) (lf 11879456909)) (node (lf 797232803100295312) (lf 1135002771930857500) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132506252353741) (lf 13690830902) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 15235055652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537051025421) (lf 245767) (lf 7010609509406131847194) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 139646433181724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 138552156323916) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 6493893502061884063756) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204359) (lf 3227941) (lf 5903633721598635327502) (lf 1204359)) (node (lf 7046766631) (lf 1080966174076698682) (lf 7010609516003201613862) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 1144026463994478622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1144052852273938522) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476885643) (lf 3342673) (lf 738678302235164692) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 1035953267681312868) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 11677384750) (lf 15906480325) (lf 15906480325)) (node (lf 8389501005) (lf 1022401787874983958) (lf 8389501005) (lf 8389501005))) (node (node (lf 29139004465171) (lf 3359103) (lf 6936723451720333836310) (lf 29139004465171)) (node (lf 12550824099) (lf 139646432886812) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1135024762163740726) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 1022420481317765168) (lf 811059) (lf 811059))) (node (node (lf 34636696870935) (lf 927836090164428844) (lf 6789140497428692369440) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 1144050653250650140) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114521807) (lf 138552827412566) (lf 17114521807) (lf 17114521807)) (node (lf 1711436586065756268) (lf 5682272791614206427148) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1105927) (lf 3522863) (lf 7231817309306648477710) (lf 1105927)) (node (lf 15637881001) (lf 16107217008) (lf 7674692312553558081592) (lf 15637881001)) (node (lf 5436416069) (lf 126450683035678) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404841) (lf 9298276032309361573990) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 3539291) (lf 828753594659684372) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 1135043454465704056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 139649654702126) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 1022418280818081818) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 8925921308) (lf 7305793441184017317910) (lf 2214797335)) (node (lf 101167217918116) (lf 16107044892) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564384979) (lf 126456320278586) (lf 14564384979) (lf 14564384979)) (node (lf 8121131061) (lf 1022431477239513148) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164884619280) (lf 918829990421299246) (lf 7674674284960909033504) (lf 10625756950164884619280)) (node (lf 139100905971885) (lf 1116988373152940062) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101272273) (lf 131956697071716) (lf 15101272273) (lf 15101272273)) (node (lf 1148555360443678910) (lf 6493974566855176880140) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 598033) (lf 3359035) (lf 7674593210272011567118) (lf 598033)) (node (lf 12550758539) (lf 1080976069681348684) (lf 114361960628286) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1135043453861691422) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 1022431474018287628) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3211625) (lf 12751192084) (lf 1187857)) (node (lf 8781505959783715618958) (lf 138546786844700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 131953475846196) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 1022425977802244128) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 123151744991239) (lf 7674566195271317061658) (lf 1269787)) (node (lf 66524279136297) (lf 1008919572671741980) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 1135009369000984634) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 15235334214) (lf 16712130791) (lf 16712130791))) (node (node (lf 29140078338083) (lf 98964972716084) (lf 7674737335355692335136) (lf 29140078338083)) (node (lf 69823216607263) (lf 117653515976734) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280644) (lf 8855365009061525962828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244301) (lf 6936768482219049484300) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 127552744914956) (lf 548871)) (node (lf 88859811084653856798556166) (lf 136348368306230) (lf 107763145932836) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 16107044894) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 9150621001731984375886) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 3440973) (lf 891795194289242132) (lf 1138699)) (node (lf 103915460059277) (lf 1135024762768031830) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124496039062568972) (lf 138550008840236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 124805575901204) (lf 2056395) (lf 2056395))) (node (node (lf 14027202705) (lf 3424633) (lf 6936696430122569564182) (lf 14027202705)) (node (lf 1080961229026295952) (lf 1035926877187244060) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 15033172022) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 1130506871703568422) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 33537050976269) (lf 123151745007621) (lf 103364428267546) (lf 33537050976269)) (node (lf 105016045559979) (lf 1117015860944044060) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547387064394) (lf 123159127523406) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 136905708208312) (lf 78074720927756) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1335443) (lf 3211559) (lf 6936651389728249266190) (lf 1335443)) (node (lf 3825606697) (lf 13691297868) (lf 114360350015526) (lf 3825606697)) (node (lf 127008023044291) (lf 1035941170838618142) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 9372063005305799114848) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143965709) (lf 3490135) (lf 846764694902669332) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 1117018060839911524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1022418280549646358) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 6936768487716607623190) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 102260621656092) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777875) (lf 1135030259721961526) (lf 1777875) (lf 1777875)) (node (lf 2023651) (lf 15235153968) (lf 2023651) (lf 2023651))) (node (node (lf 10551816850933027127318) (lf 1026915281966759980) (lf 8560027928508030550048) (lf 10551816850933027127318)) (node (lf 33539064504349) (lf 11543085086) (lf 33539064504349) (lf 33539064504349)) (node (lf 17047486670) (lf 15435874394) (lf 17047486670) (lf 17047486670)) (node (lf 14020088513050675347516) (lf 82472767504396) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 581639) (lf 3309873) (lf 84671925010446) (lf 581639)) (node (lf 3959791659) (lf 16912523388) (lf 108863999754296) (lf 3959791659)) (node (lf 7047094345) (lf 139646433181726) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388457) (lf 124803965157388) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863667727) (lf 3473761) (lf 846773490995822612) (lf 43433863667727)) (node (lf 105015240155303) (lf 3624124444) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198023) (lf 837768490630168628) (lf 13893198023) (lf 13893198023)) (node (lf 7449927759) (lf 936833391532834842) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410069) (lf 229381) (lf 108861718052886) (lf 3825410069)) (node (lf 34638441930791) (lf 927853678659469340) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 139650460008506) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 15235252284) (lf 2023543) (lf 2023543))) (node (node (lf 15033704600) (lf 1008901982968873006) (lf 7010609512704666730528) (lf 15033704600)) (node (lf 138551150198956) (lf 837768490630152222) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 131956831289446) (lf 15101206689) (lf 15101206689)) (node (lf 3326211) (lf 7231844329804901122060) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1106053) (lf 3506491) (lf 96766553096206) (lf 1106053)) (node (lf 26941055131661) (lf 963883578881130574) (lf 8560226106682844512324) (lf 26941055131661)) (node (lf 6107537483) (lf 95669054717996) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 16845471756) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 3391851) (lf 1044949469739221012) (lf 5435957263)) (node (lf 62125695688745) (lf 837764092583575580) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 8412634130898297126964) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 15235022880) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 125353386082332) (lf 7674584209669826576410) (lf 50031738740763)) (node (lf 136901614280857) (lf 1144027563506122780) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900403601495359512) (lf 8855464078357723643962) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 13959454800) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274378863047984037892) (lf 1080962875541815348) (lf 8560226086891635212320) (lf 88255274378863047984037892)) (node (lf 17047216314) (lf 12482723870) (lf 17047216314) (lf 17047216314)) (node (lf 130307766132901) (lf 9150548943038434689100) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211535) (lf 6936804511016068513804) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3408159) (lf 747675606019375118) (lf 286739)) (node (lf 8486285992611741450374) (lf 12483338298) (lf 127554355527716) (lf 8486285992611741450374)) (node (lf 15369609413) (lf 927853678659469342) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 8855473100950141190230) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812062219) (lf 3359055) (lf 720660604922314772) (lf 1812062219)) (node (lf 103915728511117) (lf 136348368306266) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980293) (lf 9371864818334892130348) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 124807186710548) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3219847) (lf 7674566193072293806102) (lf 1812111379)) (node (lf 3959857203) (lf 442396) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 16643981366) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 1022425978204897318) (lf 974965) (lf 974965))) (node (node (lf 10478020867438799912972) (lf 783720902088310828) (lf 7969849208440028119066) (lf 10478020867438799912972)) (node (lf 103916399583387) (lf 1117018059967332380) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 138552290541646) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1024123) (lf 792710503452540940) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3375405) (lf 7674521152677973508110) (lf 1089541)) (node (lf 11879653543) (lf 1089626) (lf 103365904662576) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 1144027563506122782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 9371981942711529554020) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 972865486348091412) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 1080990363332509798) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551566) (lf 117659421818926) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906676941) (lf 1044959918186889238) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517438318590189256710) (lf 125353386082309) (lf 6936804516513626652694) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 1144016568389681180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14497235140) (lf 1135039055815114806) (lf 14497235140) (lf 14497235140)) (node (lf 2056403) (lf 1022425979412856888) (lf 2056403) (lf 2056403))) (node (node (lf 18144022470681) (lf 1135001673023848492) (lf 91270202834976) (lf 18144022470681)) (node (lf 68723570860061) (lf 1135001672419213342) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287299617) (lf 17046683738) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141422) (lf 6936669403027247153164) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1630343) (lf 3506485) (lf 6936696425724523053070) (lf 1630343)) (node (lf 11745468587) (lf 17046683655) (lf 127555697705016) (lf 11745468587)) (node (lf 14564270279) (lf 1080989262411497502) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803241) (lf 1022407284762116108) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 96216999387275) (lf 3391845) (lf 972878680487821332) (lf 96216999387275)) (node (lf 131403519221903) (lf 113254932398108) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8264979113515059462196) (lf 16040714383) (lf 16040714383)) (node (lf 7449731119) (lf 15234973722) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 112159112134684) (lf 127553416003606) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 1026932871938015260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 9298086856935755857978) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 15235268670) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 1135002772535476270) (lf 7231979448788838760480) (lf 2617548835)) (node (lf 34638576148511) (lf 963869282075574302) (lf 34638576148511) (lf 34638576148511)) (node (lf 843875) (lf 136355548954736) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 87970325725196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3178821) (lf 103363622961166) (lf 1646727)) (node (lf 33538393350157) (lf 1026933973664432206) (lf 114362497499206) (lf 33538393350157)) (node (lf 13893214411) (lf 9371756731943835041836) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1022405085873045518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3285391) (lf 5903651740395191353366) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 963864884028997660) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 9150611980239078457396) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992432) (lf 1022418281489170468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12483518602) (lf 136347495137287) (lf 91269800181786) (lf 12483518602)) (node (lf 1116994424494424216) (lf 1117010363385823260) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384969) (lf 9298276008120105762874) (lf 14564384969) (lf 14564384969)) (node (lf 66528305946681) (lf 15235481688) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125906229436579) (lf 1089590) (lf 6789149506826970382372) (lf 125906229436579)) (node (lf 4765294659) (lf 1008908577555300382) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 8412724216084984234060) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3326223) (lf 7010609501709550452748) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 855761998686879758) (lf 1204357)) (node (lf 1384489) (lf 963872583764852794) (lf 7231952430489609371686) (lf 1384489)) (node (lf 56630687948871) (lf 1035940071326973982) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 1080987063388209242) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3490127) (lf 855768595756695572) (lf 13624254603)) (node (lf 130304812884133) (lf 1035951068523839584) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 9372080991117006307372) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 124809065988116) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 3441021) (lf 6125057705276382412822) (lf 14161207443)) (node (lf 3959840787) (lf 6040240156) (lf 3959840787) (lf 3959840787)) (node (lf 5839151123) (lf 1144026463994478646) (lf 5839151123) (lf 5839151123)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 18144022421519) (lf 11543085061) (lf 8560226083593100328986) (lf 18144022421519)) (node (lf 102816351084699) (lf 1135033558256893980) (lf 102816351084699) (lf 102816351084699)) (node (lf 16913268940) (lf 125358687682646) (lf 16913268940) (lf 16913268940)) (node (lf 2072827) (lf 882782497342128140) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3522861) (lf 6493947546356924235790) (lf 565253)) (node (lf 12416524453) (lf 15301640199) (lf 114361021104176) (lf 12416524453)) (node (lf 4899528773) (lf 1117010363385823262) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 9372063007504822370404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552868493) (lf 3391835) (lf 855774093314916372) (lf 112711552868493)) (node (lf 34637770711055) (lf 1135033558861054054) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448523) (lf 126455514972206) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 1022407285701640218) (lf 15906480301) (lf 15906480301))) (node (node (lf 117657945956486) (lf 94567060045852) (lf 7010609507207108591638) (lf 117657945956486)) (node (lf 103915996995749) (lf 737308) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 117660227125306) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 12348842040) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777241) (lf 95666571755566) (lf 96767761055776) (lf 53328528777241)) (node (lf 68723570745373) (lf 918829986595848222) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401054597152) (lf 136354475212896) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 14093884496544902529086) (lf 8559982881516640485388) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598023) (lf 3522871) (lf 7969714093854136991758) (lf 598023)) (node (lf 11745452195) (lf 112159112249420) (lf 114361826410556) (lf 11745452195)) (node (lf 15638012101) (lf 1135033558256893982) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 1022418279878557708) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 927820697673220230) (lf 3408231) (lf 12616957972) (lf 927820697673220230)) (node (lf 7010555477762724118670) (lf 125351036698652) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412365) (lf 12080332852) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194287) (lf 1022413883174158368) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 117656804573212) (lf 6936696432321592819738) (lf 12416458905)) (node (lf 1515577) (lf 1135019264605519900) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 9298122885732774887482) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798679) (lf 16845930564) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476983971) (lf 12080701492) (lf 104464342564896) (lf 11476983971)) (node (lf 69823216705567) (lf 1144013269854748702) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 139654620758136) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 6494001588452941152268) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3293509) (lf 8560226076996030562318) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 1135020364721520718) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 113261241024556) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 1022431474152505358) (lf 1941707) (lf 1941707))) (node (node (lf 10805715087) (lf 3482023) (lf 6936669408524805292054) (lf 10805715087)) (node (lf 132503030849705) (lf 1116987273641295900) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595529) (lf 927843783054671926) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 1022425978070679588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 138546786828295) (lf 6936804518712649908250) (lf 18143888236557)) (node (lf 34638710399019) (lf 126450683035676) (lf 34638710399019) (lf 34638710399019)) (node (lf 136903762043081) (lf 123158993305676) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466033208) (lf 5534662810227242549260) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412490009117514285188) (lf 113258757996598) (lf 91270471270436) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 1144016568389681182) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 8855473095452583051340) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7231979437793722482700) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 108861046964236) (lf 548869)) (node (lf 56628003282983) (lf 125353251864630) (lf 7674692301558441803812) (lf 56628003282983)) (node (lf 55530505183301) (lf 15033171998) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 9371954909019137376334) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646745) (lf 3260743) (lf 720658405899026452) (lf 1646745)) (node (lf 97318390292621) (lf 1080981567239487574) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 126455380754476) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958059) (lf 124804636262420) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3252619) (lf 84672461881366) (lf 14026940557)) (node (lf 1080961229026328744) (lf 98959670804508) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178579089) (lf 13825065014) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 16845668388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18143888187405) (lf 1105950) (lf 7231970438291049119770) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 1026943867054456860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711884953) (lf 139651667968076) (lf 16711884953) (lf 16711884953)) (node (lf 136904835801273) (lf 6789041407241773760524) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204363) (lf 3260709) (lf 6124994650483552600078) (lf 1204363)) (node (lf 3288670245) (lf 1116994971095728186) (lf 103365233573926) (lf 3288670245)) (node (lf 118211393167559) (lf 963883575726948382) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 8486529217773582450784) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3408215) (lf 747685501624123412) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 1080989263820882020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758931085) (lf 918829986595913774) (lf 13758931085) (lf 13758931085)) (node (lf 8389500973) (lf 1022405086409916438) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 3383707) (lf 7010510428015306260502) (lf 29139004497941)) (node (lf 12550824083) (lf 12482723868) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 123151745499190) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 1022431476434206768) (lf 679987) (lf 679987))) (node (node (lf 34636696870927) (lf 963864887183458348) (lf 6936714450018637217824) (lf 34636696870927)) (node (lf 9224227823600260169882) (lf 1144052852273938460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139653010866382) (lf 139652339056726) (lf 139653010866382) (lf 139653010866382)) (node (lf 14020088513050675347516) (lf 5903633720499123699724) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 122887) (lf 3211569) (lf 7305604285601620901902) (lf 122887)) (node (lf 1400875) (lf 16644087928) (lf 103366441533496) (lf 1400875)) (node (lf 5973286981) (lf 131948912263198) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915945) (lf 9372063008604333998182) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171471) (lf 3318163) (lf 855775192826560532) (lf 1171471)) (node (lf 97318524510375) (lf 1144052852743716988) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730831) (lf 1116988373153300526) (lf 16040730831) (lf 16040730831)) (node (lf 7584211023) (lf 1022420479841370138) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 9060139036) (lf 7674728322658879438870) (lf 3825410071)) (node (lf 103366241173668) (lf 16643981340) (lf 103366241173668) (lf 103366241173668)) (node (lf 14564384967) (lf 131953878499386) (lf 14564384967) (lf 14564384967)) (node (lf 8389566565) (lf 1022435875286089788) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756950164750401552) (lf 927837189676056622) (lf 7969822190140798730272) (lf 10625756950164750401552)) (node (lf 103916332548268) (lf 1135002771930857502) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101206689) (lf 136354743648356) (lf 15101206689) (lf 15101206689)) (node (lf 3162371) (lf 6789122472035066576908) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335897) (lf 3391803) (lf 91268994875406) (lf 335897)) (node (lf 6862972516324592599178) (lf 1117004866700378188) (lf 118760007204926) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1144050653250650142) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022435872064864268) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 3260777) (lf 891820483057057812) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 139646432690204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 136351522422836) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 1022431475360464928) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437673631771) (lf 125351036682245) (lf 7969714100451206758426) (lf 32437673631771)) (node (lf 66524279136281) (lf 1080977167783411740) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 8855446063959214129210) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130775) (lf 16845946950) (lf 16712130775) (lf 16712130775))) (node (node (lf 55528357437477) (lf 1008905281503756340) (lf 7969885240535582031904) (lf 55528357437477)) (node (lf 140200551866543) (lf 6040240158) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 9150512914241415659596) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260685) (lf 7010555458514021908492) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 675618010907705358) (lf 155659)) (node (lf 88859811120682653817520134) (lf 138547391594550) (lf 8560226089090658467876) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 16643981342) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1117010363385856086) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1006739467) (lf 3457357) (lf 936831191234035732) (lf 1006739467)) (node (lf 103915728511141) (lf 123154228576346) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531337228) (lf 139649520484396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 124805710135316) (lf 2056363) (lf 2056363))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7010483406417541988374) (lf 7674638256168252850316)) (node (lf 1080961228892078224) (lf 1116991671687872540) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8265082710607389065360) (lf 15301640246) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 1022421580158320678) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10478020867438799962132) (lf 123151745007623) (lf 7231979445490303877146) (lf 10478020867438799962132)) (node (lf 105016045559963) (lf 1135030259721961500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547387064346) (lf 126457662455886) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1121531562716496056) (lf 693631310173995020) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7010438366023221690382) (lf 1597587)) (node (lf 7046832169) (lf 13825515598) (lf 118758396592166) (lf 7046832169)) (node (lf 127008023109831) (lf 1080977167783411742) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 9372081019704308629600) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42334217805837) (lf 3178841) (lf 855771894291628052) (lf 42334217805837)) (node (lf 1433647) (lf 1135032459349426276) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 9297996778346138517550) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177933) (lf 1022425977131155478) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 7010555464011580047382) (lf 10182836931263069331460)) (node (lf 33538930286613) (lf 1008908577555300380) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564352197) (lf 1144037459110920246) (lf 14564352197) (lf 14564352197)) (node (lf 2023635) (lf 16845766704) (lf 2023635) (lf 2023635))) (node (node (lf 10551816850933027127310) (lf 1035922481221517356) (lf 90170691190816) (lf 10551816850933027127310)) (node (lf 68723570860085) (lf 963864884028997662) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010866382) (lf 16107044954) (lf 139653010866382) (lf 139653010866382)) (node (lf 16980484285) (lf 5903651734897633214476) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1171591) (lf 3375413) (lf 6125039686479826386958) (lf 1171591)) (node (lf 3020251147) (lf 16912539772) (lf 8560226100085774745656) (lf 3020251147)) (node (lf 7047159881) (lf 1080987063388209182) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899593) (lf 1022399588180606988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81604190059559036492267526) (lf 3490145) (lf 11811553300) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 102258473943068) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197967) (lf 12080037940) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 1022431474957811738) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893717) (lf 1089564) (lf 8560226081394077073430) (lf 5972893717)) (node (lf 34638441930775) (lf 963882476215304220) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 9298077849736501100602) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 16845865020) (lf 8523817079) (lf 8523817079))) (node (node (lf 15033704592) (lf 1026916381478387758) (lf 7674692299359418548256) (lf 15033704592)) (node (lf 138551150149804) (lf 12080021534) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709622460577) (lf 136354877866086) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 7674566187574735667212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 3522875) (lf 7010591488410552565774) (lf 1187975)) (node (lf 24741897609229) (lf 963883579015348302) (lf 114362363281476) (lf 24741897609229)) (node (lf 5167996939) (lf 7895990184446622285868) (lf 5167996939) (lf 5167996939)) (node (lf 811083) (lf 124804099375118) (lf 811083) (lf 811083))) (node (node (lf 2214731789) (lf 3457387) (lf 13959299092) (lf 2214731789)) (node (lf 62125695688721) (lf 11543085084) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 9371864822732938641460) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 16845635616) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 102264984453258) (lf 126452897726492) (lf 90170288537626) (lf 102264984453258)) (node (lf 101716906541208) (lf 117653784674332) (lf 101716906541208) (lf 101716906541208)) (node (lf 103972048137830297584074776) (lf 9150611983537613340730) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1144050661371723990) (lf 15235416144) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 88255274414894044227608580) (lf 1116991672560844852) (lf 114359947362336) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 927843783054671902) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 9298122895628379537484) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244303) (lf 7010591487311040937996) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 792711602964168718) (lf 548883)) (node (lf 1035920284480454790) (lf 12483354682) (lf 96768163708966) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 963882476215304222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 9150666042126304673878) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3408207) (lf 792718200033984532) (lf 9597722763)) (node (lf 130304812916909) (lf 138547391594586) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 7896134299634698403884) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 124807320944660) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812127763) (lf 3375485) (lf 7969714098252183502870) (lf 1812127763)) (node (lf 3557187603) (lf 112155286749212) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609772716176) (lf 16912449590) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958563) (lf 936839988602601510) (lf 958563) (lf 958563))) (node (node (lf 18144022454295) (lf 810742499852582956) (lf 104463939911706) (lf 18144022454295)) (node (lf 105015911276715) (lf 1135032458745249820) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843405) (lf 139651802185806) (lf 1843405) (lf 1843405)) (node (lf 1040507) (lf 828739301008375820) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3440941) (lf 82472901722126) (lf 106501)) (node (lf 12416524455) (lf 15033475168) (lf 104465416306736) (lf 12416524455)) (node (lf 8486466157489772093574) (lf 117653784674334) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 9150666049822886068324) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017453136398098436) (lf 3293529) (lf 1044923081459761172) (lf 81000834017453136398098436)) (node (lf 34637904994343) (lf 1080990363466727526) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758518798) (lf 11677679662) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 15906676909) (lf 15234940950) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 126452897726469) (lf 7010591492808599076886) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 13690830876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1135043453861691446) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1022431476971077688) (lf 2056371) (lf 2056371))) (node (node (lf 18144022470673) (lf 1144008872278605868) (lf 6936768493214165762080) (lf 18144022470673)) (node (lf 33538661785629) (lf 1144008871808172062) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556769360) (lf 125359358771296) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139271) (lf 3408183) (lf 7010483402019495477262) (lf 139271)) (node (lf 11611234467) (lf 17046757502) (lf 104466221613116) (lf 11611234467)) (node (lf 15638012103) (lf 1117018059967332382) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1022408384273760268) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198713999) (lf 3424613) (lf 12348489748) (lf 113811198713999)) (node (lf 105015105904807) (lf 117653515780124) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 112162266251316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194343) (lf 16845586458) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780631) (lf 113258623778844) (lf 6125039693076896153626) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 1035940071326973980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 963872580879171642) (lf 16577650887) (lf 16577650887)) (node (lf 8523800679) (lf 16845881406) (lf 8523800679) (lf 8523800679))) (node (node (lf 11208532131) (lf 98964972421172) (lf 7674701306558673305632) (lf 11208532131)) (node (lf 69823216705591) (lf 98962086723614) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 138554572243056) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 6936714439023520940044) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3195205) (lf 7969849201842958352398) (lf 1187973)) (node (lf 33538124849165) (lf 1080977169192976462) (lf 118760544075846) (lf 33538124849165)) (node (lf 13758980291) (lf 11543167020) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1022413881966198798) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 3375473) (lf 6051225692985136201750) (lf 5436088337)) (node (lf 97318524526761) (lf 94564040146972) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461164236816) (lf 9371972909123995729972) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 111225344864161882050265136) (lf 1022420480512458788) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 102264984453258) (lf 136348502523932) (lf 6789194537325686030362) (lf 102264984453258)) (node (lf 136351858360472) (lf 1135024762163740700) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711885015) (lf 113263388508236) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 16846094424) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99517413531813) (lf 1105974) (lf 6936723459416915230756) (lf 99517413531813)) (node (lf 13356277955) (lf 1080966172666970142) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 9371954907919625748556) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178773) (lf 7674692288364302270476) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 936826793187508238) (lf 1335429)) (node (lf 2751782949) (lf 102263507599418) (lf 7674674288259443916838) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 1080976068271767582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1135030259721961562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3178833) (lf 891797393312530452) (lf 10403045515)) (node (lf 130303739076749) (lf 1080987064797626464) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906513101) (lf 810743594062610478) (lf 15906513101) (lf 15906513101)) (node (lf 8389501029) (lf 127558583386132) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 3473789) (lf 6789140491931134230550) (lf 12013756563)) (node (lf 12550840499) (lf 131948911968284) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 1135020364117164086) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 15235072038) (lf 974931) (lf 974931))) (node (node (lf 34636831121431) (lf 11543814188) (lf 114359544709146) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 1117024657037197340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101255887) (lf 126458199326806) (lf 15101255887) (lf 15101255887)) (node (lf 2089211) (lf 936825693675880460) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3440943) (lf 6789095451536813932558) (lf 1155205)) (node (lf 15637749925) (lf 15301927012) (lf 118759067680816) (lf 15637749925)) (node (lf 5436416071) (lf 1135024762163740702) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 9372081021903331885156) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 774698310208405636) (lf 3440987) (lf 882795691481792532) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 131953073193006) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007367613317292) (lf 1022408385213284378) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117657878806662) (lf 95666437472284) (lf 103364159832086) (lf 117657878806662)) (node (lf 103916265447589) (lf 15033171996) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 12482986042) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1126035161941164210) (lf 15235219512) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 53328528777233) (lf 837765197128482862) (lf 6936804522011184791584) (lf 53328528777233)) (node (lf 103916399665325) (lf 963865983540641822) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843417) (lf 138553498501216) (lf 1843417) (lf 1843417)) (node (lf 17114783983) (lf 84671790792716) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 335877) (lf 3227961) (lf 87970459942926) (lf 335877)) (node (lf 12550791339) (lf 1026932871938015237) (lf 118759872987196) (lf 12550791339)) (node (lf 14564335817) (lf 1144040757645852702) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052579047833768) (lf 1022420478901846028) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842263877932630150) (lf 3424615) (lf 882809985133166612) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 126450682544156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434573) (lf 123157382692916) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 1022418281220735008) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 8926216220) (lf 7010483408616565243930) (lf 14563942553)) (node (lf 31339772813353) (lf 1144026463994478620) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1008908577555562554) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013854883) (lf 918833288956182580) (lf 7674728328156437577760) (lf 12013854883)) (node (lf 34638307647519) (lf 442398) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 139654889193596) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 7010510422517748121612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3342661) (lf 114358739402766) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 117656670388310) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 927853687049044106) (lf 117659287601196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941675) (lf 1022435872199081998) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 3359091) (lf 7010456384819777716246) (lf 11879456911)) (node (lf 132503030849681) (lf 1135001672419213340) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353743) (lf 102260621656118) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 1022431475628900388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537319477275) (lf 138547525812252) (lf 7010591495007622332442) (lf 33537319477275)) (node (lf 34638710399003) (lf 131948912263196) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 126457528238156) (lf 136903762043033) (lf 136903762043033)) (node (lf 113643491687329514818043960) (lf 5682236762817187397644) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8412526037914533249156) (lf 117656670355510) (lf 7010555471708161441828) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 13690830878) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 9150621000632472748108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 7674701295563557027852) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3277079) (lf 114358605185036) (lf 90119)) (node (lf 56628540203047) (lf 126452763508790) (lf 103365099356196) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 15301640222) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 8486529207877977800782) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1646761) (lf 3342663) (lf 828744798566531092) (lf 1646761)) (node (lf 103915460059301) (lf 1080981567373705302) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531386436) (lf 131952938975276) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859787) (lf 124804904730644) (lf 1859787) (lf 1859787))) (node (node (lf 11879587985) (lf 3375481) (lf 6493974572352735019030) (lf 11879587985)) (node (lf 8855234388183685070992) (lf 12080021532) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 14362001462) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 1022413883576811558) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537319477269) (lf 112159112134686) (lf 7674692296060883664922) (lf 33537319477269)) (node (lf 94905178124557991190806554) (lf 1035951066443415580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930329) (lf 117661569302606) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905708339416) (lf 7010402336126691033100) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1335435) (lf 3309861) (lf 6493929531958414721038) (lf 1335435)) (node (lf 3825541157) (lf 1135009369605242938) (lf 7231979452087373643814) (lf 3825541157)) (node (lf 127008023060679) (lf 113255738097694) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 9371972933313251541088) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 792721498568917012) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 1080989263955099748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480269) (lf 1116988373153005614) (lf 15906480269) (lf 15906480269)) (node (lf 7315497005) (lf 1022407285433204758) (lf 7315497005) (lf 7315497005))) (node (node (lf 83417800140907063963435012) (lf 3408255) (lf 7305658333195195957270) (lf 83417800140907063963435012)) (node (lf 837768498751226002) (lf 927843783054671900) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134467) (lf 136347495645238) (lf 14430134467) (lf 14430134467)) (node (lf 111830139851395718072385586) (lf 1022435874480783408) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636696838159) (lf 94566926204972) (lf 7010501426313609642016) (lf 34636696838159)) (node (lf 1548349) (lf 783720896249823262) (lf 1548349) (lf 1548349)) (node (lf 15034138830) (lf 15033172058) (lf 15034138830) (lf 15034138830)) (node (lf 1711436586065756220) (lf 6124994649384040972300) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 188423) (lf 3244337) (lf 7674539167076483022862) (lf 188423)) (node (lf 3154485291) (lf 16643981319) (lf 104465953177656) (lf 3154485291)) (node (lf 7047028805) (lf 136347495645214) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803301) (lf 124807187226684) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 43432789811215) (lf 3375457) (lf 11140382740) (lf 43432789811215)) (node (lf 105015240155307) (lf 94560953024540) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448463) (lf 8855473078959908634670) (lf 14027448463) (lf 14027448463)) (node (lf 7584210991) (lf 1130507970409906202) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972893719) (lf 102263507337244) (lf 107762206408726) (lf 5972893719)) (node (lf 103366442524836) (lf 16912449564) (lf 103366442524836) (lf 103366442524836)) (node (lf 16577667287) (lf 136351925076026) (lf 16577667287) (lf 16577667287)) (node (lf 8389566517) (lf 1044959920737026108) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805772432) (lf 963865986695086126) (lf 8560118000500578123808) (lf 10805772432)) (node (lf 1135011022429913260) (lf 1144009971319816222) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272273) (lf 138553766936676) (lf 15101272273) (lf 15101272273)) (node (lf 3195139) (lf 6936696424625011425292) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3440955) (lf 7010555459613533536270) (lf 598057)) (node (lf 1417261) (lf 1135019265209892940) (lf 127556100358206) (lf 1417261)) (node (lf 5302231115) (lf 1144052852273938462) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 1044959917515800588) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 3309929) (lf 13153894420) (lf 2214731791)) (node (lf 1450033) (lf 810742494416699420) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 138550545711156) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040714415) (lf 1022435873407041568) (lf 16040714415) (lf 16040714415))) (node (node (lf 50029859676187) (lf 125353251864604) (lf 87971265249306) (lf 50029859676187)) (node (lf 11511308765289616048152) (lf 1117005965339246620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 9298167921729048674362) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 1022435876628267088) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 1026919680013271092) (lf 108862389141536) (lf 55528894341157)) (node (lf 12819316910) (lf 123151745204254) (lf 12819316910) (lf 12819316910)) (node (lf 107598678076771388835266596) (lf 9371873843126332932172) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326221) (lf 7674638245168773726220) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3522845) (lf 693632409685622798) (lf 286731)) (node (lf 127005338443943) (lf 139647037456438) (lf 114360215797796) (lf 127005338443943)) (node (lf 15369543875) (lf 16912449566) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 9298167937122211463254) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812045835) (lf 3490125) (lf 972859988789870612) (lf 1812045835)) (node (lf 97318390243469) (lf 125353251864666) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432139) (lf 8855355984270085161004) (lf 14027432139) (lf 14027432139)) (node (lf 1663147) (lf 124806381305876) (lf 1663147) (lf 1663147))) (node (node (lf 1204243) (lf 3473785) (lf 7231844335302459260950) (lf 1204243)) (node (lf 1466419) (lf 1144013269854748700) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 15435874358) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 1130507971215212582) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10478020867438799962124) (lf 126452763508766) (lf 7305766421785276301338) (lf 10478020867438799962124)) (node (lf 103916399648939) (lf 1035953265466703900) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547386998810) (lf 131955220676686) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 136904768684216) (lf 720652908340871180) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1597603) (lf 3260711) (lf 7231799294908138962958) (lf 1597603)) (node (lf 7046897705) (lf 14362386518) (lf 127554489745446) (lf 7046897705)) (node (lf 7896134315035445444742) (lf 1117005965339246622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 9150621013826612281444) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 882793492458504212) (lf 80999653353768227677749252)) (node (lf 26941189349415) (lf 1144039658604183652) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551622) (lf 112161863598126) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177901) (lf 1022431474689376278) (lf 16175177901) (lf 16175177901))) (node (node (lf 47832447049751) (lf 3539327) (lf 7674638250666331865110) (lf 47832447049751)) (node (lf 31339638464533) (lf 1116994970222805020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728709) (lf 1117019159478976566) (lf 1728709) (lf 1728709)) (node (lf 2023603) (lf 1022420481854636088) (lf 2023603) (lf 2023603))) (node (node (lf 10551816850382935736334) (lf 1080958477495304236) (lf 6494001599448057430048) (lf 10551816850382935736334)) (node (lf 33539064438813) (lf 1080958476085461022) (lf 33539064438813) (lf 33539064438813)) (node (lf 17047404750) (lf 16643981402) (lf 17047404750) (lf 17047404750)) (node (lf 139105000063164) (lf 6493947545257412608012) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1237127) (lf 3424565) (lf 6493974567954688507918) (lf 1237127)) (node (lf 3959808043) (lf 17046683653) (lf 114361557975096) (lf 3959808043)) (node (lf 13490512069) (lf 1144037459110920222) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1022401787203895308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 846777889042399252) (lf 81605370651179753903570950)) (node (lf 131403519221927) (lf 245788) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040714439) (lf 1035926877187260468) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 1022435873004388378) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825475609) (lf 229383) (lf 114359276273686) (lf 3825475609)) (node (lf 31339772698647) (lf 112156226453532) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134471) (lf 927843783860142138) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 1022431477373730878) (lf 8121147495) (lf 8121147495))) (node (node (lf 123156108083344) (lf 1080959577006932014) (lf 7969840204539308245024) (lf 123156108083344)) (node (lf 1564735) (lf 918833285130780702) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 138553901154406) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 7969714092754625363980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3350935) (lf 101164599672846) (lf 1253511)) (node (lf 33538393350181) (lf 1008919575154917454) (lf 127556503011396) (lf 33538393350181)) (node (lf 6107553867) (lf 98967589650476) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1022399588314824718) (lf 811051) (lf 811051))) (node (node (lf 3288473613) (lf 3506539) (lf 14496235540) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 918828887084204060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 8412679166894570913844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129454063665) (lf 1022408385884373028) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403070090) (lf 131950321729564) (lf 6789149501329412243482) (lf 10403070090)) (node (lf 136351858458792) (lf 1026938369496236060) (lf 136351858458792) (lf 136351858458792)) (node (lf 12691900407449987383320) (lf 9298185936127558189114) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2039929) (lf 16846028880) (lf 2039929) (lf 2039929))) (node (node (lf 99517413499043) (lf 1116991671687872519) (lf 118757993938976) (lf 99517413499043)) (node (lf 17047216302) (lf 963872580610506782) (lf 17047216302) (lf 17047216302)) (node (lf 130307497435301) (lf 9371909871923351961676) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260687) (lf 7969822179145682452492) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178785) (lf 828740400520003598) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 918836587491065914) (lf 6936804525309719674918) (lf 1035923583082487942)) (node (lf 1630279) (lf 112156226453534) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 9298276023513268551766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3440975) (lf 828746997589819412) (lf 10403029131)) (node (lf 130304007577741) (lf 1026943867054456837) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980237) (lf 9298122878036193493036) (lf 13758980237) (lf 13758980237)) (node (lf 8389533805) (lf 124807857881108) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 3391869) (lf 8560009908611962896406) (lf 10403111059)) (node (lf 3959873587) (lf 113254932594716) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 17046683702) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1022431475763118118) (lf 958547) (lf 958547))) (node (node (lf 18144022454287) (lf 94566925910060) (lf 107762474844186) (lf 18144022454287)) (node (lf 105015911276699) (lf 1080990361923141660) (lf 105015911276699) (lf 105015911276699)) (node (lf 2072801) (lf 14362034262) (lf 2072801) (lf 2072801)) (node (lf 1007707) (lf 846753699786293260) (lf 1007707) (lf 1007707)))) (node (node (node (lf 172037) (lf 3457325) (lf 5903651735997144842254) (lf 172037)) (node (lf 15637749927) (lf 15301640197) (lf 107763951239216) (lf 15637749927)) (node (lf 8486466157489704943750) (lf 1035945568885194782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 9372026978707803340900) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 112709673787531) (lf 3342681) (lf 10737680404) (lf 112709673787531)) (node (lf 26941189316623) (lf 1117019159478976517) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 123156980039726) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16980484301) (lf 16845553686) (lf 16980484301) (lf 16980484301))) (node (node (lf 83573018345606) (lf 9059942428) (lf 7674674279463350894614) (lf 83573018345606)) (node (lf 103916265447603) (lf 13825064988) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587207) (lf 112162668904506) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 1022435875017654328) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793629) (lf 810743599364210734) (lf 7010555469509138186272) (lf 53328528793629)) (node (lf 68723570810925) (lf 810743593928343582) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 126458870415456) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832141374) (lf 7674539165976971395084) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 204807) (lf 3424567) (lf 7231844330904412749838) (lf 204807)) (node (lf 12550774955) (lf 927853682350473292) (lf 107764756545596) (lf 12550774955)) (node (lf 14027399365) (lf 1135032458745249822) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 792710506875322380) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113811198697611) (lf 3457381) (lf 855787287454646292) (lf 113811198697611)) (node (lf 105015105904783) (lf 6040043548) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 113261777895476) (lf 1712209) (lf 1712209)) (node (lf 17114734831) (lf 1022407286104293408) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393367) (lf 113258757996572) (lf 6493974574551758274586) (lf 12416393367)) (node (lf 93696104703966975552176150) (lf 1080976068271767580) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430036119) (lf 8265105217603160948794) (lf 14430036119) (lf 14430036119)) (node (lf 8523800663) (lf 1022425980218163268) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476967587) (lf 12080021509) (lf 7969849211738563002400) (lf 11476967587)) (node (lf 34638576082975) (lf 1026919677798285342) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892579) (lf 139654083887216) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 7010501415318493364236) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3227973) (lf 104463134605326) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 1080977169327194190) (lf 127556637229126) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 102266124582956) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1022425976594284558) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 3408241) (lf 6493947550754970746902) (lf 5436219409)) (node (lf 97318524526737) (lf 1035922479140667420) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178595533) (lf 9372080995515052818484) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510795824) (lf 1022421580024102948) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 102264984453258) (lf 138546786828293) (lf 7010555466210603302938) (lf 102264984453258)) (node (lf 1116994424494424216) (lf 1144031961552699420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384921) (lf 117661435084876) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164312) (lf 15571116136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229502117) (lf 112159112134710) (lf 7010510435711887654948) (lf 125906229502117)) (node (lf 13624713411) (lf 1116994970222805022) (lf 13624713411) (lf 13624713411)) (node (lf 1044961022799544484) (lf 8486529206778466173004) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3195157) (lf 7969840193544191967244) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 9529622542) (lf 1597573)) (node (lf 3288670247) (lf 1008908580038639674) (lf 8560118003799113007142) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 1117004865827602462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 1035953265466703962) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476787339) (lf 3211601) (lf 936833390257324052) (lf 11476787339)) (node (lf 130304812884109) (lf 1135030260326170720) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027432077) (lf 98967723868206) (lf 14027432077) (lf 14027432077)) (node (lf 7315693645) (lf 1859604) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 3506557) (lf 7305649325995941199894) (lf 14161240211)) (node (lf 12148170915) (lf 136347495350300) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 117653784674358) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 16845684774) (lf 974899) (lf 974899))) (node (node (lf 34636831121423) (lf 11543830572) (lf 118757591285786) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 1135039055815114780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603735) (lf 131955757547606) (lf 17114603735) (lf 17114603735)) (node (lf 2056379) (lf 1044912086343385100) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3457327) (lf 6936669404126758780942) (lf 1351813)) (node (lf 12416589993) (lf 15436128358) (lf 127555160834096) (lf 12416589993)) (node (lf 5973286983) (lf 1144031961552699422) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 9150666050922397696102) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3473755) (lf 936838887815544852) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 1144040758250029158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448519) (lf 136351119769646) (lf 14027448519) (lf 14027448519)) (node (lf 1957999) (lf 792718203456716826) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 98964972404764) (lf 7674701301061115166742) (lf 1253401)) (node (lf 846777897163571364) (lf 15301640220) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12618104419557713788950) (lf 123157785346106) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389599349) (lf 16845832248) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625473221738958618640) (lf 11678031918) (lf 7010591498306157215776) (lf 10625473221738958618640)) (node (lf 139100906021045) (lf 95663551791134) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843409) (lf 139653010145376) (lf 1843409) (lf 1843409)) (node (lf 17114783935) (lf 6051252709085342334988) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 204817) (lf 3277113) (lf 90169483231246) (lf 204817)) (node (lf 11745452171) (lf 1026932874152804428) (lf 127555966140476) (lf 11745452171)) (node (lf 15638077641) (lf 1135039055815114782) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 1022421578413490188) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927837190414786694) (lf 3457383) (lf 936853181466918932) (lf 927837190414786694)) (node (lf 8781442908838841073806) (lf 131948911771676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 125356405981236) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 1022420480244023328) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 6040027143) (lf 7231844337501482516506) (lf 14564139161)) (node (lf 31339772813337) (lf 963883575726948380) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1080966172667232314) (lf 1777753) (lf 1777753)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 8338730055520019054755) (lf 927840488210939956) (lf 8560172043696106668064) (lf 8338730055520019054755)) (node (lf 69823216672815) (lf 112155286749214) (lf 69823216672815) (lf 69823216672815)) (node (lf 64328477483077) (lf 7896134317226884448332) (lf 64328477483077) (lf 64328477483077)) (node (lf 3326217) (lf 91268860657676) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3162439) (lf 118756785979406) (lf 1384593)) (node (lf 90673421238059478307602444) (lf 1008923973201428566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 11543461932) (lf 1679437) (lf 1679437)) (node (lf 1958115) (lf 1044959917650018318) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 3424627) (lf 7231817313704694988822) (lf 14026940559)) (node (lf 132503030833321) (lf 1144008871808172060) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 1008908577555300406) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856721) (lf 1022435873675477028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15944730714125) (lf 245765) (lf 7674674281662374150170) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 136347495645212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272265) (lf 131955086458956) (lf 15101272265) (lf 15101272265)) (node (lf 136905775456473) (lf 5903597691702104670220) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412526040113556504708) (lf 8926216246) (lf 96768029491236) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 13825064990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 9372081008709192351820) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 8560145011103226118156) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 118756651761676) (lf 155655)) (node (lf 88858040197222780681601030) (lf 131950321729590) (lf 104464611000356) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 15435874334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 9150611994532729618510) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7379454317793767374980) (lf 3375437) (lf 855766396733407252) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 1117010364258517078) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386380) (lf 136350985551916) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 124805307432980) (lf 1859755) (lf 1859755))) (node (node (lf 14027071633) (lf 3408249) (lf 6789122477532624715798) (lf 14027071633)) (node (lf 1080961229026328720) (lf 1026919677798285340) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132506252353681) (lf 737334) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 1022418281623388198) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537319477261) (lf 117656670355486) (lf 7969840201240773361690) (lf 33537319477261)) (node (lf 105016045559987) (lf 1080987063388209180) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150593986187843141784) (lf 13825163342) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905708339384) (lf 7674485122781442850828) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1597579) (lf 3162407) (lf 6789077437138304417806) (lf 1597579)) (node (lf 7046766629) (lf 13690830853) (lf 104464745218086) (lf 7046766629)) (node (lf 118211393151171) (lf 1008919572671741982) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642341) (lf 9371981940512506298464) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3473751) (lf 828750296124751892) (lf 1155085)) (node (lf 8707709974640019669132) (lf 1117018059967332357) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 102266258800686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 792716004433461270) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 91269531746326) (lf 10182728842672787832836)) (node (lf 1482805) (lf 963872580610506780) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1080987063388209206) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 1044959919931719728) (lf 2056439) (lf 2056439))) (node (node (lf 10551681742394114621454) (lf 1008900883457245228) (lf 7231862355198526914592) (lf 10551681742394114621454)) (node (lf 33539064504365) (lf 810742494416699422) (lf 33539064504365) (lf 33539064504365)) (node (lf 17047486678) (lf 15301640282) (lf 17047486678) (lf 17047486678)) (node (lf 1711436586065690684) (lf 7305586270103599759372) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 319495) (lf 3260721) (lf 7969687072256372719630) (lf 319495)) (node (lf 3020251171) (lf 16912449541) (lf 107764488110136) (lf 3020251171)) (node (lf 5973352521) (lf 138546787336222) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388489) (lf 1022395190134030348) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863553039) (lf 3408225) (lf 828759092217905172) (lf 43433863553039)) (node (lf 97318524510351) (lf 98959536406556) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 9372026949020989390894) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735143) (lf 1022425977399590938) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214797333) (lf 102263641554972) (lf 7674737329858134196246) (lf 2214797333)) (node (lf 31339772796967) (lf 17046683676) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384919) (lf 138550948364346) (lf 14564384919) (lf 14564384919)) (node (lf 7852564533) (lf 1130531062436134972) (lf 7852564533) (lf 7852564533))) (node (node (lf 123156108083344) (lf 95666437832750) (lf 101165807632416) (lf 123156108083344)) (node (lf 138551150198964) (lf 98959670804510) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 139653278580836) (lf 15101272225) (lf 15101272225)) (node (lf 3227907) (lf 7010483400919983849484) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3473723) (lf 7674638246268285353998) (lf 79791760605869320014184452)) (node (lf 33538393350187) (lf 1144026464464650316) (lf 8560181070686570725444) (lf 33538393350187)) (node (lf 5167996995) (lf 6641611587432091074604) (lf 5167996995) (lf 5167996995)) (node (lf 909387) (lf 15234859020) (lf 909387) (lf 909387))) (node (node (lf 3288473615) (lf 3359083) (lf 13288128532) (lf 3288473615)) (node (lf 62125695688749) (lf 94561624227868) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 139650057355316) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 1044959918857977888) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 125351036682247) (lf 7010501423015074758682) (lf 50031738724379)) (node (lf 136901614280873) (lf 1135020364117164060) (lf 136901614280873) (lf 136901614280873)) (node (lf 12691792317210438467608) (lf 9371954898024021098554) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 1044959922079203408) (lf 17114783959) (lf 17114783959))) (node (node (lf 88253503491431971867082756) (lf 1035926879268028468) (lf 7969930276531855818784) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 136347495350302) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132933) (lf 8855401037858544992332) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162383) (lf 96766418878476) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3359007) (lf 720654007852498958) (lf 548875)) (node (lf 783718705347707014) (lf 12482723845) (lf 118758262374436) (lf 783718705347707014)) (node (lf 15369576645) (lf 17046683678) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 8486529212276024311894) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2885787659) (lf 3539277) (lf 10066509844) (lf 2885787659)) (node (lf 130304007577765) (lf 131950321729626) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 9150503889449974857772) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 124806918242324) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1543675923) (lf 3187075) (lf 7305631311597431685142) (lf 1543675923)) (node (lf 3691421747) (lf 102258474139676) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966672) (lf 16107044918) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 1022424878693253158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10478020865789331144716) (lf 138547391594526) (lf 7674701303260138422298) (lf 10478020865789331144716)) (node (lf 103916399648923) (lf 1080989262411497500) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 136353267253326) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056315) (lf 738667307118788620) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7305586271203111387150) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 737285) (lf 101166881374256) (lf 11342766245)) (node (lf 8486430125394151096454) (lf 1135020364117164062) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 9298194966416557129828) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 3227993) (lf 936836688792256532) (lf 81000833945388945089052676)) (node (lf 34637904994347) (lf 1144039658738401380) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364581849158054887438) (lf 113261375242286) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980484325) (lf 1022435872735952918) (lf 16980484325) (lf 16980484325))) (node (node (lf 84022336846697872777953286) (lf 98964972404743) (lf 96767089967126) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 1135009369000722460) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777861) (lf 1135033558256894006) (lf 1777861) (lf 1777861)) (node (lf 2056419) (lf 1022421581366280248) (lf 2056419) (lf 2056419))) (node (node (lf 1318945) (lf 1116987274514333740) (lf 6789149504627947126816) (lf 1318945)) (node (lf 68723570860077) (lf 1116987273641295902) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 16912449626) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 6789095450437302304780) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1368199) (lf 3473717) (lf 6789122473134578204686) (lf 1368199)) (node (lf 3959775243) (lf 17046741118) (lf 118759604551736) (lf 3959775243)) (node (lf 14027399367) (lf 1035953265466703902) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 1022405085738827788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 936849882931986452) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 112155286552604) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893165199) (lf 102266661453876) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 1044959918455324698) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 1105948) (lf 118757322850326) (lf 5972959257)) (node (lf 34638307581975) (lf 1008918473160097820) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 9150512904345811009594) (lf 14430134423) (lf 14430134423)) (node (lf 8121147479) (lf 1044959920871243838) (lf 8121147479) (lf 8121147479))) (node (node (lf 123156108083344) (lf 1116988374025961518) (lf 103364830920736) (lf 123156108083344)) (node (lf 34638576148527) (lf 927840484519739422) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 139653412798566) (lf 827491) (lf 827491)) (node (lf 3547567) (lf 8560009903114404757516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3547567) (lf 7010609502809062080526) (lf 1384583)) (node (lf 26941055082509) (lf 1026933971449659397) (lf 8560226107782356140102) (lf 26941055082509)) (node (lf 6107521035) (lf 7896017206044386557996) (lf 6107521035) (lf 6107521035)) (node (lf 614443) (lf 1022401787338113038) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 3539307) (lf 15570108436) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 927836086473162780) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901283135817486237712) (lf 9298122882434240004148) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992464) (lf 1022413883442593828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12483518610) (lf 136348368306204) (lf 7010510430214329516058) (lf 12483518610)) (node (lf 136351858458776) (lf 1080981565829988380) (lf 136351858458776) (lf 136351858458776)) (node (lf 15101272279) (lf 9372026955618059157562) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077785) (lf 1044959922616074328) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125905692565667) (lf 102263507337270) (lf 127554087092256) (lf 125905692565667)) (node (lf 1597507) (lf 102260621656094) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 1117004865827717196) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293455) (lf 101164465455116) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 846754799297921038) (lf 1138821)) (node (lf 1035923583015338118) (lf 927843786745823290) (lf 7010591501604692099110) (lf 1035923583015338118)) (node (lf 56630151012419) (lf 1008918473160097822) (lf 56630151012419) (lf 56630151012419)) (node (lf 1908841) (lf 1026943867054456922) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3457359) (lf 846761396367736852) (lf 11476770955)) (node (lf 103915460010125) (lf 1026943869269082208) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432133) (lf 1116987273641672748) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 124808529051668) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 3416479) (lf 87970996813846) (lf 12013723795)) (node (lf 3959840803) (lf 117653515976732) (lf 3959840803) (lf 3959840803)) (node (lf 6107619411) (lf 963882476215304246) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 1022435873809694758) (lf 958515) (lf 958515))) (node (node (lf 34636831121435) (lf 837764097616855084) (lf 108861986488346) (lf 34636831121435)) (node (lf 105015911211163) (lf 1117019159478976540) (lf 105015911211163) (lf 105015911211163)) (node (lf 2072781) (lf 123159664394326) (lf 2072781) (lf 2072781)) (node (lf 1007675) (lf 855760899175251980) (lf 1007675) (lf 1007675)))) (node (node (node (lf 303109) (lf 3506477) (lf 6125012664882062114830) (lf 303109)) (node (lf 11879653541) (lf 15301910628) (lf 108863462883376) (lf 11879653541)) (node (lf 1646665) (lf 1080981565829988382) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 9298276031209849946212) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112711552835723) (lf 3359067) (lf 828752495148040212) (lf 112711552835723)) (node (lf 34637904994319) (lf 1117019160351539302) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 125356003328046) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 1022405086678351898) (lf 16980484269) (lf 16980484269))) (node (node (lf 963853893275631750) (lf 94566925828124) (lf 101165136543766) (lf 963853893275631750)) (node (lf 101716973740197) (lf 14362001436) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 113262180548666) (lf 65426915254343) (lf 65426915254343)) (node (lf 1859763) (lf 1044959920468590648) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793617) (lf 95666437537838) (lf 7674638256163890004000) (lf 53328528793617)) (node (lf 68723570810909) (lf 11677319198) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520556703776) (lf 131956428636256) (lf 193520556703776) (lf 193520556703776)) (node (lf 1720444884832075838) (lf 7969687071156861091852) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 335879) (lf 3473719) (lf 7674566188674247294990) (lf 335879)) (node (lf 11611234443) (lf 963882479369502796) (lf 108864268189756) (lf 11611234443)) (node (lf 14564270277) (lf 1117019159478976542) (lf 14564270277) (lf 14564270277)) (node (lf 8855486620552901755048) (lf 1022413881831981068) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783705509597364358) (lf 3359079) (lf 936852081955274772) (lf 783705509597364358)) (node (lf 105015105872015) (lf 123151745007644) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523156041) (lf 117659824472116) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194319) (lf 1022408385615937568) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877015) (lf 117656670355484) (lf 6789122479731647971354) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 1117004865827602460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 8855401027962940342330) (lf 16577650839) (lf 16577650839)) (node (lf 8523800631) (lf 15235317828) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013838499) (lf 12080685108) (lf 8560145022098342395936) (lf 12013838499)) (node (lf 69823216705583) (lf 1080962874132037662) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 138555109113976) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 90169349013516) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3260741) (lf 108861181181966) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 1117005966212005966) (lf 127557308317776) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 112161729380396) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 936826794463068174) (lf 2056429) (lf 2056429))) (node (node (lf 9731956877) (lf 3457393) (lf 6789095455934860443670) (lf 9731956877)) (node (lf 132503030849709) (lf 1080958476085461020) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858316945) (lf 12482723894) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074449) (lf 1022424878559035428) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 138547391594524) (lf 96767358402586) (lf 18143888236565)) (node (lf 1531963) (lf 123151745499164) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 13690945612) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 16846225512) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6641602578041397330052) (lf 113258623778870) (lf 7674593222366639472676) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 1135009369000722462) (lf 13624729795) (lf 13624729795)) (node (lf 1062975421309026468) (lf 9371972922318135263308) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3227925) (lf 103363488743436) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 5682272792713718054926) (lf 1138823)) (node (lf 3825541159) (lf 1026922978548154426) (lf 101166210285606) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 1135019264605519902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 1135032458745249882) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3244369) (lf 10334978068) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 1035953267547095140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 8412526041208705155118) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 2056212) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788618670227) (lf 3539325) (lf 6789149499130388987926) (lf 945853788618670227)) (node (lf 12148170899) (lf 138546787041308) (lf 12148170899) (lf 12148170899)) (node (lf 1761491) (lf 1035945568885194806) (lf 1761491) (lf 1761491)) (node (lf 811091) (lf 1022418282294476848) (lf 811091) (lf 811091))) (node (node (lf 17044242358287) (lf 918828890909671468) (lf 127553684439066) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 1135043453861691420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114603727) (lf 136353804124246) (lf 17114603727) (lf 17114603727)) (node (lf 2072701) (lf 9395404812) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3506479) (lf 7010456380421731205134) (lf 1613957)) (node (lf 15637815465) (lf 15436144742) (lf 7010609525898806263864) (lf 15637815465)) (node (lf 7047028807) (lf 123151745499166) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404873) (lf 9372026979807314968678) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3490139) (lf 11006148628) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 1135039056419192944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967751) (lf 138550143057966) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211047) (lf 1022413882771505178) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 98965106622492) (lf 104463671476246) (lf 1677910037)) (node (lf 103366442524850) (lf 15435874332) (lf 103366442524850) (lf 103366442524850)) (node (lf 12618104419007622332438) (lf 125356808634426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 1130512370738184252) (lf 8121131109) (lf 8121131109))) (node (node (lf 87046200935750735069642768) (lf 11678048302) (lf 7305739403486046912544) (lf 87046200935750735069642768)) (node (lf 139100906021037) (lf 1080959575597105182) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843361) (lf 126459138850916) (lf 1843361) (lf 1843361)) (node (lf 17114718399) (lf 6125039685380314759180) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 335889) (lf 3309881) (lf 7305658328797149446158) (lf 335889)) (node (lf 12550758563) (lf 1035940073407561804) (lf 108864402407486) (lf 12550758563)) (node (lf 15638143177) (lf 1144046255204073502) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 1022425976460066828) (lf 909421) (lf 909421))) (node (node (lf 927837190347636870) (lf 3506535) (lf 1044939574134423572) (lf 927837190347636870)) (node (lf 8781505959783715651726) (lf 136347495153692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843434569) (lf 126455917625396) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 1022421579755667488) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878685320454294) (lf 123154228576284) (lf 7305631313796454940698) (lf 972878685320454294)) (node (lf 66524279136309) (lf 113255738097692) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348809) (lf 1116994970223067194) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114800375) (lf 1044959921408114758) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351717) (lf 963869285229969460) (lf 107762877497376) (lf 1351717)) (node (lf 69823216672799) (lf 113254932594718) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731139018789) (lf 8412643151291691417676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 6789194529629104635916) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646737) (lf 3211591) (lf 127552879132686) (lf 1646737)) (node (lf 97318390292645) (lf 1026938371710943318) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 123156845821996) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056431) (lf 15234875406) (lf 2056431) (lf 2056431))) (node (node (lf 10805715085) (lf 3473779) (lf 7305604289999667413014) (lf 10805715085)) (node (lf 132503030833297) (lf 11677319196) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 1116994970222805046) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 1044959919126413348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 33537051025429) (lf 1089566) (lf 101165404979226) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 138546787336220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711950553) (lf 136353133035596) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456441) (lf 6124958620587021942796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8412526040113757855876) (lf 9060433974) (lf 7674674287159932289060) (lf 8412526040113757855876)) (node (lf 1613893) (lf 14362001438) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1117005965339344974) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 104463000387596) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p37034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21a449583810cd21ee20b7c171004605ba9f4cdc50d4632029f3c72f0e4e19143c3833b0be14f9617b86d905bd16461c093dd0b214f8e0da85b6a7c30c8c1909358a6df1e6c371936ea7bf1e5418a81692542162c9eec86b10de23029edc79b0eca1b6c3e053d98f2e0f4c9c453d78b6e4ace95988b6a75f1d749d7539ba7361f029eac8bb0a7e229648588a4a7a7233444c53d182ba08f49e7c109010d4b0e3cb816725854f36437886aa797215c9e4c8f911b94c963cb83d326494f1e3cb831507a20df29e2c42b0c1d4f0e49088610f671e4c3d9871d06f94f0695c8912a77f145c2c453bd8f2e05a42c653bb810a0c2a9dcc7370d1d4ede48b88c6a76b244c448c92311214cb62e8932c9fc709cc7f153b38ea61b1c3d853b181f603629d7c12d06ad4eb620c85fca6a3232c9a853ab8d4a02ac95853a9847a0dd29b4c459010d23a645c88e926d14e9e40d93a58fb2019a42dc90310b54e8e11d865a916722cc42fc8c310bd4e8628b853ca73f1aac382539d8d824e523e8c7d10f614e6e396839aa7331b043d8532791d619c23e5c7cb12291f463ca8921124a1f443e5891311724c9c33187a6a67b1e5423486a126794e5e12d868ea72b1e54465939526a14dee9bd88a4a72b22dc3d887d10e22244c3d05393924622da9a8c7950b1a162c33393508f6f1e4c3db539180fe4e3e04181c6a71b231c2db538b8d9a1eda9c4c7570f69232e3c88921124a1f443e5891311724e223e6c7cd11954e262c6858b0cc61c543d05387822a04ea9c2c6c10eae1ec29b8c6a326e21ec29c1c5210a4600ba183c23f06010c0e183807d0605448e09683db040a448a9c0c6ad07954dfe36787930eae0f743d9537d8dae1a3a9bdc90b124d4de623c8477005d4dde3c987530d8e1eca300c5d10c014dd62ea86dd08561da430a537388e24d029b8c8410f4d4dbe1f187c0a6db08d411785f0a6d717542ec8210a6d3162438f867091cf1f444738670a6cf1ea49b2c6711226248c47353638f9a22fa9b0c6a126bf1e4c9ae87a12547244c3e888b712424a8a9aec46d0d9a1e4c38887150f62143c2c4535b922e22e29acc47508e600ba287c50f11714d5e015816c87f7028c1fd811d005d4d561df86b705414d4e1648308a6a31c6c3d8534f8bae1764017534d8eaa1ec2445c8f911154d2e34c84db08ca02ac2435349a63a12229a3c6f1268b245448b88f4a68749f447953418d724be299fc4690f264cf649287cb117224843e889130f421c542c4533b8d824ce63c987b2a66f174c35785f09fff476487081831ffd4cd60ed8216a667174c35992f890834c6449047cf8f9e210241dc5ff10764cc648588daa65f093415d436f86de19c2996c4190c014cae46e88f9114d4ca633888bd11f223aa993c7950b121c543d25325862a0df2991c6650cde1bd415884b0a643093418a83848f631e4c3d8531f8b12121c98ec8b71246221a98dc8b72633248c489483d91f220f298bc20f0dbe084a3ecc8f10fb14c561f9842e859b013c30282cd04214c4e01e822f03a607ea988c105039d4c3e02782310592083a05dc03b052202ea986c7f51222205a985c0eb0379016e02f805b011a02b2984c31b0735479e2e1870aa3c715042a2873aa3c347848f1843b23cd478621e844723c14c1e304845325e14c162ea860b0d1d4c0e0e981f8a60301441fb847108594bfe2e985d708254776118822f0541476e8ed91dd088247a297ec6b10d56195a97dc4c907ee10b28edc449088a476a97cc79d04aa1a3a97bc6dd08e21a3a978c04f25e14bd60278233010d4bce1f286e307d100060068001044a079a978c213005a10c22a6c5530a9a1cea977c15903894bb622784bd0a214bae0288453010d4ba68f786ed23d54b9e148830aa5cb04740b652e38f3a0fa2970c5d50f361d9439d52df852e4b5a96ec34306d54b6e96b80bd25b31ae415052d7807602ea96ac911103d4b3602792cca59f08bc96752d386d2191466e52d182b20732967c04f03a6084a966c2130036021a965c04f0462085243ec90f10f92046431891710214b263c892c50b1a0dfc45b8717258f1f4448987a8a58b1e4443088690fa21f3448988bf0b16163438a86630f514b0e1c187230b1d4b0608080bca57f1e6435787aca57b1e4c3ab83df0f714aee22e80868cc319843d489130fa2218447d837d0cda1c92330c6610cca1c941be886591fa242c432488d911a19c43e688eca573248c43052b7a52a1eca95ad29f0b654ace49188c48a1f1f2c49245098a1201fc28752b189b2119424352af89b216da956c79310c621a43e587cd124a22fc3d886670b194a463529290a51b173c3a3869f25194aae18d8342a553174c2f752a79006240c3f552a583be0b9413b52a38f261b3423687b10e36162222bc4570f094a860b48384a53f49f4462529d825a06a294dc1f52533174c20885f6a52f1d1435183b50f454a564929293922e218a948c0ab04f54a3e188837ca51b07942f2528b89b216ca944c4590cb54a1e3c988b711721f443e58913124a1e8432f87b0a50b05a4126858b0e460e12941c7930d9e09143d98671124a0dbe48b88e886db0dbc040836ca5031cf435087a2a4ff1e540b48380a4fb248c490527b8f9a24aa0e5c0ab031907260e4807b039549e623284190959195603d80810615194e32980850ca9) (ReplayFast.packedGroup 6 0x2abc1be49d18d061c2a432c83d10cd20ee4328724857f1b2c3ad820510760afa4d9c21b1e31236e9958066915f1b5c27d8704912b1b543e0478f807a00fc8f8921d0bbe486231ac6d30c210ae62e982b88a0f236c4858894857319142f741eb8a0e00ec01e86350c7a185c0f5879b0f1e1a2c33f879d115e135438182a313f213d415c89d114ce26ca4e8c69b14ce23a64d0935f13490ae62e78a931586289455c89b114f209243a986c70d3e11b447489171126236449284b10bfe1ee406182b904020b744e849f98e0618f42e7879b0f1e1e744fc869d1ada2a4c5618a25157226c423482490d8e19c447588f9117a11a49de898e9adb00fc3cd878f0e621d0c298857314ce26cc4d289ab134611a43a99287277d299e01d803d14cd2aee47c88d494cf3cac781826f1cd127e65338a5f142a29944cf87530d8e0ebc9b848af8a0e00ec01f8689094e00ec01f88af145123862bf8530915f3db47ac84831cd1207e3cd879d059e0faa3f3cbe90faf0f7c67b472792061f5c033458589e2238403345078b0a1c9c6b686350ca219fc283870b03d6207c4fc8eb50bb61b9c77588af0f061f9c9694a6b8e861a6c2e78341067e077c1d285e30f4627fe469890b12311f9e79e814d1eda03cc03d810101f60bec7348e810116010c4ff80cd0fce243c40a81c127ee3d2c0c3930a93ff1e6c3ce819d157522be7b687271d6a3bac079876d1ee6111c0a785b109e2227c48188af0ad916163938d6d0c6a194433f85070e1607ac40f89f91d6a18f4373876d09523db477580f30b0a1e247b9814f0b6227fc7b68f73088e12a439887270a6615ac4578903113e13cc78e8a6b0ab603ec0aa80869e3b11f42179315004e3d6424192c11cd116162c2857b010e03ec2a18a6a8b0b12a43cd843314d603ec04385850b453ad650989f30f11283645587ff921e1ffa4ffc79b0b5927ce0ac89f293f319fc34d86890096014426989f90f0627fc5068a6b9eda3d8c2558e80941b1cc402680510e4e156c5358f730a723d8a4ffc04d1d6927e6344804b0cfe0144269804d0f3627e475a89ff069a3cf24ffc04f1e3927e64ff89f926be2832283c1eb103e18d430b8d6d0a0e1d0c34d85cf0f1e1cc429883ff0bc2234c48589190f414fc603387d7120621141774cdd99ba200a9f3c8ad0feb24443fa532b8fbe1f52971c8af120626e640c81c28a0f26e428384fd0f3616a23f7c2ef0196212446187ee93731e0c38186510b06021c33f804b0d16013c16e804d1e7a3cac75a8e811e3a0d3415a89b8a5ab043c09852d38b06021a95bc15702693d1e2838086903f3d1c3cd879d103e376a7a9c90b10a93d1e7a9879b25c53cfe3a388fd921623f43924f0d920622ba784c8151c2f243c3f34cdd9206206255dc3e71ea5207e40f8d46955f4f244334a4b8eb214ec99585fc8fbf24443ef4a1382b627ce0828086903f0f4c689463583d635b439787270cfe1c1c3828787103e08f408486351426021c97a80510c2227cc55d46358c6a284e01e803f1eee3c0c2ef8f588c6b04243938787103e18d24f9cf771e3a17ec7b146358cfe1cbc39392f50c2208f4043879b0f1e1e745298a13147e1b1c3a9863505ee2abc4ce83cd04920ebc4f992b7264918d63cd8a530f3a284c4df83d707ce27cc1028f0c83d735b439787270cfe1e740f5863519ba191438387050bde1e1c2f8823d021200fc04392f500a218445258a13147e385c1d783ab133a07d44ec4e179e8e3c242fd8f3e9adb1c9c33f864f0e0a34fe22d878499bb07ac7a58cdd0f3a34fa66ecdc507622cf231ac1eb0e661e7440f86451e9618d479e833f1d3e0cac66e46358c8a37143228634903f1c9c3c2815d0f0d18d696983ab1a7d07ae39381eb0f124f9c6b6867f103e4b549f8870b0c6a4fdc39387890f0e18f41d2857f1c46385c9fdc6c70ea61f429fbc7270f0e18f432786510f121e6c344867f0b5e15cc2d193f7010e4bac9fcc04b09a54fde39986890cfe1e7403580fb05fe134c1e28431068200b40fc53f58fbe244440053f18b8a15cc3cd85a309ea166296ac72703d64b2e2c18788903f4f9c3cd8dc683d3019c0f492d50fa907ae0f5863d0c9e4f9c3ce881f27e23cac381863527ea0f1417b828b1e06086c9658f1ca7eb0da419d8f0304363c7497a82fb25954fc610e82231e3a3c0c19d9312903f07ac3c1864f27ce19fc3b6881f0e164fc47758159020e17240e753f19e5603c47b9814f0cfe1c2c74f80350e6214c49f884970b5e16629f8c03f1ee64fc420983f31ec6012421e93f38ada1f6603387d911614fc639884970a61207e9f381eb0e0618d46b683a5103d238647087d6a7df111c0a785b10ada13cc51dc8af11c3240c44f481f8c7a193c120878f147636fc40f892312261e943d3874527d24b4c17f8086903f1e6c6e38921276518d67b68689007e00ec2538f591cd2120c52e41eb8e4e19fc373876d0e0e1c143c2823d0212116c0ae8f7727da0994148828b1cd23c0c019822727de18d44708911103e07ac193836aa7df10fc2228f631eb2014401f8086a7db1e741e44aaf8d1619fc97a808700960b8a410c90310412ab65568aaf010d4f9e397867f0f3a19149f387070be20a2c1e253eb81fa021a70fc15d010d35b670f879d1ada2e4c0b38ed3117f1e740b741718eaa145c2c588bf119a)) (q (ReplayFast.packedGroup 6 0x4dae027936aa5ff00fc97f5421875e05a4962927ea83f09c41368fd68f871f0c00a541d865a43b2a0dc0d7013a027c3475419a2e246c40ca9062a45b48b43769228a82f41fc0ca919ea82b15848a754139ba632fc1738c8887f310c42eb83f90e7550467d1908302fa43c2a07c73b023e5022a06c68704c2097c39d85250a4e00baa05d1cf24b216c492d54098d0e1a14052934ea4f700ac011847a913312e42de850a8f731e4c36684b10f7249ec44c44bb81fa12eca00540784a203f408182dd259e0a8aa02c4b707ee10baa01c7290f09500604f80d8a7ff012c02782dca7fb19143c242778d3e079413b53c58ec61b5c2ea863d27894fde2ec868703f60a8a9e1c5cf0ba238ba9dbc46509b212c29b8c2ff223117be83a82b5244d115e22b85eea6cf140423d532ba1a605dc8bf53198ec615cc3c452cd8a3e14c2963c15b039d4b060ab81550f114a3e2bd855aa44b1cb4903c7850f0e05741b551f98a5a1cea8facdcd083236828aed0351efa05f48075055a0aa44340cf915ca3e7007c010816ca3af30346dd81b5168945b636b84f50e1544762c08784a2331b5c27e870a9edb1b5c32784f90e092b0e435886f158521863c888609d6b26544c883cf132d27e62e886cb0eb63ad24d5c9ab132a26444cb85d10d961d6c102824d13f13d8e3a18f03849a3a961eb8ea48b7316e448ad3b712293ad610285fe9d4b1b3c557c7911ed924862e788cf1096178c19888638c2e0d643c347a98e861a6c3d1c7910f450f162ea916c80d329243c8803f057207ac4318a2500d228dc4eb899b0d361d0c4f883c5142209241d787a9116e293c4309324916f1d7c44a47a9862a28944cd83af049200fc15c8a370e861a6c3c883cd1e050f164f8803f057228dc3a1869b0db21e445339219149e0e943d48913124622dc4908ea5078a23ae1ef897e878b096c18d83a3129600f41a088eb078a1dfc75a8f63155d0f160b083c5146123ae75a88ea9d4b299c527897f257a1b1c51e85d50ec2475a42ac75d025a242c42a8352878b1a3c39d84630a2a163a034c863144a292401f82b9007a0c9c51b899b076a07941e2886300d2293c533c75f26dd01a6431825b144a0c9c0f5806914ce01a403a832700ee218c01f82b9146e28944cd81e506d627c4039803d00f2481c900834923f24b3431e878680d301d419380771492218c01f82b9146e28944cd81e506d627c434d874500e60064034803d00f204d488c91f30baa3bc475292cd069a3bb288cc97f003201d4034813513e2173c039801d007a01dc03c87610ec628f49668431145a1b1c0969119223a4af42fd89291576178a8f9c86312fe292401f82b9146e28944cd89f1076a1a6c3a2879123ae28f436392bd258e248241ac8f91069299e3968a66a3af1b6431e861105923fe2851d20521b20cb4921486394921e4401f82b9007a218c2ea873723ae428c51b89bd142228f44eb869b0e860d0c1a089f1074a0d641e78315040a1d6c3d483511ea624628ebc06900ee218c9b585d500e600ec01e89bd147a428c4eb9219077627c4180899b040a3c14729826f1dd9428e43185d5147a26f4034807726d601d401e832713e20dac1028f071d160cb477648dd82fa3ada431ca49007e0ae4034801b007a01dc0f590a323ae1ebc8f98a37137a28444eb85cf0d9e09341eb820f13e20f9c8b68757062a28f4102922523ea177c2ff88d911ba245c47c886310ae4c941a883a506b20d128f9d1d70f2200fc15c8a37137a275c34d87430d9e48644f883a50eae0f748f9521d8dae1c1a90cc03d2555475e8eb806900ee006c107916d0f2200fc15c803d146e26f45278a3d13ae173c34d87430ebe1b5444a86cb06360d0c1d283bb0712266c347824508c64d9a90bd155214a05f47e050a3949200fc15c8069003601dc107916d214648643d78075064e01dc1b580690036083c01e83e7137a28444f88a3d07ae081490b5219a43228da90bd21721860cb48fa521993e226f451e82050d3601a403b801b041e1d1401e9219133607948fc521987ba1d5c3678791007600f412a82a7074a47ce3d48913124624843dc50a380ea01cc85191f18b7e0732851c1eb2146475e527875f07ca22523d2c7910f49454e126928ea14701a403b801b041e45b41938a49007e0ae403a8019007a07ac51b89bd149e27c451e875f0daa225410281352146266c1da81e5079647ca851c97f007600f412a92f9054e0e2c4a591d7146606d48a98fbf02fa428a8ebc06900f216742cf8a2d25f628ac09684192249474685a817d1fa145b631e87610c6943068b690c102ee46ba86fc2810d1d436e7fc820105ca0aea85cd0b51ffb3f440be91649ff318f47e2c6d30e0d2abe01d803d155d3dce28b858a9edb1e8c98c93c2912f23e444b4f6380763d8c2ef90df1ffa060c8eb4f63807600fc86d91d103063fe27accf3d1f8a05f48ac4f3d82ee060c7d84f1d807600fc8568fc902fa4572781c37d10c34b1c43048eb80763a4c72e81831dbd11fe34e87470b9e1e5c126831106fa2184433892311f2233c47585e10ce2120423f8e609d6b01cc01e831b25de0d02734c3250e7535b63cb824d079e0df2561c92d26ed2abe85c91a503063f5246ac33111aa23e442743c5878a4812533c3cb0735289601d803d05ee0944151483391a6242c41949f98bfe) (q (ReplayFast.packedGroup 6 0x1e82a5ac09d01bd52ce12a9308a963097ca57c261270552b604b92d6a95707b415054978ec2525aa54c91d10160632a53c6392875529694385890cc6199c3d094a390821ec2a50c5610b694dee9bd853ca93f197c3d8549da4fa162433387b0a93707248ec54778ec21754215851f263215cca3b41cb82ca072aa4cc617082a183aa4bc6390c2552569b1858aa493492429c9136a91f032483a46138c1e184c33986df26da523c107549390821e8aa48c1d703ed523e0e985f0a91b0fcc216548ba87a1364a10d42112395226064906ca90f1b6c3b2845108be183aa42c6db0eca185430782350cb9520e0c9913e81a3097406882dea90347ac8f284ab20b551fe11a820ea8fb24743d0547b83b6083aa3cc597082614c2a3bc73b0ab6045ca305475a6b61622a39c3b70f4551c6202886d00cd51be96a84d2a8db2334482546ba3da479429c911688af192c22b45798ec615e428f911d08b214c2392d3630e4951a635792a8a8cf026c06b54658f96241aa31c11528c3055409a545f8482195aa2ec73f0c361ddaa2dc77911a622eaa2cc23d06d5237e236851711b2237c9ad93d31152163c25a819f0a7d515e29d9455914a22eaa29c8490fa9514612d839aa89f51142c6544d86220dfaa25c6750e75512604d80dea88f07d419e5445a6361e8a959c1b502ca4acaa21c7630af61e229d8c09b2761510604d80d8a87f1e8c98d88fe839706d40e552b38b164acc2da543d8d421e82a1dc6b108224aa2a1cd31b0f49243e26c890ea8630934a1854378e7a50d6350941b28674c6c3d0543187621e8c9e08380a85f03f406e542d912e22f2a15c6b50f5950a608381c6a84f06542db54258a86161aa10c7cd0b65506e28b940788d216229fbd05b033640ca9f7c23703fd4f7e11f8656a77f11b42c453ad822a04d29cdc165271311a42c653678ac21dd299fc23f0cb54c9e07d80dca6470914477522ba45617ec939532187e610c275ac61b0ee924863a3892093573ad44d547ef81ce1fba535c79114d516463cb8590a63f1b4499152e78f2a4c7a942c3d5250919863c88660a5b70924a1052d58096506a961c2f5280d4a862e993f6a51f12e49b34a4b8ba2292a93cc4692585454e1e893de82e31e5c0b84f7380764b6a22bc5d308ad0afe2e882be9e7b03cc9f749f38eb24eb2491c79b2735245e34a933e92231e5c950490f8d9249e244cc48d1131242e0c28f3c92131e5c8a94903808a4b52480c23d13e523fe3c98f7291f71d8c94748f98f2a4efa47bc3cf264123c63c9938891c7025497248d782024b9a1c0c797070117862e785e0824b00d409245fd8ba217f20f3c03703cd101601c8404880f00e420340b1806602c2056c033015902be01980ae816700cc0594133808a04ca098c045026104be022812e825300d409440cb8086032a067c043019d033602180cc8413011c104420b808e082a103c047040d04ae01a812a824f00d4093441d8092107220fc049083d106e024841a8843012421047b58f261ed22ffc5d10bfd234648b88d08fbb248c3ee48cd9246235a407c923101d21de4788876905b23c4416482391e2208a3f1c8f10fc5220e47888e2908f23c442347ed91e21fb2440c8f111051f1e48187c690eb240c43a482b920620aa401c90310051fde48187f690df240c440485990de216241cc86f1071204e4378812901b21bc40648a9919a22a2405c8cd101523be47c932691cb23e447b48d392162422426c90b109921ee48588d290db21b443d48b590da22d2450c86d1141221643688849187230c472484991862122417c8c3105d209646188248f8b24443e24873922221ca3e1c90f0f85209e48788268e4b240439248ed91fe1c923eec8fb0e4919c647786708fb723b433840678fba019a3eac7db00cd1f4e3ea80668f931f4c03340158f9200523e3c7c700291f163e2801490d721ac437892d267122e61ec816906fe1c8c3c983810cde1c743349339124a245c45c858ea7171e4c9c5437d8f2e0df21c2c79707090dfe3cb837e87071e5c1c147a18f221e823d3c7910f4d4a063c892808b1b1e542c645898f2a16222c5c7950b15163e3ca858e8bc7173c2f145e58b9e1792a02c051280950060259400a6e31ab49b852b7809a4ada45bc79b116d22563cd8894a763012c9d846358baa18d28b6c6ab22d907ae3cc81eaa7cb09449f25335809e4cd2166c23105994c5e02793168177040405d536d8ba64db298ac05126294d5612a9354a70f01349c354238d9a4d32984c79d26114bee02892faa60708bc9815307846a4c1a107c04f041d084602782108427013c1094217809e085a218c051086110d60288434885f0144217442d80a210b2219c05108651f063cd87c0842b013c10a41f9807a07e21d1c79d074502fe01d80be817b00ec05e41dd8bb207721fec5d707f9036e02580da81bf012c06f46158baa185209bc04d026d04ee026813a8273013409c40dd8096037206bc04b01ad036602580d8818300ec0604135809a04d22f8c5d30be117d62e985f48c27175430946118baa1842307c5d50c1d07de01e81f683ff00f40ff41fb807a07ea0fec03d03f9104e01f841287371e741cd439d8f3a0e721cfc79d073d0e863ce83a0a52f1e4494b45f38ba617ca2fbc5d30bed1eb63cc87ac8977012c25d42b98d4e0ae2512c6ad1449) (ReplayFast.packedGroup 6 0x4440be8126aba712f42aa842caba3025405e55cf814205b2412c8250ff5082e1a681d10415573604580cd015e1f7c3f455cb8116033aae4c09301ee03623d9d27d25721ecaae3c7972b8e23bc43389290f65571e38c87212b8b4ce4ae1d29506f9570611b81faa68f4d1c3d05573a6f255caadfc10525a156f60cc81412b66044c3f5880302614da601f9368ab77234c3bb55b98e9e158429d55b7a70614c2adac0e701ca46daad9c091019956c607980e9209956be01a8039006e42eaad6c2d707d956ae2238f669c53020c04283729c4b38a430d8e24ab4b01f4ad255a982aa0dcaad3d4650f49569603d8372ab47020c1b95321889a4c82ad0c8d3124d567e0e881e6ab3b0a340fc559b9d360cbc77f5599875a2c12acbd597074e0ea4575559798ea0ecc59143f980a20fe2acac2cf01f60c02ac9c3b715d5564616494e6ab1f1d5ca8d53b98f3a096c37293b9074136366be84d91b19563618d94c1874253041ce558b882a14faac4c3b92b0f1a8c3d355858f3a0c6c1d086870e75560e12a839eab0321043d3557f895614faabec0c91ef955ee07f80c0aaf3054c09c557781f20372abac7f5100155ce36e868eaae302540b6556f813605b2ab6c0f7018155ae3679338a0a7067c8295569877a0c6c3d6867b0741062e0c58daaaacf0f8c12d936f0e5a0e8aab2c73d0f49558e1ce839f0e5a1a0c3e055618fc61fe2aafc07b0611557612d83a2aab711a42445555a74a5552404d3931011512ea2587acaab31d2c3da5557925653caa70c3e329c155564588568aaa71adc1df87acaaa31d543da554f8d421e9aaa6c115026d552e38d86670b1155261878352aa8f091415e55458e221e82aa1c12d06a554f61f287c0aa730ef4670418baa7a550c9b1892b031654e46ea55438b2e35f49cd8b40aa831adc3d6553d9ba6062ca9e8dd4aa7f1d2ca8d553d968205944659538aa771d5c6874de191824d8c9e6892b1bc154e6a798d0eaa6f058412183a0aa6b1b743b4842b0c1d54ce22f865caa4f07943a385e2a9e70f7c4784e1187c21ed26f0c3d90f6e1ed4334871d0709069e1d589088317062c6a18169034e38442cb8de09c23069c687818b1a8605a418a83d111824f34488837f0492321465dc6b7074a1eb20d3cd0f0316350c18a83d11ba654645a0418b8316069c6c685a11b3a145ca93858a834f11b4a93858c83172304409818b1a1e069c2d0859f0dc236746db85971afa2d04a7981651ba238443af83cd0f81069e0c585951a1e16943b3936f19762d040b281a683171ebc0c58dd2a9c7538c3d655318e9a23f2a97c3d5049a2442a96c3d5049a23049e68910aa570944152552984a20b7aa7ac2510d1d4f560b48382a53b07941984c8d8d423232940c75f1c7b15fc3c2418b83163752719c1f506853786a7a858d0b423782709c31b281a4c22708cdb71b3a549494e4de7871e1cea0d3cdb71b1a54940d3418b9a1e062c2de859d0b3e379c1e693db168237246ce8d8d1c22059420c812d0a2e11b49ea858c9bcf164ca938d0f29ea22ec4609363114a204c48e8e3307c6096c533936f27b6538471e872d074a0e8c9c38de7025a145c29f81ad227a12ac6c64de79bce4a047094e339976367409681ad019236320c5c59908fa38cc1e683db1b6e2d0465d8a6729c237441d2818a9c6738cca93c165168138ce3ce952726c654a448e86e307c6096c533936f29c21ca43b383a50b4a11c434786910d621e8c39e87431c65549e2c6846d0b16145ca9355299b6e32ec46088132a4a06a409681a72a4f36742d08d8caa4b06d45a05501862a0f44a80552388d24ef2a90c50f0b19547e9bc868eaa3b032423282c10f9e19c242dc84510b60d92a8dc7a110821ed2a8cc3b102ce0782a8bd40d074154563358588aa27024c01755118d461e8271ec75b0ea238f2a87c7610c2933163678cc482e3059c0b854738e8a51caa86c6cd2579542e3509444aa1304b420c853e9c231d6c3ae8e10aa0f1d14a82d28726a1540e18d83a0aa0323049b193cd1256244433492bca9ff07d42f84c8d8d463232a7ec75b040a27e49e5d3cb06a153ee18d839ca9f30c8410754f791961ed2991c6d1264553ce3a8812d0a2e1584a79941aa9eb16342c584690a2e379aa79d4550a79378623684691bc1069e1ed81a6a9e30f4418a8169070a19bc9de54ef876e1d143d253c784920ebc9e354ed91a61de215ec0c90da20af2a75c13b270e045c1ce53e38cca1e829d3c7dd122522769d381bc91370c549d7480f8e7a50f228dd31b283513be23680c90da212c2237c31506fd0786962837e8357055c09c41a788da03242c681ab102623020c5c1b502ca1cf43d2891912262474426880f2726202c3e6858b0b1a062c0c693e30b6a1c8c28e851b08da11bc01a844701de1594277889f113622743fb8e170fbe04a406780b106be069c198804503c21f0aa74c4710b49539e1198214a9cb01f404081c6a9c719cc33d8922a9c31b8c12d8922a9bf01fc20941cd80fe0732a6ed31b0b19536e0ac8372a9b301ec28954d782c60dfaa6ac31b067d534e1c5816e85330a6434754d182a604d2a67c1f5299b1acc2fb54cb84920e02a64c6e50d1d531e1c583e8a98b09541cd54c386361ceaa60c25b07d952fe9b1892b0f6952f63a5873d294952ee49294b98f961e82a5bc69b0e86)))) (q (q (ReplayFast.packedGroup 6 0x1ca4903478187821adc03988830f023ba2b67c2ff0e151e0603f96cd0f023d5ab66c59725fd1e063ec83c10ba6176403e81fb0d6e5b24780807311065ae4b618e9d0f022c1459e832d0bbe3cec3c18f748f033a741df81770f015b2e2e98b05167a0cb42ef8f330f063d9ab64c07300fa040c08492a09a7f34fc22f96c29187230c3ea56c78baa175c2a18430ad5f5adcb57493f8fbe02b249ec93d127e021ab5cd6b916855b16365847ead873dc47b585b11dd15b0633e85d30bae1c143838f7505163c042ef8f572d7f125cb5ec45508255ae6b5c87d8ad770bf41208706ad73072477481b518155ade0398075039d5ad62e985d517372e445cd8619172d5ace949837e9587174c2ea807100de195a484c3d715862422978d2f102b201cc0e756b182065812a29d45305d95ab60ae8087047a5ab2b57c72925e24b1c3c456ad84720a8ab55c657240d5aa6081850aad4f193c3824d3f8e52117469f56a5847207eab51cedb1daa0cb474355d785ee0f9a978c88325a10c4e17b87068243048418983328fb30efc69e8b3b0fb2059c0b18c3ea0ef09041b5505d8ba61754740c0830102195a441c07d020a03fc95047d9877e1e060b78ed08c1b23049e6837e8c1711b42c64559821214422a8c6c10e964ce202ac04500aa40ca02cc7d90acd015e44088b080ab3a0473f8049008e41dc83185510c12183402a87850f0e15243c040559cfe3a040239063009241dc2a8860d02320154aeb907c80ab15642ed8055008e418c1b8906d1cfe3a0402490770aa2183408c860920fe17e402c80570ee618cc44188b12d4a182c09b455980aa011c831837120da012483b85510c1241fc989905d25e241f43b98558a5e3011c8318e7f1d02012483b85510c1a0464aeb49ed8d664aa22a8c04720c6012483b8e811cfe27b4109802903b615449788136abaf055caeb49ed808e418c967905d009241dc042808113da41f42a48431005604da4f6c04720c608cc836823520fe01542ae87730f1a15664f6832d2039015602490770aaa011c831804920ee01542ac815502ae4bc4836907d0c121dcc83f4055864e001c02a85590c16407445687f502511566b51804720c6012483b8e811cfe1562305c05500b2054c0ab905b20fa182c2b656a5809241dc02a80590a6615242b4907cad47012483b8451089a020c298851f0a4604dab50c8771161156609b802b0232183421845518aa2156439d4a458ee62912978c08301024bc2b4fc2330425182e0239063009241dc7408e7f0b5e16c483d844f097a574c2aa92fb086600ac01686090c1604dc040807b041e4bb428586ab0e0e0b0cb48569d83a607dab4dc10125ad56e628b95b8993f1d143a18c9ead330c8412f839aad2f1854a3f860ead2b17dc11d92a8ac871cfcb2156938202042425356918e021bec347568f820a4b1aa76d4ed124d5a363ab9338ad171b34a5156898da618f438256878baa1da4b3f5685894614c2b41c6a92d030ef43d6567f8a3e1ceab3ec7550a2e5292a85d50b283559eea4987b08e1f145cb3b470d8e1e19cc38656798d56140438249f38ba227cab3bc7a126364efab3ac74f0ac259ce3d09671a8ca1dd2a13c4e108da1b0c34a87a11236244c48e889727261f3425894270b1959be9b1869528f959b6014820eacd7055409c5669a8ca1de2b33c8cd1225599648d88e50ddd26e639389b8acc7189c3ba5661812a0e7a97bc5d525ed597e07682ed015a1f7c421565da67219a41be565b8ed2183ab2cc6370da61c12b2bc23b03fd1f7618787dcacab116420956538d821a5c27286eeaca309241be564f88220ae2a57c73910be52bc1d0529b8d724a6ab26c6950f4d592e1d287a6aa132294a84564983ea1acc1505647ab76249ab22c6270bc623443bb56438c4e1782468c8d1120d59060ad9428ac7f0ec43d3563d8d2a1e82b1dc74507561e8ab1cd3430f6158de34a87450f4153fe35994fe9c271e747095635a6861bbab19c64328f61852b18c65100d2021ab17c77d0e7558b619681e68f0305543c0962b826e046608c81170e7558a604980f725ae02f4ae480d72c4f11c43729602ac4b004c00584ab019a106cb11c8850fe158860878128ac3f19cc34084a6aa1f195ca87865cac3b129424a868eac370c741b5485f8642097c1d047fb90be1feab0cc43907e2049c3fe840486e305541198370904f209c10382ab01ad12662f384990825585e0758033008a043c3e987f52c291bde37e86f70d1d58560c18126ac2704440bb812680cb0194031805f25c74b8c2b355e988b21aacaf456118d4e1962403c885100d1f96202886d0fc9583e32d960d8102161ab05c45d08b60214041878506e558260848512ac0f01ec2c35605893a144aaafc0812abd00460978011040d58062298432839b056c0e69600ac071ae4a7a47fd90da1ff2b00c15b0b0d07a601b86210c3207a2affc08500fa1442afec7830cb557ee08a92b6abf303fc96353478d2a4d1aafbc43f0e4d57d608485112be70214184449f891e127c34755f1844a00dc0228143274957be120845f0f061972af6c5870ec21cea295c52b0e7557ae08d8095071e05ca476d3c911d957a62f38412abcf1fdc3f555e582361ceaaf1c10f024d57860eb81faabbf14a439d55dd845e083aaedc5eb0cb95766092800b0159575e2a48136abab) (ReplayFast.packedGroup 6 0x2bababc43b08355d561208086aea708cc1b5575189065862ba7c6452e9b1a9c383574b902e070aba4c09301ee02f2ba3c23b25d55d161208374abef0124afb5743803200840435741802e007c043573f866e1ceaaecc7df2bb11fee3fd812aae7b01ec03e833506d55cee1fa8412ae73002c057573780920fc4a385735866e07eab99c2410cb15cc636e8610ac27051cb09572f823a05cab96c09701321a3a003c0350386205c40c87f50e4e001c09348b38ada22cc1b2572b8bd6104ab4ec22f2d395ca625580ccab67067cad956e9806a5ba2b93c0350296111cb74572587e217ec20e572385260c0ab67c6ad2d9d5c8607b92d6ae3f00ec07f808690ff10e41f8841b080a21cc43f571d8e7a1e8a168c6a7115d0b1e16382d10d1d09f6088832d024909d613a866504f9576e22c95daae37052c09393e70acd5c662659400ae2f133c2165715899e5102b89c51f0ae614c2b88c881274a000c20d46fd89361bf4286570f813a0b1c06d570d837e4c34093570b889a133ca4652bb82124aeab84c2cb0422009406d57078072110c9d24f8b8122032a485c90b1f1605ec7ca570585420a9c08080bcae07115429857018a723ac2b7fc09b269d56f607295bcadfb3b342d88ecaadf73a4458256f58d0e5bd2b7cc7e71a9234541e88c0e8fcf1f9c1e983d917b53a467488ef11e5a0cbc74756f781ca39e2b7ac2a72b820a92b79c73507fe14c2b78c737067d02ce24180ef01655bbe195814902495bb62e985d51b863704b6cc61f1b7d26ceb6c89b31dfd567e197959eadd7053c0a38e98add34e943fc8126adcf03dc04980d6adcb0cfcae056e3807a00ec153485da74a1dcc42e8364adc303ac04680acab83174c2ec95c0adbf165c2094e91adbe3a441948e88adbf0cac1968ef2ab4717542e982412b461962b6ec49d017906e635b81b90f595b6e15a8afeadb3089c1108eec9d873b0c0c2817b1d093b0e74881771d855b56b6a87d2adaf03ac0798e60971311fc5c455d98fea5762b6ac7f502555b3607d96cb859e0c22b64d6b91cb6060c74856b9830a5ae2b63c01f00d602f2b62c23d06e55b067b385b11edd47768ee8212ad73061c72456b586860db2782cf051e4e087478c4f058456088478256af88a25b1ab56ce990b623a5ab52cee302ee3b2a741ce950a723a0ab51c6e728bd58164ec8f74aa4b01f403d8374a5e3020c04283749ee3054c0e24ebf8c323742506c131141a159a75dc6191b9536ce30f8627171927664ec96b49a7f20543ff812e970b0d7c58841b98b2a06e2441c5d30baa090432c808306e91f662e985d92d4911fe2e985d5170a186c5c141b988fe1f640dc85d30baa36cc6da861b1ee911fe3ec81b90eda0efc1e083a50e5219f434285d30baa1adc30b86531106196422e84590e160a4417b84a708fe1f041e68db319b636d469e8d792d8a32d223fc5d30baa36cc66d8db51a7a36f46bc8cb50d8e0f5c23f48839106021469f4b8f86be3422446c0230179220e35b868707825b442ea85d303721db422f8659047e0a8c120807d0fb20efc2cb80bd1b4a2cec66d8d3d012a059c3f7cec11d720cb474247d983721db41df83c10cfa1a1c2e685d30baa1adc44184d52d922e3c7b8845b0fb2194cb688659048208d411f86e705460864053849d017a022404a809305ba4bc43f78b3d167e2c8c5998b3915fe1e5c34e84690d96093444684868fdf3a740da81771d7e3aec7378047056a1fba978d6a31d6e2c14667816719b127662ea89d90c3e2cfa3ecc8831ee2116c5c786b707825b240dc876d0cfa165c289870705160bf477487d9259705741ba47d99eea19f42e987d90e0e0a4479d8e9d1e025b04733832d03062c1a755c049008a3aaa7b8c8831a7e11540f44d3f8e6a5b342984b8f8d6e0f0444196c903721db42e985d525e22e3a51cc7290e6a17542eb855b097a10ba441c1b90eda0f042e985d50d6e28e497896b711062e3e96381cf0106020432c8f751ee21dcc79d4a3983721db435b96c314721db42ea85d30ca61f647ba4a398cfa174c2ea87050e160bf422f86588fb31f642e985d51b92186c6e049d98ba617545ca861b171d1f662e985d50c3e189c6df4781aa4a30220dcc3c10d6e1f64b5c87812d5e06e469f83c10d6e5ae43c096af077e276401d96d512952766b6683c103725b4435b96b90f021f643948a390f12276496586512c0a2d047ab8f010b2e2ccc27296cb1d2d4b4e337858ea597253c96949d987825ae439486b70f025abc0dc96cd14725b4474e96d713b25ab4b5149d993b24b2c04356d78d6e1f643c083c12d725abc0dc96cd14723a74b6886870ca208fcb0282a31dd205dcb568ce10b2e334c05e84e5012a3b2ab68c5d30bb208ec0fd56ad8ba617540c181772d5a5b4432b823b1e020cb479d56d18cfa174c2ec86510e1607ec1488f01065a3962b56c5d30bb25814328870303f64a8424e80bd012a3b041968eb8ac0b1a1c2e985d50cae4f7cb02922d84760a8a51cc78303d31cd429841bb898a57220dcc6b707825ae43c096af0fb21ca433e86870ba6175413287870f0a5b44042806f00ee0864119823d04725aecb6696ad2c0a3ba47808f571eea177c51c8dc11b7e2cf40dc81bb03d207449168f04adab284400c801702e628c40b38eb71d0a060c72656d38a2e162ab68d6b90782)) (q (ReplayFast.packedGroup 6 0xe02c3fc6c330fd621604a8172b107020c040865cb1031a4c31386eeb0ff136c377587da726163ac3dc1671891094e18e8252b0f31b6c3b28610b0371e5c45d88c111fa4f34336838491bf106446f89f284a7094cc0d42a78cf21a341535877807a00ec14f587582c605a45bf587384021842c38c02b02e961beaf2817484f302ac3528278b0db020403d8300b0d71a944775869847a0c021fac3f508f546b61a691acb0cf05fc8ab586584aa0c6c1dd83a0a9670eeca59546d840a51b2c31c699264561861f1985f84b60e7a720c6271c8155761f1955cac8b1a4cb22585d88d2163ac2dd72d017961660c281871f25615eb828095054d615608080c0b0a7222c24458518d8a1bc29abc02726ad613e30b81df0be118ce2248632b09b0144214802eb0974ca42c7546f8d061a1c346946eb09304140e258478c3e38c2c22d5e502d9610e084830ab0830c84c0483a2b07f5a5432d92a8a6db4db4108546d8e9a1afc30f85ff28da1dda300c6c90832237c300583d8be24a242fb583b86e60d02c1cc2db05c660de07d830ab06b17dcb4a81f6b0674f24300467188d219c447793cd117a49e2a3ad34d0a2e51d44925831812a02fac17c8e711e560b6356870ab05708141a882bb305320f442b54ab84a652aac13c6170de1609612d9308b04759ac19f58218db20bdc35687070542185c0ef981f8d361d0c2f154dd88d25374a5b581dad6a0cf2c0dc1ed03b960660b29350b02f09541505815b012217ac09c6a90f5960463af87c0a79708149e5980f8c3627e286dd0db0789603612886ad0d1d16460b487b70f6a19a4333871b0b21602e229842cb0130094014816ca89f11a4a2758078f261b3c12683d711de219c45e83852cc31c8c2c74fd381560ecc7e95493817e025cb304839876a0914173929704ee20e448f4f47a9264ce2282c5051e8d60163ad820527966012b1dd63b2782069ac02c61913f1594618883a72ca1600e1af87510eed5476368951c800f051c00348b382a222cab18c64f2c6157b62ea95ecaae71754ab955178f3a545abfcc6892ff15fde34a97f6ae1b051cb86577d82965df2b9bc4392e6d5c460249710ac671cb4b19540d8f3a5032973c46925cd4a163cb9284afff1d5cbff56a1887a5a82953c19f254d5e5e3a59796ac4b03a4b1256178282585ab07c45f2c1d4a8633a92a0affb0c54bfe57fb8db65feab46c6c12d195f5622597d4af9b0524be6427d829209f2b94c0e92e515c962229724ab3f086cacf46fd88ba1bf2b84c0fb2e115aee35696baac2b051cb0a55cd81c65732c00c1452c4158b6112962cabfb0904afe5599874e5662ac9c3b52b2551763a6945cafcb0404bf2576d84765db2a17c4c5285d07ee11d81fa8933117424c44bf88a612fabddc45d2f755e5623a9794ae6b08e4b9a55db8476576ab95c4592e555dae11a976aac871a4cb2156f58cea5bd2b70c1792dc127ce36489f2acb31a9cb2c55cb81c6572aacec2372b3956d607495b4ab6303d4ad84c8d8d2a3232481c13f120523de3cb88f691af08f446b572181265c82b87c0fb2e1d01560218054a91b1134a465405889e50120f5c67703d54c562269314a60700f498157ff87a621ac99257fd84920f4c1be57fb8eca5a5abfcd5e5014605d2bfbd4bb2d195ee618f97b8afeb060c86657f385ee54aabf8c1670b195fbe1e087acafdb4f741c157eb8b1a5fa62879338afcf197c33295c49c3f08f470f57e5846e0a3418557e3847e1972b50c14507e214e420396a10ad15f8608180c0aedb1164bb6405780ae159abefd2a903f1033e00780ceafbb03f42629440afb71b9426941fb8bd607eabecc1510e4d5f5e3568708afab05443b9856cafa700e443a872700121012be8c1012f355f3e07d9466af9b0cb409557cb82061274ae857c9a90a194abe3c2d50d1d5f160ca8f8aaf8719cc34182a0af83211c40d52bb847e4aeabdfc0a301421a3abdec0a308f512fe30184bf085d5eee381933eaf730c7401757b7805a07e2aeec1d32bb95ed626280fd0a155ece36b84712f631aac34757af8d4211a424257ad8ece2252a61c79d29855eae18e831f26f15ea616397a781f64b52bd2c46509094e9ea39830f274d581e3958788ab67113c21752a7ab66044c95342e180fe581a16cc2e10d060b62611c59d0b3e308abd1c91b15761792bd0c15327595e7e07c9440af3b0ea41bf579b812a4b5abccc6952c755e5e39e967aaf2b02dc12b80a49497106430d8a4aabc704fcaf157938aaa04da2b5d3a5116215aabc8c6a70be1230e13281fc8c67230c3195731885a5cc421855e5823a5792bc6c08b2f195e3e32992998d624a62bc6c0e3015d5e2e143868eaf13127c05e5787807211049d2578587e210e4202578388a2021ab94c0912e51574e22795d2af03113c260842caeff133cae4577d824e4f9c2b4577b82b20daabbcc5bf03915dde9d2881b037d5b7608196dc91b705f404680ef11b65d6abbac15b01fe1f962e381c68553120c3f2975a853f0a7c33d82a8aee70124b7455b78046008400c80292b6d5aa624e96a8900f201c20f52a7a54e04babb8c15b2e3d5dbe18f833eaedb17ac32c576b8c12084abb4c15d06e55d9e0be9758aecb114c218576383ee27b40fd5761894602f269fcd3f03795d7e98681bcaebb03fc96b575b81de120c0575759811a) (q (ReplayFast.packedGroup 6 0x3d4c2d78a51149a59a402c821b06aa28340b2944eacd31d44cab873d19ce164c6c183b70d4259a43d157af8e7a65b43bd8449088a5ebacb6c443088e5ebacb5cce7076e655c3b6836d248565a62c98dbcb2b71aac2cc54ff8c2e53fcc83592f88de2d1cc978ddb07621cf43d28913257265a2c97c46f168e656c43493630b2e36c4c978d82b2b7656c2378b4732d3535c607595b88de1e7ccad8b46b2cf11a46d859218db2094417b99210549654e3559952b2cb043cb74596388d223ba2c8c3d90b215aee17e96ba9067174c41958cd8f3a6332205c6b10815610612f9840ac4b10ecb1258c78d4e631acb0c5d32985631635598c4a9eb1e64a7a55278d3e549aafec45f2bf95cd60eb9734a74f1d149d3545d80fa1972468c61b11a2517246ac69f2a4e079446a595f8c6e50eacaec1472dd138d630d8e34b2b70ea41d68ce71bb65acc6455959879e2edacabc35f19cd655622d850ab17b1d94c5e59538a021c2a336c8bb118223f49e6866d07054f1e35193c6b2a304b489f594f83b2085aca6c3ab160957360c195ccb29713a444e5949a6b623e2ca3c3d10709651635798b6b28701dc01e807506e60d12463c8c70b65535e18a83d129ad4f4e36184e10ddd12ce259883fa7a620faca0d4b72cce603ac9ec3ff0c2e51a2c98cc590c3e317264ecce1193a0b9c636592986be32726b6c3151ad9641e6e386271ba96206126837ca9e31b0c270988091a32344bf7446f88de4f62956c9ff0f4111be2378751124a4a4c9ad92ad167253c456652ad87a60c54c8392ad18f911be2379541325164be0b39388b25364f4c94992f07622bacc9e992907560ec449287cb07a61d445829931327f52dc59e59318e7a4a6cc988b32b27b2d146d783150ea20f4c956593b87e6104a969d29326b64b4a189c6ad0db20c4ac9cc6d709a564de27086f4b0d71b34c3558c78da6631ac9ac6d30c6e4aa424b870896a31a8434d8b50aa3f1b5ca8f4a0d828a2832bcec1672f3964ce0e981fab2631a84a8d592f875e64a2c01c7970d9e093447757eb8e82600a956c167255a5faab31c73f2cc5377e27084e51bbd644e3cc9912b25b63bc96757eb870a19a433797eaafdf1cfc34e85e2ad671adcbf7446f874a0f4cc9496b327b22494949846f325a2d12a4dd1d7293554a63729528a52b4c542ad48b98ac216ca2c8c8b9252a1642c96c1671b5d64ae34682dcb2531d4439e9324b24f187c4f956b387a61ebc3b683772d660c9c1af836d07d24912b59c3a507a61d4418a99292d660f045758c7d02ce649ab59c3a507a60c5466c93d9160a24940b396b2b2530e94c92d9252ff9649e956837eb037606c2c75925a79a24b49ec59238cd24ce2c8ad5351b914c9618a83d32fce1e8c9929914b2435d2416e591f8ed21b7c308591d84fe0a3c347591b83023f42476c5d111da27e2c8cd3c913f1109631f87690da61094307554785ce551aaa4c35f2a91645e12a8300b22b5f9c7a35325922619a495c9324b2271b94a7a565b8dbe596a61fc167187d644618a8384822f045c09d590f8d5a1c1a9e3c3af10c24f1ac77c6d331dd61ce36d876530e564364268330b09b613430a5515aa2a58f2994c5d10d964ca2a8ec3db0ba25472c85c6870f3a1d9caf295ceb213109c1fe5907875a5ff2c82c2492ffd5aee11c97c32d75526623286ef293212b2a8ac919122623f49c99514b067046409d48a7b066229ac77c6a731dd640e22e850aaa3b0814a8e564984a25922969d2d3070964061de93090cf65a02a2ac12d02ca4e84a2a858ab0d71194c354215846a0852c7fc205313520ee337866b10762442c7ec3d1062a05a4c0d58fb8e964e62c7cc8ff0a1e4d32c7bc6c126991f6e34f87dab1eb5efc0b948338baa194c7ba42778d260b9ca93883304ed63ce0bb90ecab8b0f5c367824d2b8963c617386f0b1df18dc38348e78da21194473589f88da627ac76c7c10dc21692c75c6cf2f2d63a635392a8b1cf1a8cbcb58e58d9a1ec2c71c6ad05493a961d782490d463a92711c6271c4563862d08d88b1bf1a4c477570984625c22c6ec0f901b1636e99188bcb1b3496c92e87732485635ebf098550e1563563b3873ab1a7077c19858d186721cea895c03d06851f0e21587690dba5a5a18cd1b5225606648324317923a50f20f3c319062e1f0c40e81e6b19f03fc9684e278dae13d43844e259c4a389a8a7d1ed229e064c8ce58cd8db24e5ac06c6d93019632e3cd86e3272d57ce03f95f2b15b62b41d158c987221a3ac63c6370e11631627a98c388e2129ac5ac3bd316961bebdf986eb18306247d558bf87c651423eec7510fb962f636d860ea9eb1adc0dc94f4b177239446458b98d5e17dac5bc03f007a17dac5ac3e3304962ce4458484aa631744a9852a58d4e1c2495285f0b1631b641f658afae5a02fac56c255079562ae0b48163170162a61d1839f06360f2ac53c6b1094d55fe096875d2afe06b22f4c5e90d75550e3ae9542b14b0fb4a5958a38ec2183ac50c72d0f15627e36888ee905b013c0288614840f081c4168804b13b11a4243589b8d7e187c3a685feb133199c2435897a61a06fac4ac61f0e9a1ddac49c6b10be5223603d888c9cd300ac0168e68b123136cbd2588fa79227cac46c69f0bc1622e3a685fcafaf1b4cbeb5889ab4a02f2205c02d081660d2c43c58f0cde) (ReplayFast.packedGroup 6 0x344ac0fc3d7303d62361eb8bc2b0430f7c683581f87ba33daa4ed39329395fbe28798e4afd30f841ee8ac8acc74cf4a79430782020c1aad0c74b31f65684b3157af8eaa2dc2baac8410f6d59a61ea8380a64b0ebc992436f848a0dbab33c24d313d4b261d892c8acbf1ab4be1870a914f229c29f4c578c32315ab23c7571a21590e36087b691bf1d6446f55bb8c56597aa7fd88f117953de3ab932489671b14064954709c212ca942d39325724a12a64c6ff0d1d51f635598cca8b71d3434a861f2ce5511e34a989b2cce1e82a1fd7e911fd233623688cca8671d2cb2398fa9c6f187c30c8e36a7a315fc3c453ab8daa1d7c22b52b5b1f6139495a539f88a210c29c7c7630f154b9e350871b0e2250cca0352478e8a509a22bc6a70c8a5d3c9fe84570e0a4f443c34d9391964d44a7b87b726c61c4432f947c93ff026c0ba48d582ca50fa468c45d2ea92336366947491131a9405592e690a3138434a85b3122a1e82427c74b0f61212e297961e90931c543d0482b804a00a40b942c384620764161820e9007225c25a4011900620ac008480b85225f423eec139026a1d8c08c477b86460e8a26bc6ab0e0d02a60548db086670c6c3ce825b07420c5ebdf816c81530c5c6e3833319ce02a46ed992f1a921abcb40448b9116556a1b1c0bf306209841d043338152376c2cb80a91bb60ccc2ca8dbc866702a46ed992f1a920ccc1b14417840a373a199cd830e820d7c1878b470766105c0ef833110a2202c19944179b061a945a380ab0e820d7c0548ddb062e371c3578751266e17dc30b83ff2ab656ec44443178f2a2d1c0548ddb325e35242e7873f062e655c673830f0b2a36f4aa98c8b076607941b083310c2e186c427884b1b9e222c3ee85171b4654d46c993ab0b2e360a201c7952836145c3924363aaa6322a1b0c3b311a90c5e0548ddb325e35241de92ab0152376c2ca8dbd325e35241de85971b060c6c39f879d0ea2077ca6a835911a2373cb438da328361584a2d41e387da4c22054c0a9168d064694b83b503ca643448c412189ea1b5c9cf40a98e7a64bc6a4879d0eda02a46ea86950322078c64582550d721e84090891b1b264f2497b8dcf0c3e63fc4199627198104860548dd50d2a1cf43d08919109a246c47280a91baa078c64581910d2a04849e9996883c70ee40f1427584b653220f1c0a91baa1a5439e87a31232234c48d88e527922aec0c8847d325e35243ce875103c65fac3ba8ce70aba0c6c13a8dc72c86164c6de93d32cea368c43f96871b9e1afc2fe4275b2d210440f18dd50d2a1cf4b3a92cd1b45078e30b943b320d06460548dd50d2a1cf46c1943d1236222c41a88e5032236f427281e319160ee405584870916092c33783ff0c2e641c94881df0be9078e0f18d82832306446c1424bb1321bba0c8c5af0152375439e943d123620d4445869514a22934cb38db103c6322c1dc80ab0912121c1ff84e709c6064430b99070dda17d40ef827483231cf4a1e891d1016246446987510eea1ddc0c88361286a01620f1c73d287a2464469884d12362aecc978d490ea20484bf5877719ce0d6418d83bb067a511c0ef97ef1b8d0486054873d0c2e641ca7f86b332ae339c2f8830f076e634a054c73d325e35243ce80a90636491c6c181211b9e078c64583b92d0e368ca858db083c7360c18d879d30ca05846d896871b46145c0c6d85d26c60c5a090d247015264bc6a485f90242322c1dd98650d5a0954c2b81df03ea4b3c6e399210c36607c66088cf119a603a090d2471b061a8409085af325e352405486e70e7a294c5278a51149a1d441dc80ab0f46246c48c891d1576222c41a93c911a6202c20b8d9309f61b5c4ff8cc10496371c30d981f03c662342018db108d2121c0c8858501e621240c641918ea20d8c3bd814f02960642125c25b01561b9c3ce85d30d4e63342318489090e0ffc22085f72552077c0f8861704ea4a44a8f80f50cd2092c123810d09e217f444f83f10f8d105e39e92471b061a841dc87a312364f2444580ab0242119424483ff271e371c35392471b061cf435083b90f46246c44580ab08ca121c26e84d709120ffc3c885d126464f2441a81210dce1d4420b8dc7271f186c4f98da310f315bc966484982ca303a20bc3ff0d92176c2fb92a903be185c13a85fd0bfe105c10e840705de212443c52a58a2e4efa923c593024127fe122980f13f2371c30b92a486ab607c4ff94b6824302a439e992f1a9204846c19247191616a436b847106aa4ccca5b8dc6a48f64bc6a480a90242360c39e95110b520d5648c88d312364f243558dbd325e352418d879d0ea21db48b684f50dae11c43828617047e1dd42ae85611b465a1c6e789f91982633417d85d32d864e3c32c4121901e2474405812119160ee46458dbd1b620cce0e58c0e8243203c48d8abb08fa0eeca5998650d5a0954c2b81f51b8e60841f640a98e7a1e7cc978d490f3a1d443b6836d32ae339c18783b732d60f2c12a80a90f4a2464489884d11a64e4c19983310eee16640ef8f3b2f664a646c98db11b8e11b42ef858d248e05f42518fee8153339c1db873d0b26360c35087a31236222c6d884690246368c09080a9090e13742cd8d9282471cf4a8541218ea2655c39e8ce70b26360c1db86a10f46246c445891911a60c3c42683330662048c6d897af0242))))) (q (q (q (ReplayFast.packedGroup 6 0x3bcc2e6cce73396371a1aec1e91e5a39143ad85cd0ba6500c1ad835d1e163b746ed8dc714a229346d88b4720ba303c3a2869b036606d43d193a71b7a246c28b888b0afe164c7a18d8332da0162785c1e90e52417478581c8a80707a4b788ce69e17171c3c44e259c4a3c2c0dc8ce719160ecc5a34f0b99ce376c1db8b469c4b07a4b784a398d7e1bc226bc3ed0745105e2ea85d90556085c20b83ed1e1507a651c867d0ba6175c0f484d7280638d4b3c99ef1c4a020c20954038afe500a71ace351ee93d56041808506d5390e7b08f5a9c7f3d547704e258cfa19d4a0199ec89af07a429781e914723dd4a018e251c6a135cb1883729c6b390c2e985d51ba238d471f55abab56112c2248f64ab5756ac7b756bf8baa373ab05c5d30bae5afa7b0cf670bf63c527aaced70bf63b9a787cf611ee93be634d87432f4652da55ec5d50bb25a7a0f4cabd3086626c51c87290cfa174c33a85d50bb21c14383960b047a0424cdf821303d205745568f0f1b9e17ec77c8a4f19493be67aa85df1df12af60f4989b147219f433a8abd08b61c12cf7c15d0cfa19d42bf99edad8a1c1a55ec15d3086626c51c867d0cea17542ec85d70e0a1c1c3d6823d02125b1410997432e8201a40178ca5157a3d8678d85fb1ec167a601196dcb137610cc238dd4b08728e47ba55a3847a610a9b4cf751eae177c780505d815237627a8cd493136376a51ccf5115866714120905d26d2568c39a88e114713d46ad1864f14721cd42e985d733a2238220bc4171a29294e2de870a947336f452986870cfa17542ec824104263d44cf4870305ba03f4ad1864f0f0667ac51c84c50b5567ae0aa974328c167a67a895a30f065b0cadf99dc9ea3568c3c185d50e52174ca2f99c52c164b44b614a539b7a568c3c185d50bb2090410985d32c620dac7a88cc114a65b0c78d845d0566517c3818f28b35b35241e78d149ea30fb47a856318e6a174c2eb808302b25b0c29884970825294e33e85d30cea1754cf4945f14a61c2c08392d094a7174c2ea945f2b460da433a99ad020a06e45299630b3d301fc96859e782025d0496b59e588be677a46ec8dd33c7060c0bc8e84b3c30904cd859df847e660a712c5d30baa389277bcefb1ca2120c77b44d78cfa174c2eb8085047a135c20959dd8cfa19d438559db9c9e3b641378ed4b3b307e419d82a4ae3b5c743bb4e6f9d4239bc0cc8eb6b3af08d4108487b90f6246494b48dd91ba3a1aceac43b2dd13cbe03b807306013a4e77a8f2f065a3a4a787ceed0bbe3c3ace9c55d0a614bc639a85d30bae4ea4978815d0a6267462c98412b39f1d6420159cd8d0e19d415182f705fa4daa956c45f2a1d178695685e0b397079464559c99e023ca41378e66b38f3c0479d832d1d3967162e985d5338701fc03e86569c87175472158478ba617546e386191b9d390ec2386270c32390ac23c5d30baa611c71c59c18dda3ca2cdfc5d30bb20a2ccdec23703f166ee0059614b3731e2422f93deadff0454b7f59b788be195acdac5d30baa01f427e8656b367116c2884277848a09dacd8c45d330566be33d86830e0d384e8958e1298b7318c62f861f18b566b60829868a7d7116c9f559ab8d2a4d7acd4d1ab1fa209bc8dc59a799660b9c63e58adb15a0e72cd2ce671d3a060c7744fd7807600f485f8fd7030646aacd1c3b5077224f24f9c5730f09243e487850713e552f628b94bcb343193c3288086a8b71cf4a2d48c789b2231c9ad87cb280e1c54a1e5863b0c622f2ccfd005233605f48754eb58e9a3ad2ccec6cd109d666ea0b91eeb3331b5c33c84b90e09628e31e98a2b32f0edccbf436f8d460dbaba3c03d2e8d29d653a8a73005d665616392d4af0702f406086ad2e593296028978297cf2f9c1ef83dd17812f9e65283e117cd60a69d798290581204640881a8af3b0c44bce54cb875a532acc9d39326a166460aa954c819f019c39388850fd6033c20e42bb8d960aeacc7c3af049266361eb86cf155d662e9c9871f277d66261b69244a85b1a8c1dc87a291370f4444d44b588da4a94a1684b49fe3060c7f858df8e8a50d2c2ec91327266172996c44f086149fe3ac932c90cb173cc6f42bd849a0af4432927ea6cb173c34d93650f51661e48987a690c321841c15985a79a247c3d35669849a59a2cc1c5d50ba61962ae1c6a131392abe55799830e2e570acc1d3390e222abacc0c3af2ff965fe34a87a2acbb1d5cb2e597d875e1a8c1248869123a059c3d18717070565ee34e87430f451f6e2e7879704921f6ac05c6150c220fdcc0542bb879e35b41028865057565e622e865ab2ef08ec0fc59758642097c1d15973ae5a02eaa54d4a9252d65c689d819920e165be9b78302a65b1b24996596b8d4251caaabd3632aad65a604a802ea97f52fc2c6529183ca4a42c1dc077007a01d4c1d55b9882a56e2525c6c914954b6612a83bb25b1659e313861b1b91655e83691370332471ac90c1b5167164662ce8da0b21b167c6c2552f8f2e54ba9eac16927aa1c8c2c556678a2e05a42c741ad835a163ab30d3c10f5154be0b4846d2cce219c45e96612a5d06b646088130359641ec8c88bca6cf1d3c9b358ff8da65a5ac69c453085d5fce35697f2b13f0a0cb4d589b87622d1ac4cc7050e0e042428540a981523452b8ed4652e3952860da94a099470f7c651588f87be) (ReplayFast.packedGroup 6 0x3a5c4b8c1771bf524ce7ab960b32fe22c60708e892dae024cbb04421829e159c455887d116203cc0788e891eb63c8c21082cb1ec122c62b388b114765c447ad48c39eae582ccbf85d30baa175c98a844d264212a4209853308fa128c2c989332dae230a499cf570ba6175c22684130946582ccbf85b12d5a2ad473048c3829e159c51d88b51cc23a5c019818312c2019a3c5d97f029e3d5cb0585d30baa175c7b396c101e61e2c98a844d264212a4209853308fa28ea3c5d97f029e3d5cb0596c10f1639947b380f32b563d7c02480330fa61fd43b980591d3614cc6fc961502aa043409b478b9ebe0124cbf8f572c163d9c07996c1029e56ac74d80350f151dce7ab960b2b5665fc2e985d726d625c446187731ede3d9c73296c101e6128c74d8413006a11347af80490f1701643e98df90fea58c4b098ece8ee73d5c4b888c332fe4dacb0595ab0ba6175c3b98f351e66396474785b101e6128c01a8413089a3cc402480590fa614e43fa8ea92c2658c476047739eae582c499897111861ca43c5997f26d656ac5228f572c1665fc3b98f651d32398c07997a3154e1f4cb7e87f52c251dce7ab960b32fe06bc3b98b890b625ab473084a32f465d24b5296fd1d1237ee08896e897133d5cb05997f154e36e40798e890b265d2473049338e521e2c33e85d30cea175401a8dfb1d3239cc3b98709126529167ab897111861ca43c58043148a398ccdc8e7a954f65fc7ab87d300ce1fd445a97d51d32398cb0997a31d9925c634385d30cea17542ec821912e208ac116822704423c7c7788f0703f266fc8ee4971843217542ec8f37043e084c78c48c3954e65fc0758f572c1656ac4618971000e3a6a4b8d97f03063a6a461d97f118625c40c18e8e92e33d5cb0588c3154e65fc07580330e521e2c9b595ab17123cc402489b891872a9ccbf87290f164dac7ab960b2b56230c74c997f01d600cc7ab85d30bae1dcc6dc996927e6012474a48c3954e65fc07580330e521e2c9b58f572c1656ac0c18b8911861dcc4b889b89187230c7ae4b898ba6175c22684130b262e22553d97f26d63d5cb0595ab0baa5b04b568aa71e6a08b44618f5d26421554b0b8eae918708b4cbf818301d600cc2e985d9009257dc3e987e10fea585409597cd00160c9c77e88c301592a9ecbf8f572c165b04b5681830b5e03ac019936b2b5600fc2d88f330ee608b45538ab51eb601243e980670fea22d433e86852bc615a47568533009a5bfc26985a4956b65fc7ab85d526421554b0b8eac954f65fc0c18f572c1603ac05385d52dfa2a9c7ad9315099e5022553c1112ee524ce55a85cd154d24c629c8566808301042e989330c3618944988066926701042e985d5154224cc31680669477111c2768a3b0acd3cf62e985d53306195c3b686e71e795ca60ca9728ae035f0417656f781e203ac72b4f118092011c788536b829e053479a4edf84324dac4d94e8981e65bda6fdc035006e3a226fccf6f2e023d7a6fac5d30baa37e46fd86271be9332676f8ed505963b5c0e8810d012603dc74387350d0e1cdc751811f069e202c4138edd06860e6c3f9881d065e567c09283ad199166e62519748b2ff5de4774596d8ba6175c22c99d0b2d31134ce859658cfa174c33a85d50ca6677c38558ab8e0a5812c4dcf6709563d7a704c10d28c1381e70485cd1c0d61ee09f9964a7bf174c2ea93deafb310f4bec53df8e064f7ac23c3af0f45610e7ba99c11ed5502601f87350e6e175402893212812155408f45cb8b9659022f0c7430bc15e8e2e985d7012a128ca6f9760ac63013408a9630ade31ca439a96e5809a01442ad55138096544ab5fc2a3079559e622d85868bc31a6c2f0532d8baa175c99656318bb2175c01d9968859708c4165936aa8071274bf052ef820e3dc2796c2cf28cd3bb607c92ee9c8b04447224ebf847a0b3c1b5959507ca519cc324eb98a8e04e2739c737337e5b92736c093017539160a381249c6b0f4c6534e2581ca03c47394dd5946e549c4cd4a39846a66c22e6c61b1d7d0d767968193032a39b20f4c1e91dea294471a41e986ba0f342e68cc103d2345433e86870e6e0b6c60783d11a9228e41cd45cd9a2a0d741ed8c0e882f1bc49a2997e83d307a439487370ba617640dc8eb90bb206e42e981fd06ba34540f4872920ba17343c386171de23bfc1a48a511dd90d7668a841719823914712835d1473174c6e38ddb0d3666fc17283a503d21cdc3d4891b11ca28e46ea82f71e8528e62ea8dcf308e28e27a1c34107953c2e39485d30baa66e43c34ef58baa176411882129c8b3c2ca018f4307d207a4722835d19ce0eec77a8e34a807185c71a4f2d9d46067c7384e3583d21ca433e86750f0e1c1c71a4e459e5a303c7228b469e5b0c9c7858e2506ba19f434385d528064b3cb6882db078e0e2c7968ecea8070c9c712835d03d23a4c3f7838b078d3d3ec55987b15c53d0e33e868705b629447a741e182d20782796c61703d21ca43c3905c9e17105c6604e259c4a06e40f487290e6e174c2ec8eb9a0ba3ae43c34ef58e6e174c2ec8eb9b2ee0d022e3c15b0b8e4c42712c5d90372174c0fe8e250b9a3bd2712c5d90372174c0fe835d1c4a0e2c2e68b471d72303c722c1651b6138961ae81b9078529462ea85d9149b08d4109435dad7e38941ae81b903d2174c2ec96f103fa)) (q (ReplayFast.packedGroup 6 0x39641a08e51065a0d346664807900e240a1bdc0eb0082157cb6b876f1cca039472382cb1ca61e2c72f85fb0fe2012cb7f837a8fe3000c2e985d5007a208c54f437b808203ac2af80e51c8e0b2c72996d70ede39943c58e5f0bf61a1c39b85d51c9a207472d83a11a820dec3f848238bbe394240ec04101d6157c0728e470596394cb6b876f1cca1e2c72f85fb0006174c2ea99bf1ca2177c6df47f19cba0b3ca1740418abe03cc07086870e6e174c2ec959d0fe23a247368efb01260b2c7a08f15103a208c76583a100820d0c74b8f4d065e0dec0cb8bc8904717642e9959d1df63a5cacf82652fa1207607987f10bb2157c2e9959d1df63a241658f1503a2012c01d8093269e0434736805d01c2207441187f910de3ab441380411e9921be7a096311d863a5c1978124904f017c070834f104d1fc607281bb1cfd1f6625e87728f1713043b9c5d50bae56ca3b7c45d27bd081e1f8841a825f081c097455f81e203cc71296f703763c8a1b8c219045608b411383711e3d14de07881c280073d5c297800289e71314288442181d6584cab0842089db055c75c447f82220654b86406388764e92020c2cf01ad004e09587f52e95000ecbf8f570ba6175cb05800308b2104c23e84a3002608fc02080631e7a3a640c18e6280833d5cb05800308b2174ccbf81af2d86175cb6f996d0c2e13b2009cf5700061164b0585d30baa004ccee945e8027004ccbf8f572c16174c2eb800308b2104c25196d708fa5b7ccb686170cfa1a1c2ea80411eca3a647318f351e2e3c9401a81830452011c276847f08763d7498a84cf1cf60b74b6d44ed970617845c540419eae582c001845932fe174c2eb8413094611f4b6f86870e6e19d402096c900c63cf411d83412d7d018e73081831d2d01067ab960b000665b430b997f0ba601042f08b8300c613b2020c5d70ba63d5c00184592dbe65b4b05997f17160104276c5b11e45018ecbf8f572c16174c2eb800308b2104c25196d708fa65b42ea89671706258c2d88f331cc208a423f843d0abe3d6c5b69315099e155473c8ead03322b62020d97f1eae582c2e985d70006116420984a32dae11f4b6f996d0baa25e44ba8b8b0b623ccc730822908fe10f42af8f5b16e64c5426785551cf23ab40cc8ae080272944001c7730006004c7b78221157a3c5a009c0030ee60104001801304421dcc7ab960b32fe13b478a85b100c513b655e877286e31a1c2e986750bb23bbccec87d880c7018c02f82190ba6176455e8e8b1ca626cc3ec81f9064e09940c184ec8027000c031805f04321dcc7ab960b32fe174c2ec96c11d36004c3ec81f9064e0cec1328f45030a0dc473284edabb25d2a20ec0fb1e590dc63b980030083004c2e985d92b3a2af47824013957a26ca001c0031d3265fcb758773002601047ab960b1eca03ccad589711d9a0dc4bd18e6286e3000ccbf8f572c1656acb758e991eca03cc3b98013008200d43e987f52c2e58547048eae8027004ccbf8f572c16000c7b280f32b56174c2ea85d7262a113425484130b2611f425196eb1d3213b4731841d0306227c4b087268027000c7ab960b2b5665fc2ea83711cc6004c99085551d5e585cb5640138ee60dc420e80031cc665fc7ab960b1eca03ccad580411eba004c23e847f9eae582ccbf96eb2d5a1f4c0c187df015e002cb744013b2fe3d5cb058f6501e6174c2eb841301065bacb5687d300ce060cb0b89710fbe2214b748eaf2dfa002c009954d015e14cc26c975686e365fc7ab960b00063d9407987732b56174c2eb84a32dd65ab4209807f089a01044b895d12df9000e7ab960b32fe22c4cbf80030b621dcc7ab960b2b56230c020814f0ba6175c23f80350fa6019c3ef87f5110a22d4279841300fe28ec4b885692dfa1db41b895d11cc10dc67ad81832c2a585c09580131d5a0c9c20f83711c8513ce7ab960b32fe16c423e84a31cc2060ccdd80ae88ff65fc0018f572c165ab2001c7731eae582cad588c300821e2ccbf814f0ba6175c001847d082613cc29b841d00b214cc23f966b1d0511fe020814f083a4fcc3e987f500b2020c4b88533029e1dbc23f81831cbe14e4aa68e4a88ff1db433e867508fd1dbe3b6867d0cea3934cf1847f93b211fc0958709064e4bc229bcf572c1656ac3b988c30bae174c001847d09e621bc209808300fe01043c5997f029e0d6433e86852f465d2405e84d3004614dc01a897100b23b1c2998539026e3a8229bc14f0ba63a547428e6b09565ca43f587f11e1a1c9c45085670ada00dc53784f10a6e1dbcb22486f808265fc0a78f572c1628ec74b803500b113ce7ab960b32fe3a24ba496d680073d5cb05997f11623d5cb0595ab0ee61e2c4618003008265fc0a7886f1266107473387d300ce1f7c45084211d2a582c2548e971d0a13cc25586ed1cd64ec474649339eae582c2518e971d2a12acba48e6a90df3d5cb0595ab0ee61e2c461804132fe053c01a80670e4e228440c886f1cce128c02c93f314761db427986e70c3e37d2437d97f0306070a210c1792eb1107601a80331c91010655e8f10800765fc0a78f572c1600fc2e98421126628ec276889f11421fdc786856d0082000c74a80352c26019c76380431d565bfc73a400390de57dc001841d0c362a542c98a5a947714cccbf814f1eae582c7ad80490a723ab40aa954d1d96) (q (ReplayFast.packedGroup 6 0x3eea4bac6a9007a00fc03b8079319a660c9b4496da5164a7ccce47e7914209ac521874b00ea00fc03c87e7079a1ed4493892511a64d6ca0385151342185c30d853112ea161a3f3c96d12f21f9c4504979914209ac521874b0f6a249c49288d326b6501ca0d85151342185c30d89791479268639f803f33a61dd24bcc8a12a6a286423789fa92db25b4450826b14861cfc3a58075007e01e4493892511a64d6ca0385150a6215742c387750c2e186c4bad535147925b64b688a104d6290c39f874b00ea00fc03c93b3147a25bc39c831b0a6215742c395350c2e1dd44868abb2a4e275a4b7c25b0032005c0b683a292db22841358a4312ce2904512899a92cf1a74360862709ca58d4c7d48ed94e628944d048438f3e00042cc48218e364e62135c821000222843c98073007600f401f8079108636e45548a630bee258434886b31ba2144c13589ae9087228401e803f10862a5cca285f712c22a743598a9b0e7a23b44d34843914220840008073007a00fc03c8a37328a17dc4b086910d66144c4218a65133e298439e88edaa22244c422d27d31f5210e3c9803b007a00fc4218845157e09ae36084e5200a48349358f690dde1204135982e908b1d2c01f873d101e246448988d327261dd49b3855d0a62145428f940714f5210e4d889ad101e1b042729664904300f401f86170bea28da000c59714922284000803d2532208451888a110861a6c9af8a2a90872284538935f0d2a23b2410c8210c2e00f494c803b007e631442194bd108a29fc551953512c7187c54f48458c2e189c30d99151505210e54786271519208630b8597007a4a6401d803f15522b043a180b1318a173455b9535150e59f454840b18b2e2b0401e929910422aa2000c8a10b2e00f494c803b007e000451298c501622aa4560882194ee1a6c9af8a90816300ec01f98c50b2e00f494c80b10ee62084536935f1515208601e92990b2e00ec01f98c501621dcc39e874b10861dd42ae882090871cf4a5c8906904300f494c87730e7a00fc3d089191226234c93e9367333a1dde9668a6881631d2c01f8a9d155629e439f999d124e234c3ba93670aba4b34544400180ee01e401e92990cba228401d900921de00045548dd10d261b042cb8ac1152225bc0be9394800300f403b807925321974877803b2012165c4508001157e2a8c39e869b0f422a3c4b6891302fa664a000c03d242243bc01d90090b2e0004877803b201201d40398977030647c48f7400191421b043a5847d05561cf434a89632c7a4d1c48c826f01da088c17688d3108a210c3bb88210fbe000405849638e7a0cbc196971c92c300f401f86a70bed24ce2e78f3e9143228452748b180ea00fc03c88b091db1dcc5128aa29187006400b801b003a2a6c6e88a7515062a8c5588561149522d6348869b0d2a62dc55148a192fe006400b816d114222d41e683e3129628444f883b1062a078451848b58dc6604445a88a1118601d42d780790b0e01cc0e3879f007600f42cc847d253223b40da8933152229ec2b090b11f9a05f48b14933803201d409b803b036a504478e85af003a01e40b2915b22c606942d2915d09525c5c8af853910fd23b601d803f12de256c4b289570e7a1a6c387967512a6189cc62896c918700fc28f853100e6005c2d080d900ea22d42d781c70076006495b894b146206d48ae8165282206948ad48b5946622d401f85bb0a6122d64a588a10032005c28a8739146205b40b2955d0b1628449b183b1123a65f44cd8a252c9a2902450c8a11466165452448b18e561d9c2c38530914301d403985af038e00ec00c801700f229244a581b50b2e28c40b68a2902ca3c747d58483015645844cd8a250a2522169de866f27a921be0b4873d10531a84a274827a3420cbc8dd4825a9ea0f0a411c7390a6120768ad90532215201e2c5858d0a2e11a452b460d8c1a162a3f8c3bd24311f167ca90a902f2425a3c5c14d21a11dce34d86a313511dbe39e96748abf013c025868d0d020b8a0e0d70103811136226993a84fb58b4412827c886b33041bdc3d9194d08260c981411a7d031e66e81bc80bf1e643ce83c680af0a0ca5640538eb623b200ac0151d65010624e8598802b0054070800307fe1cd4298815b0fc9005602b80410e6a1cdc21a80151dc603a4738811f06f5005602084351d6e044c00a99e900ad00560208eb700ae174c2ec837b1ce2039c0488ed92b3a1dbc76a8ef50fb2000c0208ee107e23b9c029805f00723b5c71f81d1002a1f1444288292e4a031c1044435808210d477197cb00ad10d602b804100ba017c07085d30bb203a407a8e711db20decace8f2d19910dee01d85d90bae544a02bc05700c35bcc001405781c2015c96380411dd1015e1bd80570b8203bc7b5405786f603bc02087290e6a015c2ad859b0ee6157a02bc37b008210d43c5806100ae170c75140618b863b9202bc5af01da038c020805d00c2000c2e18e711db23b843b782cb07e214e471f8057083d1e2e1bd80ef0082157e2df8ee2886b0dec07180ef0baa175c9968435099e39e21bdc0411c9e157c2df837a8abf000c1ff873502b614c21bdc0411c9e03840e34041808203ac1bd8e4b00c25b5c0728e470abe0b2c729876f1cca1e2c72f85fb2fba39340c987f100060fc402580e10e6e175472488070a72398c22d8e1f1ce6) (ReplayFast.packedGroup 6 0x2c43c9807500e601dc03c87a926ca246c55d890501561204946893c920b1ea4489927d26fe246c41a80b1048a1a8413d81e513a51f1e200800112c21f1c4a989051321254e20080b112c21f1c35086cf12a626a450f8245075e25d24a9c40112c21f1c4cd87431d4a254c1dc894492a71d0c75287a9122649f49bf89ee8f8f00f495583a5000228dc4de87a9122649f49bf89f0880300f420087c707764aaa3e3c4010d5a1f1c508803f299e02c43508001146e3d8c4de47c78f3e0e943e3440181621a84200895712a658ec4eb49538d5a254c1d296e304aa28424a9c95312ae1b3c20080b10d423d1c3a587550eae27ec504803f2e25254e3a1874512d91996000803f0e961d544e79713138910060008967137902c63328401145200ec01f98c50162258451b869b12a6259e1ee89f092a700044c340b181621a6c474c961146d02c601d803f318a02c44ee935f13c102c63a280b12976259a058c03b007e63143a587550ea602c4b89801d00f210b454088b58da6628a200c665080200f401f8a6113d226b494c86b915461a6c47488b50e961d546e89713150523a600089cd07ba281a45ac74500022734367963b1e8e28841d282552dc5199620088b5145200f401f89530bee1e7c47486650f8f01a4ca14665874a0eec3e386650cbe1a6c50f97ff14051f1e01d803f318a00043e38977049a261a474c03b007e63143b988e8916b1004000807300ee29844d68309007a4a645518743116a00044e6803b053e4b641d28f03144110062008a410d4600f44bc92ab074a28a4000803b007e63144c2898793864d7c4e34985807e1b3cbcb80b12e261e9c489927d26fe4d344fd49798d4600ec01f8979142a63143e349798d460ebc1248977b31a255a4bac3d7155d24164e589bb136e1d0c48247c7942e4d7c50d44019482275c00089bd145200ec01f98c5252e244c93e937f0f8e5c4c20040b1807600fc53198c501611f1e1da86a300021f1c53198eb13811f1e94b891324fa00ec01f98c50f8e02c24b7c73d0e8a27aa4b6c96113c9259e000803b007e55ac99c89c10d9a63144e141a787ae069a4abc0011379254e35586ad133d254601f82b9078a2a7a4a0c8412c7924de36083df2fed24363558068920b1d5c99248eb807a00fc35885f691431b0437848438ec218f4903453b807a00fca66451d8e86542a000c53b000214744214001800200fcb8988a1007a280c4fd9299057227d450386c106aa27f2421c53b108628dc000803f05722902421c8eb108628da475c8a10eae292448288eb2675241634c88a1124a4a4c3e59981252e275c508964b2431210e45086c1000200fcb89803d253217dc35989a3133e0d544d247e9808a61ea29dc53b10861fa243cc7610c7a1e12421c001114200fcb8988e10b26165439594b715262a24532846928ea1b043638abf157218f471e47e98a761fa2403d35b280d1fa63f488a1007e0004b8989fb296e282c2cb89f513fa2504234851728ea1b043638a07140a289435489952d12135444447e994661fa4492892b26b61f34a5b88430002165c01f97131462201c4a8941b12ad201e01f80012e26201c01d816510f214c42ae85b511db05e40bb8f9e90f31454a03898490872a4c01f80012e262a249ad85170b1625dc0b2898e8fd3210c450875700024f643d893990d9a1d8401d803f00ee28445158a410c7a631451487e714921aa4b4092068fcf1d0ca1e453b91421fa43ab891324fa210c29d87e690872284a7993b3131914ee3f480010ec218f429d855d0f0914ee29d8001007e5c4c450891324fa53cc4c3453b80021b64c51841511421d5c48c88a50a76145c51847e9800200fcb89891324fa4e4c450803b13f6508c4fb98f7140e63144fa941b13f91f9e9cc8a408f8f66744fb477780ea01dc1b945f38d4e17ca393c3b7126d15961de8a108a3b651451b44019456508c516405b92260f3493e87b4800300042b18a310a3a100402d8a2d286e29222b1c03f10f114762ca80008803016c00088a10b2a2a44560936114ee10042cd8a8688031d5428b8355294a1b043a18dd112c22aa21aac46928e9016e000805b0b26298a02dc00111420d542c98a5d328a258453288b514b252f402d43558002164c450859514b22994a5e869b00b7295c9af859b14a9000602d80011451016e02d8a3084d70d7c1878330848f00ec01f900924da120c93b408f83ca0d5202dc26b0d3a290c39f88a10e96173c0008793002e0074234805b011e1574123847b14da5684366999d26c22a6c4948927153a1b6435488ef11a61e6412187750d1e186c2ea8a98848f01d403c826b1486016c04785870a3e157434e873f11421d2c2ed8077048e1dd44868905157649f42f1840115321754a9a87690cba2804512846f134e28740f294c313c510069d988a0848f185c30d95351531023e450803f08d21d2c29885150e7216249b1892b0f6a0f34500846f12de287202dc46904d61a7452185cf11421e4c15580310fce210c2ae85610ac615943bb86cd09b2667449489251256222c44b88ef26b61f3495897a5095a12c404794070b1a4abc0bc80eb08020124be2851d0fd61fa43e387270fbe091c02d4777807e1dda421c017000200743f3847b114209ac5218967108600ec00c896d14f229cc476895312ea05cc0558a1702ce)))) (q (q (ReplayFast.packedGroup 6 0x1d403483750bfe23a4521846b0c2e119c4f887a928ca5faa235c5f3146e18d4000801b00ee11ac2f18a3c88d700044de801b00ee17e4108846a8c6b00044de801b00ee1d941088a3d08d727c41af846a8be700f401f85f28bff007452445e3841e18d2034c01d00d229222b2c01d121a28a2034c031149e01dc01f82b9003a1d7c03492070d5a185c4cd887b1ba914eeb2881e525722482235c2050f1d118e2b0924e803b0074000807300ee604c3d686b7060a26f44cd8a4105ce118a233c46b08cd118e00e803b007a098e9188fe704e647f200ec2630aca0072131c01d077a12dc000826304ef0f949ed426384ee185c3cb8073003a000400d8017077a0f041318f2f074a12dcca28799007600f403b80790cae1aa436a870b11321a3cce48995062a26aa13bc01d00020f0479784b703ce290400e84b7078209dc1de83a5048f00044de899b05ce091a15dc18302ee3eb213bc001003601dc0e7c20f30f1007613b81cf096e6514000801b00ee01e4107801d0eca61e432e83e51129007613b8077039e0e9425b994500f2196400e86a90daa1c1c1728247800226f451e8a1113e2093415d401d8f5600040398077061201e40e799450cb2006c13b8019064a083c25b85950f3200ec00e803d0b2e22c428983c303720a8c39d86830d1a145428f973125aa134c12388c286c3118c4b14247b28a290c51b8247145109de1df81cf328a09dc5218a37147a252c4eb89f113361d0430d830f06be0d8213bc0770002006c10783bf1e5e073c25b99450f3201cc03c85d50db61d949ed86110712199432e41cf874a12dcca280770ebe14ecaa981cf240e210c30b8001137a28dc4eb899b04ee29020e7c53b0b2a01d403981cf000212dcaa98f2f0ebe65143cc801900ee01e42f183890716481c1b581350cae1b542ff86658d521c2c44c868e8bff005c000807301ae00f44bf89d706ba1fba2f1c077096e1d7cca28079116e5aaa2b1c03b242d15463a3929c8a7712dc3af807700ea0dac3c4801b00320c943cc8529078606e439d44b78062293a123c47d0b2a6514039807700f21b9c313865d0a26091a240c20524fd118e313861b15610f9e3ca867083cf1aa436a87068063255c4b389570062079c520800100e601dc18486cf0f5e00ec01e848113360b9c23187f1142227c41f399051fc647ea240c9570062079c000807300ee0c24367803b007a1adcc3b935505460e9450882432ffe27c2101c03d007e62dc2fa8691304d02c61968fea806302c45248031074a604a018c03112ae1b3c240820313ad1206ca28a37006207944a58fd70b2a5ada235c03d06520cac85f4467807a480419790d288c765141328001007a3cbc4eb8a3703ca47f2101d813077a2844c8289f0806300c40589813149100c605880311491079e0588a48806312044cd8031077e0e9450889d712ae0c44ae2874b148500c64cd83bf142201e43cc86a9133612dc2409945074a00ec01e8463054666bc30b8597007e14ec01887550ea65c4c540403192ae0f5c367824d2b8e1ecc46780312ad65714494871706224f244ed892f13ca279c23584670bc617fc10181e688c7255c12683d700f21e6435484b7037265141d286cf007600fc14085510dae6314347853b08c6571a2a8c957049a0f5cca286cf0b2e14ecae385512b8a0c444ed846513b915463a98a3c8a77006c03b80010422255c29d83112b8a1d4c4a8869d14bd14ee4ed869d13c912de369863d1ff21d841e298a32d120a043c293050b8a12dc246989889030e944ab86cf07820ef44cb824d2ffe2652200c03d007e624a157c00100e600ec01e80770d72095418482a281631004157891324fa02c4332939888030abc489927d016263dc9bf89fb055e244c93e80b1007e5c4cc7d8a08855f0abc05886950d8200f4b1e94b70f4e1d141d2840112522394240929913ca259490c963f143d1206000803d007e270452e89db0bea533c30b98f1133d1006058963d0e224e62157c53b01621a543738073007600f401f807908fa144c2b184e50802483480282af1236203ca1e87e70f4e25bc5548273299e26ba157c07300f214ec05886e708fa144c01d856309ca1004802803f24d6120401e920d1ed21b0439386950f26000447288ef0dde1bd430b85df0bea2aa44e582af0aa110062b180b10d821c9cc7b8001007e5c4c200472789ca1a54000803d007e24a449288e50f961bbc37a87e70f4e185c17283a50bea61dc4e582e71351158e29d80b10d2a00fc2b18db92e26257c39389250f9665aca5b87a713c62a5c1dc94cf134d1c9e29d890514f9158e29d8001139202c439e963d122649f49bf8a008a7714ec2c98a288a771f1c05886950d82158c1aa963d0e862a3429d895b134a0ee43d345638ac600fca1e87a70e7a1d141d28a8713be1c9c8954905b1ee02c23e3c91324fa02c436085630f8e4d3453d47c7922649f405886c100020d54200c9c526fe27ea058c4010f8e374439e874b0002273436780b1294650f23e3c0010802273436780b1007e5c4c5418355151d1c9e39c88e0880325843e384010162000439389b51322272c0f28001132226d43cf803b007a24ec1e58fd28e4f10043e389051352264c39387a9122649f49bf8994920b1f1c482896d252e244c93e937f1405241603a807300ee01e4cd182450d9e) (q (ReplayFast.packedGroup 6 0x283c4cc81f525360954359985730c927062bf89bd8ebe1e224ddcfa9200e14e480149b78b2a291a4dac033006e00e490497e5200126ce3569371134222ba4d8c12d26f64af24d7d92b2fb526b618794fc9357191416849a9806e00e477c49a7806600e4aad49a5876219c24d1c6b304aa0eecc3281f52536615a000c00127d5268600099a0933f000465244578002115a4cdc0012755265e000951e932b0004c264505800214124c9c0012f55264600097b8931f000470f498d80024aea4c3c0012961261600094ae92ff0004ab949798002545a4bbc001281925d600092a092df0004a0743fb80020fea480c001120125b600093e092cf00049bc496580024d624b1c00127052586000934e92bf000497a495b80024baa017c001005d021e000808692af1b3c46741ad819206b24a9c21d0452486a178c14310b60bc24a8cff704de48124a5c6d5316125163cd98d4927b0004399832306420954a8f493ba872162a497c7350e561cc4c1949218002116c9e7490da7ee06940ce9116920b0edca5448eb82ce4b22031c04900c50826089820891d30124bec48e78636384a46fc0fb1d7d0dbe3c8836e91a31e449b242bd87aa0af2467c755287d06463a281908fe31d743f847ef8d161fba23fc17708fd080e26d820284eb1e7413a437b87c20dea462c6a3308d230e340980a91731d14ccb48b18d92237a440c73d288d003e09f800e840f10e4103487b82ee391201ec4790079219e07297c4908701fccda45258a4a642226ec51f09b920e63c893a68fe3145ca2a47ef8cf651ba3f6c75b27951f9e3c9986a8f8f1aacc9a47b38d0a5fe2092c0392e6d02be34b9890802f000422f823f1425003e0878124800b120cbe987e1015e001400780168f1f0a34be8406381e6018a3bbcc0d17d20ebc5d4477387720ed458644af895e0ee41db8c6c8e8f1d8cb3f47278762535a338c1632cd119960b48de1277918663b4882c8bff19cc33c84d28be706740d2911089bb014402685730ec6156a062c46509ba0314258427d88b2104432c41d183a209f22f1c4d109961a3a2b2c3c907960e3c1a0456381f24b4208cc155026a04e42ab811880331aac45a83c50baa07ac7fc968900320b0c98096908a1b19047e245078976037406c85110a16027436c97b0896f0004468447f81ca11fa257d5931609106e3f68881019a003c20d440787e210e420344178066038c3e44401afc202f414a972c86eb1e7418d968686c301fc03e865a855f1d3c36184190c3e17f428384ac855b17ec614425d8882112493342478d86239444b84db293108464698f530ea20d7cbf583510c2e61ca101c4650d8612b20e7c76313e5036e272941b2726231445c40d580021ccc9f0939680f343640c18ff680ef009cc38407588861012039cc4d17ca0f4c5f8403f863e0d0a01ec25d01aa0292018c869279a4d8c48f858f0cc61e9a00ec001010e387c11f87868037000408492bb1c3e1e1a00cc6ab0da613fc31f8704802f00e4241844128e1000600b801d000226f4508803d0eee006400b80310002006c01f8a4f137a27c43af8315079e01cc1ac9805147a1b6ca9e4073803600044de801d007b27c42ff8019007a0d141d296611ad900fe00b80310002293c520803b87ca22da00dc0171421006600b801d000201cc01d801b007a00fc03b80191376287c2fb88eb0bea533c353820f13de28544cb830514420b9c03a8a230c7225146a080ab040a3f6203ac017000200644dd803f003a287ca678997007a17dc3538a2105ce1b142fa86170bfe1cf49a34019803a00fc00c94cf146d006601e803f003217dc51b40199336036c2ff83af039e17fc1d789570002006c03b820f042223d403a8079079e35b49e6891f0f461cf400c8aa880f3280c3538a0680eb00c403a807300ee01e437386c505ce1bc41018617155a2aa4c3c8360842317fc94987cb1ada1e8c39e8a08839f005c01e803f146e17d43538639048e290206dc5ff007a00fc34885f70ee5006601e803f0bea185c2fb86a70bfe1c5c39e98811ba2219c31c93c9140e27e455840178062293c06d8075003204d400e8073007a4aac0e280170002035c18d983b00ee006c10783bb007626f44cd894b13e225fc1738a41078a159451e80ab040a3dfc7df81991f49036e00e8001007a4aac1dd8f2f00ea01cc00b80d7038a036c2cf89bd129625fc51580c9209a00ec7c081832025036e00e807300ea00f495581c500020eec79789bd129627c44bf8a3307b606d48da838b0ac501a67d081991ef5007600e8001003601dc03484b701b60ab430b8211157e29942008aab0c32073c55c421181b628a4108899b000226f44eb82ad0c2e10042f98839146d0ab60348a4112ae036c4eb801d0d8a292451487450d2a08444cd83b505ce105a108c00100e601dc0348309003a0abc1ba40db8bc628ac4ab85f30bfe1a5c4eb87910e8a1e8426d86970da21194039807900d2178c23e850d096e005c00080db003601dc48d8913112e239437a86ef0c2e19942578e77082a239cc5e82ad04224182332c4db0d2e000400d807705620ad4473820f1e2518d634684a68bc700c42f18a4e8be701a452045e38b42275c2ff87450f2201a45208a2d146227c428b830f0eba5452235c19d034a4412233c74128d90dd61e3987680d3275c0188a4f00ee) (ReplayFast.packedGroup 6 0x26c63aa89b096572c345ee83dd17712c361f08ca295eb2b7c0558bae92171f140c3890a958f374427284e11bc52b063b4855a957f590cc7d8be6957354844274ab78156556a55acaa7158e2ac68289159033e4422557d59716091f167ac87c4955b43ec8ad8199207d2aae55581a3032e06848104aab903a06540c9902a80170ad40054aa996462b340b48b38954f2f2c66d81b516092a8e7c0901302fa40e254fcfdf218e05f48b94a9d843a08a488f4a9b87fa264254ccf890956400a54bd01d0956439a4a8c225045247f2131c263283e254251dd0d3203a427c84790c5028628ea54ac37d10d24d8c2cb931916662a4e59b941b16712a065a08a7d0d521eb41d28a81061a2b342cb8b3902d20dfc43493630b1a11a45994a91881200ba547c2ab07c9200e1028419100523be35182450f2211b43688a8f11de22f448d93bf0e2a5442547c71f0e2659da546c8412a212a2ea1d8b3c95131384361846d095a4ed4b1e4a878e7a2142541cb4116862cec59b8b3901b62cca326c72d0f0e192c3268086950329f453fcacd07a22c4253ec31b1645251e4a383af12f529ee28b9457254929e63b288948ccb11a43324a778d2e23944458485327a1bba47bcd4711ee344a416c761105929d64b29340896f164c599415982b2041c25b4a7384a2174c359868e81ab1cdc06a4a71a57249f418a83d32cb929be351998e90af147c2b885309007032436893af3052215c33788028003012c0004a6d850e29a60ea81f694cb052c0a78151214d298e342867d09a5028604d80a105bd17ae2f597b72e55298625195d0859b074c166804f08b217ac981991d12ca5cea52fc8412879297681c9155033243d252dd09922b6060c7d94a2d804a28b252cc1db0425295e1e78b208c1b059c3064a5587f228542184a51829205348414a4fa25a451c8a1908b01e2012421c897094973d3c5fc4a4982ca255a523d6070a6129163ab87530eaa347a521c5b1233522262728888948302ac4dd4a3f82fa05e4855456d888e15b251ec0fb010d28ee1a692a6946f434c85a909f1f3e43148478179133128d65198ad7187e2fc2519ca33165605946ad4a3382c605a45bb4a31a38e493c2d8924c945f11c436e84d2945b008c1924a2b809e08d40434053861e014a514c9292c8514ee445935b0f9a28120ebc1d703f90e9e18883a70a752826124991093eb27d47e391c9031242aa4faca09030a27d2513c4e509b22d8a512cb87169e136c5b04911862a09244884a2387ba2bfa50ec75d080501ce03983d9143909ce1398a218bbe320250fd17723361bb48cf43e7875a0f9a50ecd2b07a2359a50dca1b19360f845e34a1b87ba0f7c5da4a198a2e1832408c12d102102c60c180b11fa9285e8de91a5065a42aa50ac02b005a0c921f3c2490d4a0f9a509c2d509761a3a508c9f915e9283e33187150b11282e3a283ab29ed28267f890d4940f0f640b48d92940b11a434b84e512661632501c31d03f12806abc913e93fb08a44dc47758b6e24543d345fd80f60daa29ac74f2662234ca9885fd0a6a1dd24fdc46909ca27de0b281b527ae16324fad0ab030e3e5a4f9c35f0ea21de24f8c1891f851846b4b8611089a57bc29849ef841e08cc11a878693d71e54c2549e9810653624f3c23b04820d024f2c4fd05f6034c2ff870a93c71b1c3608cc493c309bcb7049df847a08e414f49dd8d521b5438249db821e5bba4ebd72d2f11275601980ed2749273e07c97149263051421e8930939b03bcbb349cb8742217c39b893b8646265a499c5b702f26272478c5a1196120de36184e1138d1faec0f8e3519411c6e2e9873a825f52541c040118e221c6c49d400d87021ed43db93632a95002e10e80110fd6032c005800d025d1c761eb956a8cd308dc19e4385862a059c1c24381939e23c44e687ab13960e043b086d310590e064e589cf139a0e94478892b26ee20dc3c985971af62cfc1c095532d06320c66f871d0e921d8c99c8d9b1a1a19a435e851728360c3c13c88bb12660b94ba78dbe8e3b24ac9bb8a3f106e275499c86690d7a115c9488dbe870324ac9bb8d410e3a0e024eac7571a1920b631e8ff92d1220b43c3878508b6057400d49cb939e24acb2188691682272c64295532d66350cbce8ce09397273c49596431682165c6be93771b9227341d288f1106e21a435289d50156275c99c89cb0cd209ec0ef81e51b8218e499b49cd939e24ac4e649d782ce532a4eac92b2c8654ea4e6d643302627321c0c92b10d20dfc391838093a71c8c1bf48f1925655644788d10939f24acaac89cf123a1ed43db88f10e22197c3d08d32939f24acb21891d13a627544eb938b0f6a1edc388865f0f42273c69849d7925655424eac92b11e1274e49588f112561edc495891d0cbe274caa287b493a724ac9bb8d2e939f34849e28d1a939b23c468749cbaa72350a38ecd4102ce2cfa1c0c60d07021c74c9149c988ba144a303c607259d271e2d998bb0ddd2716a0d81672fd9270e238969301f64c8426949b785ce61424d4c79532c5269e4b183fc93330d3410449498d621e74347934104c2102c017488f806600dc01c80351f1e128c85d480d8d2a5604c7b41f58c8a1c120c7c9b7145e00cc01a8949135228d40fa8593144e2664447880d031e05944be49998d42269a0fac949074a0edc1d883b913aa))) (q (ReplayFast.packedGroup 6 0x61e4c5e83f7260933c63a1874519e138c62e785d11c613c0e7818c868faf0f643eb4f0398e664bc63a4e099c12321a77ec54331793be6c30820e9dc71b8c16e4ec192ce134a70ed131247e0d3c90a429b85365e2a6e2c6950d263712707ccaf05ce31e2563cac71b71269e4d3802e9c0b38bc313861f0d2a1cf47078e1d0e1e3812413d1f51b210ca641390a1214e0ca48544e379a624c34b09432f9c6e0cbc86b832d24053a26925920b065a43a2720c1492dd138de197832b065242f2717ce371c8238ba4b8c14712e10cbe8ff90cf065e490273fc049008e010c82f4e7785160c0a651c45f27453156a34845f1d99288601a803900663e62273d7632bc2328a07ace7701e9097662a825d24de10e493440058bea001473f91c11d82139a4f0c049144113ce07084f31c95206e2a182e125d900de7718037102e206c3ef87f5037e3be47448f9b13c242f277dc43b08824502095ce61006e06f440d8efb025608a4111911a8257398401b812b00c6139487f908908423e9a77dce61037a205c3fa80452bc63be4ca5812a9df308a411190b69d333a648418143214d3bc622f865d2f9202047164ebb9d765b646e14eef8caa3bba73bc0f11ced03d673b80f501da3f2a01bc035006e00cc7c74eef85c24eec2c34ee7872a1cea772cbb705ce2ea272bc003053e395c7908f2704e63bba62bc4e109ca35ca627cc5718a6187c6274e2d88a2509212ec43b04b93156314862f0c4238b2556cc5518a6516c627481d955a207262bc62718ad3b8e0a0814d2269305e114821d235d138e27484e3182d258608f89609cd3175c7344ebb8c4e3aea770c1a122b106feb0995e3220104aead78e61037e205c40d87f500c604ac02295e32f0e438a095ce61037e205c3fa812b21113b6627184df1ae50176022805c9d9f41040cc90fc9d9b196c329823b31713b2e73d8c02937300e407989b8880b01142024e2383264662555c0f11c45207640e8aab206a06948784dd59baa388a095d613025643dc19690f29cc3051c7304ec7870e1cea6eac0f51ba924fe04581992616032c40b82e7127d075e0eb81fd1947176439d49b9888226e22efc10f2c310d96112832d06c90fde1fb842c882f105c70b95ca89cf476c3f49110880b0124023912480bb011c0219022800b001476091c5044e4682002c4d523b6001402e84e70bbd001626a91db080a39fc74c8ca30fd2001488645df9f7a469c077800489cf03bc27584e71f9e3f242ef8df09d83089411691a89d7f013c1188086904f209c195832d23453ae6835819b204d3abe8349177033e44ba756d1b920d206648974ea5a372064c8974e8d921a41d48ec8199227d378e7468de290cf466443390789d43089c11091f69d3700d4b6a485d845a21723c5ca650f1521eeaf3887a999b03bc0798fd08bd333346dc428f851e17a274cc149028e04fc8834e959e563ca439d46318ff21f8cbb3462b81e648e2311c6310c56188c7164a3d809628f2747c0e11ce2012c0434e8d9d1a06540c9900a9d1b420c0cf900e9cff42bc8ed90a721063e3485990ad028639fa745d2fb31792ab65558aad033a066c80f4e89a13a018c84d4e858f82169a741d2f32f8e0f92224c44924ee10fc9384449889210ec93a4e7f845a001273cc237047a0d1273bce7701d603cc7f24e779f8203bc8db4e4b9c9641340718fc09ce339c473c8e769cf713942708c109ccb399482b4e7981de03a47be4e779f96038c82b4e7181d603cc0728f869cdb2a5c51d4e6ba2ca416c0cf91169c8b440c8a690332e524522007c45b0dce46e486590691fce44bc00781990ff22ebc3f18e4513d139962f991d29cc741ec0cc914c9cc305340a090849cbf07e41a04e23ab6a56c48334ccd8c3e388a009c147002530fe6668c3f2015397611b823d0681392e07580e51f01391e60586271809391623e978c9c87384c2d24e3588be161a712cd911b9a22c46d74cb9976e32cc6588cb9116232ba70fc45907e6113431c842e9c271b84a9e4e0985ce32f254dc513097a12e40358a9a9bf742bc8458199203526fe069810a933b26fc173899c94a34214853819920290bb611482ed028629426fac22906c920de34a88368ff7466c8f5819322991aee2f386ba8297051c0a5436582921fec1b24de3a01a42440cc908090b7136c6c442ed90b60bb26eac0e720ad372627184e91af135b60cc91009a7f1da49674d338b6215b2698c1470379346e0278d1a9443010c817426f84de2882697c0e701da3df2695c10f026504ae0a398970255348664082e7196d347e8a8819920fd346e4c8802f03a60d0a0a5c14b027e444a66ec141029e4232666c199033a421a664d0ef175e4542662c5d90cea1cdcbef8340994b31fc1738cb48a6f051c095930d0a6d328e7d18fc9088a1fa264dc2d72bb92176225885c987f066c80c4bf9811224fa5f3c2b3056e40425f2c1030a252f262aa813a978f1fac6604405a1661fa488a4009828e584c4b887f9001221dc2024bb5828e05dcb0981932ebd2ebe2c385331717240caba95e2971311442a48b8782ae161a46dc44111b52e0e3cd85a6855311041f882a896ef19d434284a683033f340c0916296db487c10e922e819706f478480ca8ffb1ff4203492f8a9e24ba067c043095610ec0674b6382ae267a5b0c5bd093627a25a7c231041d) (q (ReplayFast.packedGroup 6 0x4362613c26315d5047e79a9165222e06848ec40cf9fce40243769004800b033c37385bb023e169477b800493271ca4c764005819e16ec75786e70b8206ac08f968f143239c412c852f1c5e0b84777899305160f04a6692cb1de2309c78486290866505c0024f09a1723aec7848f41213d3cd679a91930336440a79ac19729053bde3708e2f05c21e6c77796cb052663b43948aa284b301c40368586823f033c2dd852f0a5238bc17086e70b821e6c0958eaf0f5606ac2d286e11dee012c2f19719099e4b5404e825907fa0b5401798ed0e5a047a77bc0cf0b761e6c1708e2f0dce17040958eaf0f561694370985b03563bdc17686291f3a3cf277dcad91c022b7c31392769def033c767c5bb03992a7e54f90ca9d5f16ec2cc4aa3899666522e0c45b0b8227a42c34a9fa1de1bb48754a9d817a0a74b964a95850a524244ec2291139297682a8ecf032a064c8164a4f82025b1c00e4a1985226152176ce6b05da41240cc9102938b116c28949938f360c2c184829305021b8c05281ab12c21a3a4a9c6e329e924fe5108193153a423c7d488db22890d9639d8787066a481a095c6e70baa174ccdb9842808f011c5108fe7246a48bc8659177043e236a01bca2501ea00dc0958953127e42748be836522d124fe0c98a4e825728dc095917f06ca45aa095c4050326044489b8a9d1df6390201bc1bd025600da421d0491f7624fc88142ed832a064c819424394ba090c0ca81932049090e826819f2209033e2c185810ebe090c02580cf03cb03ec00e40cf819e090cb908f35098a16042bf81c905da17642e9873725fe610c46e99770f060d045998b3d160a2bac0f28ef685db3cd4121857f0ebe63b43cd85290b321eac39d85e3070e0b541f242bba38e4594cd491b12356074485a42438afe1d7c79a98ed0dc2033c2c0879b0dce0aec12183031d4a4dbc16482c5078614a429787ab0e7663442fb868f066a1324176899284871b9c3cd875f0afe160479a824305771cdc39a8e050a262f94421806b0f0e59ac4b742438afe1d7c79a98ed0dc2033c1d2879b03561664294852f0f561cec1c383c331a20cd472198af055656bc186857f0b0216640e4875f31da0f3437084a90b061b9c01e8a9b0216193416e82430d1a134c4cf821905762a5453e42bb9ce23cf415d99a91f3a06d44e242bb857601745128a188577289455182bb153e46b4a084ea586064dbc1e44999933247aa74bd11120ae067c8b04e838dce0f2c1e4996129860c6c2ea8f949b93432c37690ee933345348cd92291332493250ccdc928a5257e75291768c9b042c7a3895f0f0d11e6b528e96819f06ac79a8f910f363da4aa981b90d6e033c2658e82819f1e6c3af8f911ed2554c0dc85290e760c341e683a5019e2ce45918aa914322cda067c5810b063e443df8f351ed2554c294852f0afe072406783e529ea12e4196d1eb21d605dc8cd42ed8f0e01bca8740cf8f361d7c0dc873b0d6e0f043df86e71f3253d423c84c9019e0a2ca2c82f305925334a878786819f094415584d5039209943b686e727fe0b743268297017a56bca66807d2e7a489432b85f91f3a378c51295b11d5e655c06782ed065a05dc8b54f9d97f6139460140cfa0b6471c8f28229019d3e6e7c091b88c9b09444df82a312be19349894f99aaa60f92551c2bb1546441495391549f2b610c4f386569f2315fc7c7c75f31d93e3650f8f6f02ee43aa7c4d8a907913e06865817722ed3dbe97491b89ed315fc2cc4f678a5214bc5bb873a95af2b5c56286a315c13d9656c8ad70c4e2b7a7b1c33929212b5e56f8ad715a61dbc5704ef990be3be27b0c4a70b313d768e99111034245827add6e71c093d667fd818321b93d5e9e0963e9e9b3d5c7a68f91030e43227abd1b31f8206248524f4f82863c927a6c183030a3f8231ac67b0c6911d623a80a486c70c6c1b14f4794560b5c0854a59a59e29641a04f2182de1f1215dcf21057605e47c84f4183063ee279fcae115ae2b4456f8acf0e7a522a79ecf3d1e7e3e6c0bc909c9e7f05dc0c18fb49e7b45847e5817d215d2a46501833e92cb259454889a69e6b15fc2d24a0394060d12799c38b07913cc657582e715fd3cbecc287269e5b1e6cc2249618e6e1cd44b04f2993220cfa14dc33f068a1cdc14d4f25869a002a4f0c04513c13c8e18e83409d170124022910e9b8b37145f48bb7179658ec6064e7d8526437a613d4871d15137e26f84e9184d242ec4d8e7c8f8b242c3e2991b31824242790c2bb21253c7e7d7818321293c765668f1797d20ec46064f1597d206d469e4f1397962b345f483a90f8918863108e9a9c5f0214b0645b99c5e17a434a85b90f4d3c260bb81791f39237646e8f091c9d25d61e38975268125b64c8896d078d3c26cf18e4902ee393274ccf09189d3986359983e9c0f08fc51e4b8596862e1458249c59af2369469e89c51b2d18a67038c0a8c4318a43108b8c9c0f2b3c56a8ad701b62b4a702d6af14c5380656784e515ad37c61d483b71a8d377eaf2838b31e933c67178e0519e21b9c7178e050bd221447034db385060a543474b9b9bbe38046ef84db1be1289e33a8687054910ce373843287ef521c1fb4a259cc23a62228c6e7144a289c2708b48886736cc5cd429988a210ca142c28505313c260da85e89c6f05dc71b4f05aabe57cc2c343f78f36) (ReplayFast.packedGroup 6 0x3d9456c869b15c114ae3cd85292c3a530ca56960307c90dae3cd96292dce0b3c09541e1801238bc17080050b4a11c437084d316c6071c0e681e10d250d7678296271ddd07862cb8e050f7a0f3423886e10f360bb4294961d0e7652b41c982872c064a646e241c78012073471782e1000a1694238859708fa1b9c2fa830b0356071c7788411314d071e77b8a1f1ede033c0bc842121d6432c3768ad6807b0d7473740098d261ef400285a5001212f426281e1035612742c184f7038e11c437085970f360dac39b8aab063e0c7418d87c51c2600f4b138965127224d44a381be86d7160c2c0836508ea071c373836b0f0e0d9c043894f09e7237424d868e86d728ac4f3836b0c2a4bf434741e1800a169400484c5097a1a4c3de81e086d72b0c4b042c589e6090e0788d2e83c3160c27b81c708e21b842cb86e703560b1424e87c503c251641b5806f0472277c1218a67155e06fc1318ac484871b9c2cb86e108e20b143e2879b1c862b34c0a8985048625ba0f0c6e10b0616043c38a2b0dce165c23881ab058a071c1e6879b0f8a14ac53381e106ca0b74785823f2c4e0c2a0f0c1c70f8a0c3439b9627155e2ce45a281e11e2514ae0d58583038e1e6c7218acd302a090c1d083658d0e577a121c6e10dce1cdc191839326e6188423a8243133a2592162c3c707961ae497c979512c201bc5619206806f28dc51e8ffc801307242c185810d261ef400285a508e21b842cb879b06ca00dc004832703560d1470284d300a23da41768629058a384c15596270eee41c486c91cf231221ec7c542c5930a5612004c0370b06160434987bd000a169423886e10f3606ac1a284d300a23da400285a508e21b843cd803703560d1426983650392160c2c086930f7a0b14533800914aa1e0c1b5823330f10d16025962901262582004c6930f7a1e1c3cd80050b2e16942c181c906ca00dc0d582c514ce0d1423886e1095211f470284d30c520bb446b96270a564c1c3bb8f9b065a495451d9243239e4624114844100110d1639b8a2d2c52589c96b82ed00fa1ddc1b5949121462f2a162c1ab0d261ef400285a50dc2165cb738e431c0a0bb49b98ee5246246e425791d6806f0d940e485830b021a4c3de80050b4a11c4370879b0dce1f147b387370e7206ac2fa8037064e561418e8e13007a0d1473c82cf261e0b14747830b0d1e01ac3588991152210243c18acd074e177452e43458f8a26fc1a2878306ce3bdc49a8086868b1e1c1a2823b2e8e4fe404345f58d7214bc2534037835607241b28583006e1e0ca2c836b1dee08e44ef85f4806f1e6c34987bd000a3d9c39b81ab061a07241b287c50b0616041e685a50b2e1e1c46b804b099e381c01b8e132c4e2abc5668b39168a07860f08b22806f1cdc3e2876d08e21b84533981506464dccb1999d7129207f4566852f006d235e1768acc8c431b84533937306050d9634987bd000a169437085970f362aac7b38aad0f363d9c37386210f06235c1b3812b0a520d92310c79b1ece16042cb86e706821884bf285291d052ab623886e1078e0f2c53386b91eb64be2555c4710dc21e6c39b83870792580c7094a0394065e544c84a9b82fa05fc7fb4693800a165c37393db31da1d7c0d5960f28761b9cb0781cd0aba047c6278aad21de467c8f7869302ee3d92527c6b9054928f651b817710cf060c7dd485ba01243bc8f78421233d19e68a8912f0dda4532321c6ed24c918a65558dd48c430a5c14483410e6e5872201d239245249348a6907b01ce050c00543a79d2e0e9c0ca8d6c874f41140c99030866f216c6bc41bfa0e244ec0cf9188814b1efc347405da0f6466c0cf914c800b017405285bb039a1b9c2e080050b3218a495f95411de23bbc0df40a58b76073417080050f8a029406042bb859e4c9a0dfc1ab1ded0296aa0859880bb00143af857f0b02160c02e8783039202945278e07047e06ac29487c503921d7c3cd86e70b324afc3d686b706062a4453381d7155e428c55a40a58afe01742c185810a5214bc0e487830ebe00143cd86e70b4a63b42cc86e1079a4afc3d686b70cea19e433d8691035658bc0df82bb17ca5ed44e284bd014a01f454d950f1df22abc55a8b3d16460e9c57542bb8dc207243af876d159a0bb426782bb2ada190c30a8f4728f50aee3738657338608ec11a80c1006f0aec01b895e837f19ec37081c90dce1f14b589749018217fc17699c30c120b747728f9a80bb160c2c0857f0ebe00143cd878700ba4f6cc3c98bd04663be429495ed2c364c3c0e485a5097a287c7578aa880bb1d7c3c385830b0215fc002879b0dce3d04b04823d147a293c294852f309239c43e28337035616643d698ed0cea1adcac8873b0606017418692252e6a0aac19384031bc629742ee8e97028e06fc3f98e1710ce3a8431045dd9bc6110402e8e6b2832051ca0b82211d35100e56a8e01159e2b6c5698ad90ba21d6420192770bba49aa19bc3370e353da6080801c9e831d7c3c385810afe00143cd86e70a5214bc7a08be52f6a2714284807d00d612e42cc87ad2cd619ec4b780a5153648927a0c57f000a14a40e4852f0ebe1e1c3cd984303561cec19b97350b321eb42d286b71dee17d4ba480bf0bfe009c9cf4ef79ede287c0c987fb12be1bb48a845f584c62ea219bc9ed0bea0cdc11c94909d5f3dbc50f817b02ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafa235d1b1224e06648314319863211ac812819b2099190e321926093731f5c68a443592ea05ba1bdc43506f60f546a44365ae5a0d9243fd1e510fe477a4d3d27510fe49b24cec3c12e4110868dc8fe7219610848bb499395f22ba42378ae6820f041c288499181fa66ca4bac79d1bcd253e48187ff102a34c24a4d1b920b6039c0054939856a3f6a326ce8b23ca42d48e391eb22ca10ec088864c8c6303bc318436586ca4b5a0eec68d03ba259a450d5c92dce5d24b90847132250bd699d934311410966085825885e70bd4179808691db577410b831d0679219e1ca83e8866f315c19b41ff846e07fa421c04f03b6259240dd6390de907fe54881fe8f77117cc1f86528807117c99f412b8222440a02ec05d025507be0f785f6825704ac201477794264b52326c2291c8101e603c91ce8b8317047b745e9a17223b4433909e8bbf49b424190088bbb3ea40c1908e8b0f1a5434b8b5880d3060c03442438486392a275c187030a3e7a1fec5c50a110fde0a38141211d0dae26d8b3486bb3c7c0bc81771f2500265128a37001224fc8bf9195045226e2029c74500a50966916808682eb0eb41d88c8882574534914834d24990496cb891ce800b00143cd817502560494bee95c90b3e38bcb14836b13250496002812b012a05d4092845f0b765b742d282e12ba205bc96b99650dc24dca0e3ca690d1d0496002812b012a05d4afd85bb2dba0b8476797610a525744bcd89ed08fa1254252859704b2071c4058283051a049212cc6e11c0a0d72092c005025605d4170979b13da3b3c12c80952bf615741fb829907fa04942758cf122a249d4877877724da05042ef44eb93220d0a092d0b523de445c8f591e523be17a4311813f09d604920e3d8431ede071c2c385dd153e06143bb88430dda48c22c3c79b2bd60d943dd873a86bb1ae497c816e85b71134b9d84d2825705d400286e70256193416d858727b616eca6985a502de6024a7084cf2ff50b6e002864d01365f7409581750f361b9c2dd85a502de60241708e2f0dc2133c29780d7317a2ddc31a83e304260d7416d471b9d321c6c804464d8b7604ac0ba80050f361b9c717864d1de2117cb0799830d621b6c3b297bf1e5919360ba8005025653a42d2816f26ae193422d943b0dce206ca4285971d9e57ec49c8ebb128f347c8f749398bba313c3d9d00923de1c6e0c190ee8c9b1b843cd84d3273e4f6c3b283951ecd04ae002812b02dd17060678183153d0c26897819b246504ae2dd81751c5e5da409541cd8f7a3b9a095c529000a1e6c09587bd07161eca095c1751c5e1b9c2e080050b32554c777812b301214bc2d281cd2bf61e6c9ed94e33202583c62a83910f5607dc0678f6f1d76178c5538e8915063e740c18c3e838f3dbc68f8ead0dda21ea0bac57f0dce193422d96b1000a05d4533816e82eb00140b781750dce0c0c18480050ebe071cc7687830f360e541c594d52cae5de4294962f184e3a44b6499db18d90c260e3875f000a63b43cd816f0ba60e544a341c78ebe1e1c0ba8583000a193422d8f8f0f7e24e40e394e92876169427b92c702de299c1cb86e72b461e6c8f980870472309c7a68497093634849b4868e838f1b9c4e2807d02de1d7c3c385830f360e5496e980903f214a438d417582ea1e0c326845b0dce2524b048109047e071c18449498dce001432681750b4a1b8425e84b912720a7c11d816f14ce4cccaee92ac82eb1d7c3c385830c9a116c00286e71292042411e83092e825d0c5338174929300143af98ed1292534c51349498ebe1e1c3cd8939053e277c29487872e7e481a49cc0050ebe534cc76464d927219343af80050f361b9c4a480952ae24b5cce295e49293001449c8f8f29a602543af879b2ae214a43d9816f0b4a579405c8a6701ae38124a3c5292c5d24e67c7875f000a1e6c49c8f67072a05ba49ccf8f0ebe00143cd816f071614a43d9462183063f9a005d1b920b6188488b800b2361236e190802e90070f6c401464d8c9a1d7c002879b223a160cab891f32bca3da4c2148d788a23daa43dce6323d519367c781c9000a1694294864d1c0a1074c21464d8ebe1e6caf2873b072a19323d9c16f0b320e54a25464d8ebe160c88e87bf0b4a27fc3d9807702ea134c0129731273e4c3c3268276908749640c290ea8eef49740c290ee8d273d648e9462fa3d640140c190ea800b16ec0024621a38e445c1a691b08b0f117c32d823b2f1d14ae1488ea489e705dc0c2918886cb1ae4144868e858b11c4bed41c78f363c2c18596270b49011e7b78a1f1f1a05dc6e4400f808e484a004d1df1fa246e48b28c1711b5001600281c7093a00240e3845b0b0e055c00285a5098a096434987bd0f361b9c0f0835d001d06fe7358843032610847d4400f8dce071c22d80050b4a131400481cd058a1e6c34987bd04b2161c0ab81e1037e0c9c40d89e102ba04f423886e10b2e0d940078acd1bc6655c735822923ae3a6c34a8b4316762cdc317876e86cb165c3e284f307120d941e4831f063a125cbca89a683c31cdc39a896e837f002400285a50dce1e6c1ae8009038e116c2c3815d02ae00142d284c5039a38bc23886e10b2e07843e28acd1bc606fccab8e6b06562a9a0f0c9750795071e0048e2f0d26071c1b581e1001200142d284710dc21a4c717836b05c238143de852a8bbb) (ReplayFast.packedGroup 6 0x171c3d584350ae215cc2cb852f143206fca3498bd1e1211442198efb2296388c8f4405d8a86151c2a080090f32031c00086e70aba171c3d585710ae615d42cb852f143206fca34805d04620f0414593a9241a493422490eb200a47ac8a682252c2d08c62ae85730012165c37380010f3215c42a087ab0a5e06fca34805d1432171c2a180c70606596c085405d8dce2b1c02e95a1173507964c590d2837f08fc20197e30ed217dc39d828b1ec5044ea0082c6821749dc80291eb21d6060c219401d80960792004c001001215c428f85750216012c70395350a8a1344265801d05e60f2ca6183c88217002400080c70a861b9c2b9852f0b3228bc20189a6803b03ec02586e72abe39dcaf983031c0e0a4c00e8e7c801300042b88575021615142a380012d1e15cc28f80c700123a3421a86e70aba044c2d487c10a56212a004d4d30a8e0004b478573018e1574176800902272864765999f1e7d0026373854700025a3c17685430a8a031c2d4852b0f7e39c423e80550a3e15cc2b886e70a6614bc26083f7022626d400486350e76068423a8339063a0c7c4219299132a5f8c12e885b0c461f22085c04b05765c3c9d8810a8343017c76383c682174c9c1798f8880bb01744df84e11bc9033e54b81831531033634a939c818f1b9c000845b2c12165c2a386e70002116c2ac84d5074a03342d0964115063a34172855d018e3032066c5cb0dce000422d8559021208c49ba85470952582426a83a50aba14cc0668573080650eca6985b922a247bc51d919e819b0b3c40f84c72e465e9a00ecf77003a17c475d40c78d2a1e9c48d891d11ca1f3437a85b30d823132000c001018e610c22d86e72d62000c2e585471eea399c7748371088a3accb0b8e9c818f1b9c000852f0cea17542b987ba80030724000405d89ca26fa01bc5ef05660adc831400f801e00dc0d081a3206500de82481a52205003e83a913f033e464a000c001019a15cc373851f0a5e003c3b48434801f117c76695fd0ca6328c7308564801319dc34484a6800300040049749001e03342b98001001214bc28f86e708be5ac401b85990f321eac76685f70ed2253c39d40378dce289c38d40098a5e15d428f86e7019a117c00096b10ae6165c25282430ed2151c7418297017202dc94c8a3d01b21974af782ed0011003e2a382ec801301543148a250a66086411d8235111e01744a484df0f92150c08940018ae603344c880cd0ae6000401b852f0aea151c0048547019a15cc000845f006e15d4373800f144e4dd436e863b1456042c26581be801f14cc49f800e806f14bc2ba851f08be1b9c2cb86352c3e090c30c87691d0617d435c82590d12027c239896d1ecd003e7658f3d018d002651280f51442117c373853306c2196c5158219006e266400783fd0a861014326800909ca033a1feca2501ea117c4e2881509c62622121c6530d621eea000c573019a117c3738a370a8e000428983fd00fa0d8436e84b9037f166429787990f56478c48185f680031b9c51b852f0aea117c23e85970d624a6400087bb0cf206fc19d9744837f090c21086e7144a20dc5568de300d206fa41bc45f0c2e15744e291d7180620dc5fe4815818e139440a490386722a52089c3f71c2e1ffc72281311206044c84f49c5a2ca42d488b91d1175d26461209768800314bc51b849b2d2a000220fc7eb335a2f1a1f8c3f10872107a4c5c1831fdd188631090ca929f08ec14b8f62902b03d406384c1037a205440b87ff0fbe253c8478aab1f3d253e4819103139a3ea2484cbe91796303c6038909176d24fe19b87fa8e373b2c1968acc818f03d48a691eb018e466a33cd37509ee28aa2a5c54b2086066487f454b832a064c81745499cda05dc881917f20923c948b844c1a16a3f448b2898b222d033e202895f144a24fc8cb9737232901a60bb8068819b033c2e5851f0ae6033c22d86e72d6213044e2850901c203f425495350cf203342a58ebb333503362978575189e14cc8f780cd0e36152466446798a5e51a42cc44c18a3e13042a5c5450869130637380cf08b615cc26a96b10a3e11f4a1d85970a5e13042a583a50aba150c2d494850b72216a2a5c3a50aba12a4a9a85b90cf2216c4a3854b086916e62dc843289831b9c4c884c1134d19e655a91ee819f151c06795f91ede253c45f95eb23c5033e2b98679153e15d428f8571019e151421a8a1f02fa2ebc0e48a12958b64c46304ac39206106c40240cda01249d4936907f040e022cb1180cc956b402487795cd20fd2abe873818320052ab65418e6a9557205440b87ff0fbe5ce4098494f808e2a7c4a780f10c55253e33c85331426253a063c1410226031c098498b92064fd4bb349899312262a541c4c51321295608a9570934f12a423e8533287654d475d89a69317262cbbb4a27aa66289c3294a3d8f7628ac9ba4a3bab7a41fa51bc6532a6657fc513c23526e9284e2a38ef693ff2b7c5718acb08de2b222dcce990b7124f639b893c91db539c476423184624d4a3c5c1470f1527b60a78d328dff0f44cac428f8dfe0a3a488c3d1122120b6354882c93cb1b644f249b78d3226da300c69527a5086e3ac86008417086c10549e1827e58824efc13f1a5517ae0a38cdc8a4b08ec2f5447788ee149200dc45b0035092e34b824a932b1da44ca49bf9c06136c6f942bf87b6)) (q (ReplayFast.packedGroup 6 0x61644f84753a0ba11cc3a587570ea528be517818530cd27c64f891ba9aa3128cb894d4b8a3e156a532c22914c917ae3ce98c8829717ac0a54d3385120a743474d2d9c123742650cca1325232f23a9c7531a5932563a5964688e7331c82e8c9508e528ee35b86b53061052e0a58a3b028a420a532c21d21811e2e7c190150306413a0a4c78b14ca0522690d1cd1a42461a0a4d1c3029205348584d2fa39246040bb90d49a57336c1d48d3c9a4711342ad49f193e2429a690c1791fe9347e7f9918502f2472a517d09502f6429a0fbc23b03ed0cde517833699eb35fc1af8d0099e3470c86881831fd911ce2398d8e99df45e486681772375337680b8177207920aeb4c882a80af040402b961c8923124429845fd80fa17f20e3d65704761ac40e3482db0da4c42306c5170c19091e36d8765048d1b4e369882c93e715844f949078c3e58f49a286008edf4d9c3b789070cc66522108c2111b35119e2338cb299ab1d044f94903ab2e240c6674c71b34e36aa008c0112a0d31be1e5923083eb1a9c0fa4c579be2333c1d88ce4906331bc418453b9252249429d892a922f245c97393988ee7315c3b983b718e1334e6c384db1aed33267f497f52375119e6638cd91b56341c6d684671b51331e66c8d0706be36b2655d85d32d532a63a28ce2994b0ee463e450f8a1e1632335c75d0cd5328e39e963c98df0edc1dc8c6e992b5fbc3054c8f8d464c8a63ad5872aca553c6474c5799ea0ecc64c483199de0ecc64a4279849209e44189393257249e22c7c46907ce0eb42c74c5585ce32c2626c16708d2163cc034c3f849a0f5cae3458f8e26163a60bc2430f112fc63aa87591b9d163e38f87190e42163a5f3d4cf19152f1ecce88412ac9143e28798fa94e329c4bf3998684230c3c10849d393a6621a29ac16710c2198c2c64347b12a0d1c29a4b638d622d8a430c7a312264e4c0b3858d0b1619bc39188608cdb1cb43c4458f8cda163a335c745076e1e8c41c89130cd661f25d7cf550f192e6e28b85d110712dde3a2882896c71044c1a42478d2e091a336c7970cd9198628b866096431cf44a0c94131f50d763e5963c82fb0d740be4ae9ac3a030256bc59714312b2e39e96712ac92b1e12d991691fb1d7418a88fc956b3b0c76e4aad8db22aae17b982c954343648e78177231115266528db6801715240054a5b9a7a0eb463f491fa79a247cb264a3f94b628fc7e381771f2d05f68538fc302fa455a54ec62123712a6691195dd2409177e2dc81830bbd105e0218416952f039c7a740d1a62e034254ac33f15071cb43c34337866e36da521d9993271190e3219232947b28f454e80c0947b12941b24a3b8bd6052c8584a37843e08a49094a2f866e3632513cebb1b82659c6e8432f847207da194c3290b620cba510c08300f6144250fcc0d17fe30045fd98df179526fe4df8f5c821739ec0854a13a9aa01dc79449c594864592324c6490c8e021a0eac1d53379269e4e2904e8347269c8ea89a722c6068c82c4a0f89761c0437d97a89393042438189c88eff1dfc39d49cda2ca416c0d191d8938b455c0d191bc937f26fc0cb8193227926fe8c7819b220126d60ca81932051269e4d39191032a41ca4d3c197033a411a0f7c6b303dd01ce0398d6717e20f7c67e4999a9be57420ffc28d03fd26560848998860b040c4ca97e0858b08fc4ad82c5060926662008db3132b52b424f420981e608224c8c44d318e4c824c4caff2fd226220dfc07f28b900260df800890bb054442e498b948a1ed24c4cae307b62c824a4c96d1659074635181d087b30f644a48bf692db1cf4a9f494987c232aa1ecc3d9311924fe33d82dc825f145c09749398d8263e2481d5972b3231b2447cde12a45216e66c941b19a5212e34d967a90870edc66d48378d425e5a121c369048520ce2578b4519120ecc6724175906605d463a83b91a8d20ce5918aeb075e2d1240fc36906ce13fa40ac9a10f0913fe28184ff010d1eeeaaf94588e3736ec63f83b916751a266dd8d3d0756336a163c2c71ac919e656c8adf0c362b6a326cd5109b2352a320c6ad26f90ff636b84f507fa45b231dd92f1a45188e6a181671b55183e6e88d0f06be33822fac0b712c917be5918b4308de2c42210c49f0e150b1e2108e2a837f0b1c1ec81be8bbf177c15982b71efd177e49c8f848b8f171c15982b7206d171e81f82b522dd16e65f390c3056a40622acd01d056a43122a2c67d0cea6594382450781fa141a295c6d53059144e87b903b0332455a271c45f08b61c2226fc6d30c82183a263d033056a449a222c45b2f6910e6001844508723d7a260c74b0e8253cc1af94ec88e7340c1af8cd4884311bc69444038042007c025804d02da237401e893487fb5ea426943f786460e344cb42fb85f20bec043437180de01ac180433985fa0bfc04342c797e60f5c5df42938f4e283c3d2425d891a1c2a12cc6ab1c4d090e1b3808684634d7495187a483a31a6c64041bf87c232a2085cc1b09b230aa004cd6f18be0f5466340018dce000400485d5337e15cc201800307fe1b9c41993692dd9031e72c8e4d1c9239440e88e5280bb3c3c550400980025a3c004851f0ae615c402e8799018e1b9c3d585970a5e28640df94692a6a151421a85731e1215cc219885b0bbe042a02ec05d0a8615142a3854100121e6406380010dce) (q (ReplayFast.packedGroup 6 0x129424e8495094611f41a4805f0f3a58a41b683ed1bc209d43078b8f10fe16aa4e6c9cd033a065c824487f8a660bb40da855510fd29460e4860f171e06d44e64a2786da3e6c6508de088431b542104a258daa1aac18299730e1524c62a19938920b1aac36b997322d90d2602f80b10692241451d87ac920b0efc7004349839202c402f879d2c5255c42cc84a5092a0c8c08a890506920db40528e8d298a183c4199242814b1e741cb80a4869324141a480b12ae2045402f83230b32125425281c90f3a58a42d4827512623a34a628c0910663b94be88c6e926316a413a83ec920b02c402f879d2c520d242cc9571023a24c4b424349816255c408a98090b3212542528161014e017c3ce8c2b28fa58742f59341295a0e5c419807d2a4a083c1a48d0917b631cc6658d13036a24124a0c70b305a1aacc18493180be0e2c0e495fb1d1a2f2c6058c090e82061c0e48e8d181230346058941181d227e7728c088fef3dec0c1900c8f172e3c0e4805f0f3a0e1c1c487bd0d1e1cec66381650a3e169425c85291389183e5e58c0b06be2f6a2f9c5570e75144e2718b868163072405844f18f564e02237c6d70d1e12e438544678a26119c827819f220d119e0ca8193204d0d2e23785a8816302c42f4428b8ba617543298a271ee907deb648e4f1dba062474340b18392669405881c91b9d02c602f838f178a0a2c2cb805f05161eac0fb83910f3a178c058838b071e07241a586e10dba1b942d3851f23c60db44ba855720ba183c2338e8d157e300c29d8bfa86970a2c3d5805f07221e742f181c903ee39c4058838b071e17ac05184c9022a0d2c2d0836d0bba13c41b681c9171e07922eec005091b062c604434b839239c402f879d0b4e3a347ff91e319ba0db41a581e483ef12e426185ea8163017c14583bf0f560e2c1c78391301247cc0e4879d0dce30ac57a85eb0952178c4cb84c9333212e4738810d022a07dc385823f091a29e42d0836d04260b8cc368e35016213c65188e8d1ffe33741a5c5dd06962f6a058c1c906da28947388b8f19e2300c2f98a51088e13c444f87f71e1a04a405891bf1262441a058c78b01622942246c1c91ce2017c3ce85a70a66478c1b68e8d0c5e379c6018ac30b622a9ca0e920e8517017c1c78bc500be16646fd8e23091a0f2c14592990d720e2c1c883a5039205843ce93730bc64bdcc6186e10ca614b400885a70f6625d462785571d19123624684c30b521b8cafa4e239bf60f2c2cc86b900be0e3c1c883a530120a8c7118e27178b16a45e285a49c4f166435c81c902c2017c9b998c30dc2576c2e080109c470e2c24b848d098616a4aff93db32f25d8a6fdc3cb0b321ae402f838f072260248f9879d18565ecc2f585a90b4a0fec4a240b1833a02c2051c0a302d91a4ebe7956f064651422f9c6931bf617cc73281831f0d123624d848d0bd52f1628f89448023062c5eb8c4318ba004462f405f80be0f0c5e24dc99c4e38ac7709108938b27148ce4257804a007c0118257132d37060b38c0080bf017c5e2c16f13af072427949098d5a1b54c2d81032d9d1a060b38bf4801307242d4962725ee0fac32985c7008e002216fc49d1c45017e1e38bc511420a2414889d70d6e06e402f816f0392165c711862912121a04c2d807b2a4a0b7c1968de1066e13242d082e102722e3c1768dc119bb51ac561460f8c1e28c46db42df8d0205bc0e483e920ba0b7c3f585c69213017c5e283c70372275c35b85971c4605bc0e48d3312121b8419b832c92132f1402f83c7037234cc1d2816f039216a436e991307d624224ebc3c70d6e06e402f8bc505220a2461589d7305924262e3837b12112f160b78aa1839217a2279caa109e6372485a4bc399ba41425d2cbc3174a2f14c738bc09c47040c71184c330b5171e8ec90e102ee464a2dcc5c702ee16e2720d0f9033240f2715c19b032e43e2713d1c92272064c8c04e23893a142270ec70d2c221c2a083c4c3020d385e8379139033e4602709c1d90a1921fea40887e9a4306d45584c4b9d96312a2fac5f50b31061e0008004830334840c0818702f63eda57ac5a52f5a16a24ddcaf5137630e2628d8c508e24c841fe4c2b8daa1b5c2d44af595ea30725dfc9631b8923465f98c4318ba2efc6158c51049a11b446845df90fe3a7c0bb8ed288df45b42cc425984b209f4c6242d585aa178a15bcdd11a1e317c2378bf285670adc15985de9587478485a905b222e520456191e49adf147c2cb99031add382628f85972e26387c47d4cefad0a166231ec1cf0c7a1d8c28f97130ae64a5264acc9520b928be5178cee9c0f00d401c90e49c07165c69a4e018b2e60c26f9c92526b6182a6f3cde71bc207944059242994300dc6504df184aa52b2672cdd719ca0d7c68941e583ca471a6f3d1c7030a434a6f0d32b238d3756be58dce86930d2470e9139069a4882279c4f302fe45926e7c07909d713ac7e88189216937260bd909e9b8b10442984a97a27641c49218a97244537062d898f32339363674f8ed302ee3baa6b7c6a90e1a1c1c36b99552e06142a286c50d041d274633d89d08a1b143410b400b8c5228947cd800b0659124e0808492869338741a583492241124e02b985a87eb124c1fa45df8bbe412a6b6d47f2fae085a4ebc10313ad3326324943a838303c40e04b8f9b722e3c66d49f19992) (ReplayFast.packedGroup 6 0x5e0a010c02104b300242794173804e5d9203bc103093a5e0a010c02102aa002402f92ab0f1e1e74b14831b2f96169c2d48c2b0f160dd42a685ff02e500860aa800900be621401f878f02aa0254004805f00ee62140108f29023a0c7cbe582590cee19fc3854259812a09642cb988884b316648b6968523c6168a0aac00902aa1f120b9d76d0e110556004805f02aa0acc36a98130b321aac12c882b1cf205cca59930925562b1ccde868d0bbd05ce73c879b2f7e05cc183972f007e0cfcbb48dc509226474cde42598566055400498130b3220ac02f84212966535498492ab321608e40fc87c704b21692210c79b0daa166435597bf0012017c0b9986f060e00fc12e89d1067e08e4bb489d68567055400489f502c2017c45f82df02de169c2d4831f007e0474af294b329aa4c24c1291e30a9a57743a495a528ce61a43f78f4d09aa13d41598cc10a6232cc59583ff08d2163445e9363111624aca4f848485bf05bcae7930882ab22fc004805f02de30acc0a94d5072e4aac0aa82df337a1a9c18b95e50f7a1eb421042df917e0bdc35683172bca1ef41f64155847205bc1cb88bf0012638c0fc86a7062e1a3caf287bd2b4a38a41f6971911320b74303870c82874da4ce48c8080130724004828b0012017c0a182df15ae0552417cabd05c505561de816f11b9050e0a180090e6e017c16f99bf02aa02ec01194610681055600482df337e050c0aa805e8fab1664a6998c515e905560268737105e39741a0859902aa13fa16fc00902860184105c67d0cea0b7a0a1c0090516002439481430faa082c0dc889529a62374a018e290a89082e3ea814300121a1c105823d158620bc148880b02020f2418083e31f112b0e0048729112a534c46e8a798522500a425c67d0cea29e4383406f80e201bccc1482f80060ffc34286751ec11f5602f80090e6e082ccdf83408417002433e87370cea017c383870b13ce66c20a1c0090286060e7748e9d02ee060c768880b1ccd07a676b8ea3002a000c01c8eab0faa20bc71f820a828700240f4805e8283050476d81431d4505060a0814d1d5107a633e8675074a1c1c3858a3933c266c411d81e903720ef47819403339107a664a81e90ba617547598f3b1e360d346888d0d1a26342c39e86c7109529e6cf0870a945f36a46c38d951b560abc6d64009839200224ebc72b0a62125c2cc499d8daa3872005d6591c390026004800b0f324fb22eec157171259e4269413582ca058c69d400b80be275c005899d14f1002e4eb859713ae002c2ee8009158616842f48a2f017e0304bf0802300f60cb4085813505d92b0e4eb800b001229e42d286e10f5662ba53cc5dd0bd128963de94c293af017c00483c90636002c4eb87672cfd275e00585dd00120f2402f831b2aba166451289d7023204e409d834100f6008c96f85e8944b5c842f449d78bd20bb45128303113e3e6a005c9d70b2e275c3d5805f077a177400485e92e42500c05f8a19018262bc012802300f601f42d483e92b4a04d498b84cd023e002a528c4cb0dae1314bd4870a944f155c2a794c293af166402f800907920c6c2d385dd0bd2128c3c54907a4c216c4931410b8216312a2eec05f120e17743b3816f0a3e530a2eec05f0bba0ef40b74941a36243140c18fdc8bbb241c00483c91e6616641c885a531da53a437097b30e5617ac25085dd0a61241e02f816f29a616a42d3831b077a0e448f1859908424b34208967f2d0e128c25086530aae178c3d98e8d189e3022482c73d120d1be637c94c891a30264c9c48a1898a142243fc7fb088e453a37fc3db07aa33f22efc4112d25144e013834a88431664bd985a887835774791947e84bb1aac12e868e86971a9c35595e92d7a1c321a4c67b1c250b7e2a3851281632f6c37f8be8801307241a4829d05220a24004805f07820eec1d280b10f360b7c02f816f2c521664b0e929b0d7a1efc36d86e30dc2194c2e38047139a2342058c79b08422422004c1c90162017c1e0834905120a7414883bb0b320d2c2d385a908fa128c24e929b0a3e5a1429984a90012150c2ef478ba3c64b321a4c0b115410c1e399811b31e902c602f83bb02dd017e1a4805f03923ba47a481851d39017e02f878b03920d240dc87290cfa174c33a85d50162500c43f88a126de0c1c1818653144d0c1e4ee83070e15228605883490f1606e433a9403114219f42ec828b0e161c142a280bb00e2114c0118ec10b5121fe33e880b12820a2a3c5c3cb069202c414882970f15010633e867500821c2a3c5c1c90cfa19d414587071dd2220cce38aa686931e2c1a489d68f17241443f805f03920d24058879d2c520db43d58de10c1e29443df878a945f1aa436a8a25315d241643f805f03920d24058879d2c521eac48284950b5209d41b683ed14f12416058805f10fe0efca0181c906921e74482832d0f565b1c50c80c1017e01fc03e80250046098419b897f0cb6289e023848c920b289c48285a8944f1eac61598ae90ff02c443f94031066289c1a4805f06da07243ce9629145e183c5c78d2109da502a43fc87f144e0d24058805f0f3a560c12a87bf2c3a166255fca3716d9289e05883cb053a0a440e4887f0692017c3ce96290b3212549a098cb0f7e1b6ccba8217144d21fe1a480b100be1e74b1481c910fe0db453cca511bc121fe0e480b10b32)))) (q (q (ReplayFast.packedGroup 6 0x1574b38401dade2006c0378051009a174c2ea895912e625a44b5861b1bf1005600e801b000601bc01e8009002a08ea01ec04b00a2298c00d806f0ba617544b9896912d6255430d890a803b006c001806f00a2013c03885d30bb216ec2de8545007a610c020801d1eea3d24ace82a513b101062de801b000601bc2dd80710a8a00f4c218051009e66fc00e403dade2006c0378051009a174c2ea8a85154a2acc2e68df88007010401e81051ee20c1cadf8ef50006078400d85d30baa02f402f95c1018e2c2c5838b091606186c79b805d1d61031e18395bf1d2102f6020873700060c1c01e95bf067d00f601e83070082000c00a81e10e6e02f4063833f1ce65bd413940c7808200f40308039821200e205ec1090e6e174c2ec959d0686018422d898f2df500f61838041000607840a1801580361cdc2e985d900be07dcace834280070c1c0e483070082078400d80090282000c00a94d32fba060c394867d0f8206e408487d9337e1cdc05e83410b4e16a427c80610aea57ec17d8ebf007a26247498aa6817b0104084867d0d0e20bcc34403988b6263a00ac0030082050453c8109060e006c394867d0d0a1cd439b872f00c2165c222995512de151c2ee40038082050453c830703c2000c1ff8183002a1f5400183ff0d0e1cdc1e58f891cba121466240158282010418381e1030629e400183ff0faa078402099bf060e006c004818305ee3b7c0a08a79339a0bf413287d9087202f4001803900c2248409e815702ba00544b080c717f21f4a0a0c307003600240a081e18082006ccf2806080830c1c0e48041060e078433a81b90cfa174c105826d0e1207f4a0181f71cae09bc1388aea84db06e400d87370ba6176425399770bad082e00d85d30baa194c0fe826c83c30104183801b001206e403087290cfa1a1c39b872f0ba619d42ec828b09c6082c38385451096660ccbb8a39280601f471789e71ade13142d081e105ba2624a698e9316090a2e00d8009085d07f639b85d30bb211e40fe4041808208ea136c01b0d0e1cdc33a83430542017c4ec8f271e8a3bfcacd826d15c908ee00d867d0cea1c1c145404180820184183801b0e6e174c2ea845f33065ccc4f3823b0b45010602083070036002400d867d0cea1c1cb0240418036018422f998304760c1c2ea85d32e66006c2ea85d30ca61a1c33a842100820a8a253c1b9094d175e1a185a39d22139e02f8b048307006c0c19604894f006c39b85d30bb265dc1a18882890b08f400d87290e6a1cdc39795a92b2a25ba23cc485067d10be2e985d50ca6581219dd6c506810b2eb62833c854b5ae477441e9823e27fa0a1c01b028319f433a98aa80bb0d3478c403d887200f40a08edb03d23b5201ec03d045a0884783403d9e6e087c78c401b8036050c19d803d1ce611e200ec00307fe174c2ea936900b9006e0a185d30bb20cec39b82a5068656742ea969f0cea018411e878302ba00f400183ff0e521a1400e96930036129a00ec1430bb21754b4f823d00c21e0c0ae803d0e520074084801b8036267c273401d80c21e0c2ea85d92d3e050c0ae8729060e0b2c00e85d71c0a10bc01e867d0cea1c142ea8f0f11ae2e52273c5d51e1e25aa165c58100c109ce00185d31e923dd473382731e010a960a1806102ba51620a1c33b02861a1c33a84e70596127415287290ba617643c399770e6e0cf433a8687054a3a441318c6c82870cec343867509ce0b2c24e82a500c21e0c0a144e789ce018439487870596116c33a867d0e0e0cec34385c517ca168a138c26d04e23942273c33b00c21cdc3c1833f2da2139a2d1c2a5028712140a142cb80c215cc2ea85d700c24e7c2d1872905961e1a2d1c0610f06168a19dc72906761e1c30b803d0e6e174c2ec85df2da265dc59e81b914d62d122efc33b0e6e0d0401e99c71609168e273867d0ba619d42ea8e7304761c2ccdb44e7807a1db439487350e6e3a5474e8f3b338e37d20a1c6870cea0a8c00183ff0ba6050a19dc5d50bae01842b9939f0f060cec01e800307fe174c55e8f0f26d22e32165c0610f0619f433a8705007a1754c218b95157a3c3a05ec0bd05963c4219dc00307fe1ca439a872f0ba608e419d84e684df000c2e98e5b1de609bc7a2448580060ffc33a85d904725f7a23cce910e6e0cfc58243458fae2b32159cb39167e2b3459b88b1166902f602480431ce9024e0c58adc807b168c04981f7007a5f2c1594093817a237403083070ae61ca433e8092817b17542eb8061060e15cc9cf803d0bb25b74a01801f004606e42fa403d807a073c18387290cfa02f40fb809311b902f6394803d0f0e018418380bd00c20c1c0b785a50b4e299c7ad40bd817a38142d240bd8e5e59ac1a2403d80c20c1c394867d007a07dc46e85730127534c742403d80c21e0c39b85d30bb21214030878326325b44030845f060e1ca43438583007a165c2d285a71c0a0074b7380f701263dcc53383c6807b018422f83070e5219f433a96c72e923da4702870b338a574405e84790046042c95b803c890b279c1a08485067d168e18381c8890b0a5c0fc44218e6e174c2ec99771e850c1e2dd806085672ad47618eb702fe3a1a13cc3ad04f1055637289ae80ef059c69a402182aa008436a879b020201dc010800930261b54cad870a80ef00843cd86d500ee0552080c10100ae) (q (ReplayFast.packedGroup 6 0x29443c85ad05720be419986070f1e2914b3e92873032304a199c2b90dae4cf43b98aab095e0f2c3db925524b2262c24183cd01a23fda17cc5ad0dae21e415c95b706360ccc17c80a1079a1762199c31b0b5a1b5c39b80a1079a0cca39bc3ed29661e2c1d287368f6f177c3a2874319e51dce00181eb05720fb43b986ad00c2095cc5692e511c11e3e3a2874319d1181e6108ded1a3237dc67581650d36181a3b9c78f0ee61d143a18a1b19e51dce3b98a1b076e2ddca85816517c20f745dd478f8f1e1d143a18c9f19e633b45248bd48f1f1dcc3c783b9076e20c46338a49174d1e3e350950b10521e8c0b28913186a49f49bb47738ee6177a2eccbfb1aea360c2ec8d7a85f32fec6ba8d83195a059458689568143096cc2083a302da55bc05082e305f2084a199c3330e6a1d0c6028dc71b3217646df433380060c6c1d283b929820ccc0b086ad18f6322c2eb8c828bbf542c2ef88288e6f1c9c39a87430e6e342a3c5c31b05be530239bcc051b8e36640b283df12ad1cd6a85882902ca2ffa393cbb7196e31a40b28743077220a236dcb5b297a2d2a0bcc59d286e2dba052c48d014a05e45a28b3904022d0c56682471665143e2cf859d0a1d091e2cf859d048d0806100828e8d7f2df439e8ad5126e2c62335c59d286e2b4a287cb49254a2d2a123c73d2c7a244c9c9891b112e11a4a1b858d048e2d72100c2010e7a58f448d8913112e4e4c93e98fb16b611a4a1b858d16ea166c5b482478d86136c8f58195096108065ab8917174105e605281791b5e05e4606850f048e05940bc8d8108d2167c2ce858d1b22368445e88bb0d86136c44b8f53055e12b42778dcd082a32fc3b286db0c2a4dbc1008d131136351a287c24702ca05e4222cd811bb611a428742479bae05e60bc82470cd5080e60a859f0b3a30942228c330406649c30b8415317a3102123c2471b590d1e39e963d1232234c3c886bf0c3e0d1c44042478e7a58f448d859f0b3a361c6bb8cd308ca091c517466b9b5a1cf4b1e891324fa63ec6d8451b8d825d54b2641798e4e1cf4b1e891324fa4e4c48d888b0d2a63ec28d859f0b3a1cbc335846904e605e42c6472f82ca5b4c305858d08d2377228dc7291842146c234859b0b1a30c426d8179a3d605e4ae1472982ca5b4c305858d08d237942cd8dec8e4f302c0b28d7f08d253742c69363123a593445c83b919c6370ca678c868e13319436083068d0f31145908c488d0b059433ed66f0c1519de3a2950a8ceb318c6109437187919ae60e8c131822194e39e870e84e7167c13984db286e308a303c5170cd517d60b28a4a8bbf059461e40a5814a12322eecd0f1812598c6be45d982ca175e36388ce80ef245c03b80cc86ab0d545fd451b987a31246328c210a361a54a39964d296e339c1dc8be71b8d175696287268ba70f7c46745cd84da1f122b6c913272614366d18db12836360a129cd1b04a5131e3608b3916660d5459b4421a326476483a847f21c10ba65bf8b5906aa2dca147cad5159e2b8448b8ae2814b000c966842111c21cac3c2873127a2046429180030b5e1db430b84e3025655bc74694d310f655c473880a3301205bc703814b04821cac39c87310a2a14345a3859f26de1514a3f80a5051e3ab42ac82e9098e3b643f4412b82961fec8a7856d115a1fd42d181272bc604aa2d1d0b5213e064c8474545a6de2bfa286c7af0d8216b428681612ade24343db892526b6162c59c450d80061fec176811f229e21fcb1484cf2b5a5b342b68ccd080a257c78693f3103208740e191b089c7161c56a8acf15c22b4ca0d8917117a2b8c472859f30fe2b42253d3270227000c07d8112851f0904aaf828f25b912166248c2119562f62210c8e10842000c291872b0e6214549e887850806046430b8479087231946238c1f0b3e1a5ca038c2f117a2394c3f44398d2a593448d891311ca4e4c21c4479869205bcab8956f1b9e0e2c74644398872167c22293bf280e3042222cc1530fe309221ccc49280e3082210c8e10e561cc496693d102861082217d64d122649f49cc98f70eae345c48b8d1c88431b043d7852308060a9418381b92ae255bc6e794c71d19100e1d284eb11c613ca152d64d054a244c93e83f5a73263dc3ab8be0869317a4ba482ec860f311c61d8355183d0b0e1d382bb137d0346060985500fa0342152d64d122649f4c7b94f31a090a8e17682bb023d011e023829589e628642f4428b98aa31ea13fd565183908d611a8a5884e7307426d8c2c84e31d2cbd740d1ae9202fc06082d9004a0342137c74b0eaa30e2136d86506c504f62f485c72e9204f20dcc5e92e9206e20eac1d50f6908ee56683df1621082e61784db183d07f660683b7179507de14a985483c30fb47c441d59252249444587cb2a9e31745708c2f26962ec20dcc2ed030704e4446813a82af0fb4c564143800604620a0c0031a6662ba09ec3cd139904265a7850c820f2d3c6b640cb8d9e30fa063c117304502f62e1810680e30b0c1a4406f862a651a030c6ad1279017604c83f4809f09fc0ea404194060cfa01ec0e50195007e27b89c2803b1e744e5401b8eb2229a00ac10f2e35000e001806d002a01ac3f28060802b000c035801f002a06e496b8402802b006c001801f002a5b74cd2401b8006006c2e985d512f625cc4b4896b003a1cf4a5b874d0c36) (ReplayFast.packedGroup 6 0xe9c6f183a5090601a4abe87d481a30db43cd86d52b6e0cccad28e29014261a438682411339028e00186d50f360344356852b12122ab4b6792f90e0a49ec30b813b01460ccc1378765118618fc0af8a2a84df4c9c65c8345143e0b0c52e80c9057d034636a828d01a21d949b7808504de0214b2c8727051a1f54064836f0e1a18fc1ce83cb0a390e7600194c30a4210b41e0861486df4c9cc2a986d027229741d382bf89063dec7bc81931ef90216c04935731fe10b403f808508a60c04386428d9816300424287c681a3000c05086d50f36034414683a5106626145129562851b1f54232828d0ba21b2415f8727073a1c3430b867513f223649ad836f0e5e31f21ced86d02720a8a15fc6a725521c2c30b82e5197219d406482be851b372c3e38da881431b549b783e30e5a56dc05040d181a21c9c3eb83b9076e0a3463c8c7d073a106406486d109691f5e9c394490fae3a32393c72719651f5ea698124839b000c3cd81cc8fab363c6c387c78e7a1cd228ec7c52e922f0a201c05b014a16743cd82b91382050c4708523080611e428e47b782de13cc14a982d079114765ff8c05180214745fd478f826a1a7e6e08be88ceb341468388b11a190e76641867519bd0d166c28d031b0e362cc83941a83df2d0c591992f1621048e59986a1047625b202dc05b014a1a7c091859b168a07bc3c78773068a0e723c7cae31ea22e845ad8b8110de2cc20f7cb470ee607bc5568aff2fd20e764b686a1166507be3c5839d178e2cd2091c05b168a029402d869f03de048c1a28b4312da1a8436d41239ea22e845ad8b8102462dd236dc6db16991e2e35186a115d91dce5ab8b7d26c22d9239bcb5f16ba50dc5a441ef80061e74052805b0d3e16b45a381ef074a605439b8b51073a1ab412a95b7132d0e761d284af2b6e0c6c5a1896d079a0b7c1ce47378dae1e7406889850a6107be34f85ad168e09c40f78b510f4e244c93e85f784761ed20f7c6a703de17da366cb5716fa506c5b8469fae261a7c43c82b90d9a2e8c9e18b5916fe2e4c5cc8b73165e145c234869d0d8e162445e936330061f6c5808aad15f51b3634f887905722d443208b3d02ea3d443a18aad148a1faca8d469fae2621e434f8ba316b22dfc5cc8b7308d21b1c28b858926c624ac57092bd163d1a7e15c85ad0c820e9434f8773003a12ba34fcb47074a0ddc43c8a7d298208ec0b08b39166e175c59f4675ab6e0cca320cb39166e2ccc28e8b3c8bbf1d2c39e859b0ada361c6bb8a5f31c9016e966805a8b9b36bc0b28d910d9a182c9b1892b257a344a2b6c74b0e7a4a1cc0c44d789ae2f1c60e8c4517822fd43508c4c89af304441b8c2c890b2ea41dc8c0c851b31ec1dc8da084df0e942e68832803b1ab412a801c830730f46328c490a2e1212068c0030d4e5efc3c5405b81a202942d686d700b660b4555826f02de0a340c18f1d1ea2135c0f0c1e11b5d135e1d88d391a7652f46a2418389ae14d46068183180114d633a8c6489af0fac1bd8d2f143228fa146d4cf299a0f1c14687c484df000c2d686d715561ab4030825525f2135cadb80a283df000c356879d04ae07bc4b1853080b7016c0b7826d879213ca0c1c26f03061cf4a5e92870a6a2fb20c1cc53183a147461c405b8306016c1e584f280b7029406881830c8256dc02d8c0d2b6e177a0f0c16503c1016e2b685df04de17a413680bf074a09847c4805b18e9177e2ef85e88adb15b46ed45dfae92030403d813705d915b66ec873d2b1a0e946d885df0ada37dc34f8c908c8316b435385f78bee60d41e598148bef000c35385f70f3a56dc0f88997130e14c20c1d83103060f2c6e74183814a16b43ce980926ae060c06895b70c823034adb873683c307849b1892b197e0f844ab8e110e96385239bd38708f1190632082df074a058439b867518ea244c9c99351180119d633a8c488c836024a6986410e1a65dc9554641b01266f432047378636602439b870d32ee0d04cc884788e6f000cab7831b30121e74cde86411d1a04641a0456d8ada1e8c3d4873d1c711906a6992aa83c3163447f84691bd5060e00186d70d4e59641688a512eca56dc76040d1ae2603420b8c1831039034600180a503c205bc06881eb0b5a1b5c32086ad26e22aacc2d873718ca3c746238c3b17ee0f640b8473787d60dec51f4641879205d4606873707d237220f0c0a50b5a07843b998650c811e2eadb816c83c302942d681e10c0e1dce43c980926ae2384395852307f638f4ab797653271078605285ad01a207acadb831b02761dcca60878b03c230323c5ca4710f20da4470872b0a4238f440a976513c9078600183ed03c2207433d8a508ee756dc2d6887926ae028c0b6809b32725d9471e872b11c1181e00183cb03d60be4a60866d0f8a17f4bc142f98d06252cc5440d1814a0be430383c718ae05bc2d681eb07d21cdc6e480d100061b5c35693711556616c05889f48e6f24bc47046078b5a56dc09d860701a305bc06846078d5a4dc44d98f6d0486057a068c3e9079205d46e4860701a21f12303c3e90162494a17cc0a50b5a21e415c82f90e6e181c320c0030dae07ac03082550c822aac1f69841315a0fec47043dd97c60f745de47378b5a1b5c43c81eb057256dc19986079b6217666008da91b4e31f4c1093770e862104a16433380061ab418b986485f3))) (q (ReplayFast.packedGroup 6 0xeec1b6860f03c9016e0b7853526ae058406780c31332268c0fe4011a6ae05bc45f852d02c209bc0678999134607f402d8010819f373c27583bb0186060a052c00326ae60240b788bf003614b40059831090a029415382770b365ef43178dcf199a0e3c1e594d30a9a5a1c51382b90e1a1ecc9d88e5d19ba084c55780cf055a250215cc0031b9e0e44af48a4d0df217acc668a9d0d7a512401b8ba484ef16b40ab8276854f1b9c2d7826f10f2063c2d69387264212a44d5814b2caa104c3c684372d3e101431787b3128233341108584814b000c2429831117e05840528dcf071e0f2c21a8749054e5a1c15287b3158a31d4489939324fa316c9a8939918850a9e24280c30a690a964f392888187030c62e85dd1885030e1528708814b60c445f826f0b5a373ca698fff0796000ca698391270e1214c189809117e0c6ca6187490ec24c8405280c30dca04f43c683672d3e60e209ec0030a4a1dfc2b240c387ba278c3e88306814b30845d98a411879016e3ce826f0e1210bc0c1400b814a05bc02d801b0a5a030c0058aad07d604f2005c17507921f1405f80c130aa009c03f807d0e1a595400586d907d60dec69741e180061b5cba498d7020226442ff40c3800607ac13788790b5a4c8436b89ab01861ab409bcf6d14a20b6a061c175079214743e280c311a202fa052c05b0036029409b81e10b36173482e428d884a59643b48413089a00b4c7f41e18a5a376c1468aad03c10a362d68157037209de226980926ae5954209870d148638a4cde841d0aca1a4a0abc0030f3a1a9cb2c8a5126421dacc9c873b0d1a0c8449d4137814a006c296879d00b60ffc43c826f0b5a26ac03081371b5e37346898da102ca1b1c2e941379bfa38ec34e813680c31ab40308f6d26ae104a052c01b0a5a1e74052859b04de41742ef8dad1a22363c0b28df32a19029600d805b02ae06e400185ad0f3a4d5c05283a504ee1ab412b8255115e5cacb824277b06213aa052c00326ae60240b0905d0b5a1b5c3ce83ff014a09dc356937104aa22bc528868f132e5e0cb958115054e534c74640a58e221d2c3aa80a484ef0a342b682771b3d0a366bb8dad18fa1a8439e8c752cf602ac48d866730a509dea5e96d31afe321c45e86a10156122a0abc5ad07fe21e44d58277057e018430385d92b1a0e9414682b880c32ab4030986502ad0a362ec8165051a1a6c9f442bfa64226ac0b093572caa104c3c6870d115e290c04186910d5a237c34985d9074a0a3415ccd751b321d0c39a428dada623549b187431256342c6df83df26ed09de6d88d830a1a368c68a8e311b8e145c35088bd17e21d0c41c8abb0e6a339c2f283a503be4aaa052cde91052382a02dc01b00b602920d6c66d0745029605281ad1b0236bc6ed888f1a8d029613b80030f3a14b40dc8349027a029427942778316058413b8dd7088a36ba09bcdfd1c4232643948469026d09de0b0818b0f3a14b41378da11b5e24e46ed426f8006166c3b19319039e046470f855a826f02ac9a440a5870e17ca02dc05b02de0fa409e40a387a25462034c5250681016e00d818b00b635dc6d88d070d8224dc95e87450e86249466c8da70f96268c652954e80b7062c0b280cd1b061a541ff8469122e163445e936311162474244996b014e02ac6738c8b0776373a00dc069168a01a402d80a50b3e167400d8ad315aa2b3c568941b117a4d8c9e4891d026e2b7c15c80a315b23c74cbd41378cd62b52051cac90ebe21e42a2848115b5006e0348b3300d2016c052826f0035028639b8b648037167c00d80a116724f6c1e68277155a2bac96d8b22814359643b286a10f221b542ce936f0a8a2cd459c8b37167a028c232941b0b9e636c575401b8b3e167400d813716861cf4050821b96522bcc9e38b18826f1b542ce86ad026e1c12050c73d286e2c5c59393c715e1006e2cf859d01422bfc10d8b7916d62d7c58c86cb0832200c09682050035086e2cf859d15fe2cd45888b3f166e081410d426f8b3e16749408879026f185c159406980d236040348137181906b60b298751ac1006e391801a826f029402d8069026e167c2ce8dd71b4236bc6c8874f254a059423488bb118222949e681ad1a8e23dc65f8aad1a2632241e88a08835b368428b8d911a2604b429f88270eca4f6c9b783cd035a32fa0afc19d226504de2cf859d2502270447088790c2e59ac29184791876311c6178c5929fe4a92068ce251b41028e00186ad25f2230c083802d004a11ea034c40300b602942cf86d50b3a01a46bf8d7717f635d46b9873d0e5e059428b88bd117623049b18897114a204c48e942d18ee1ab45568705195a185c27788b11af64f6c68083cd2afd01a6001840300b602942cf86d50b3a1e6c350806902de057c232826f051a4f6c1e680a30d5a242455696cf25aa034465388eb1965028e001813502be05bc36a879b079205d40519159230a5d24bc180bf207a01fc03d8027004612ac09b842d0a950a360af816f0daa021405186ad0a562ab438293270c2e034465c426f9e2e302c3e38c0081a304d4068415f9a6e0ec43ea40d181921fdc8ae40a382de0a341e48175026a347c8c184831f61021600186d50f360404bc1807f00fa2672034c0030daa1e6c051836d2cd65694adb831b2f060ccc14680d10eca5964970936f010a1c9c4c280dd14ba) (q (ReplayFast.packedGroup 6 0x11e5bd8dd1173a52f45b740158e961d5c58e40138f964d6c366880f0db500460b0801b001600440098085008e166c1b68015168e08ec02e8aad051a1d4c92240158006004c296836d0b364d5cc0481610f3a024c00a828f0e7625d4af283992ae255bc03b8555275a020c20980a500fa184c3a99245238e067483640a58102524432a8c26808f006c0058011002614b402385ad0dae4d5c13b81570d5a59543824047808e024a042c0030036002c008801326ae05843ce852d072a0e5c39d8749002a02142cd85570ed25ef41b6894b0d1e1a9c1a595e9083a11cccab867924a102161f68aad04ed00563a485af0126011c299859b0aae11cc1b6924d249e434c89b84470029011e01386c105d2080435f4013a6ae1e7429680cf04de4e1c04289ab0126004c1478e8d099613449998046810b59545d78412808f55bc19183cb28a2262441992528027000c296879d04de024c14793870296033c3b69357301216bca698867072e0fb48fc86e50e921d84990818f002601f43c684491eaa17f4b4f84132ba2101435985e3062e251c738804708d501f60fd96550d66615a009c3cd02c260c403e878d1eaa0cbc20985f10bfe1074131801315f62bf4a838af280fb000c2c386170d7629342f1812502aa12bc17282f5174501de0498e8d051d009e5ba8ba316b62e04a1b8ba08023006c00585af004e0044a598b47047601765a28b4716861e2c4b64011864e4d5ca6992ab29aa5cac11c8e292b4a104c4d185ed0022252c382401186160042013c0030b5e006c005980926ae14b4a61837714fa0c9c0b0879d019e09bc3b093872642009ca59983100ba0e9409e878d06ce01dc4d5864117462dfc5b98b990476175a03bc093051e004cc1b8e8c80bb52cc1bb8a7d28a24aaca6a930913125cac11c81f90d061a343f782d109a603ec3218092804f000c00d852d0f3a09bca61876126424e1c3b6818f019e16bc005980929a60fb495594d5259e08e41b4802700b626ac0fc4027880a534ca6a92ab04724d5cb9586e5029660241bb8a7d064e1e74049828f0892009c7198999002610747388ec108d6251c023c10d04425ba49f990ec80273dbc54f80f50025009e0018449080a60c40fc85db081e17b474782d508d621ec4a382210c664fcc91540118e1a024c7b78a9f0a6e18ac009400b8016167400d800b00ba000c008801b0a5a002c042807d004e1ef4a618046804f021403e852d0b3e523408386d53022009c03b836d0e0a04dc30b80d10c1d02162cf80850372029419640858b3e14b40e693db0162030c04240b1800660243af92811382299cc0894c3086a07ec3dd97c32926504c7a64085988e316462e80a5187630bc630846d055d01f600186d50f362424c6b81010a2602fa008c01b0016004402ec16f0b3e06e4001879b0bd213cc02e83c91a661efc37180b10b8d014eba481708023006c00580530b3e523429680110daa041c0428027008e225403b872d0e0a62b403e8dce826f000c0be89f126ae5ef42f5402780061b54a61831b0f7a6104a5980273152559c33d89d10e0a61b4bb6833a820f1b543b292e109be18549b794f880ef1b5433d84f11245011e00187bd00ed009e18d9357004e1c343828e5d0d4e07e42098e290681009ebb6807d25550046001859f0a5a030c50f94c30eca000c296859f07fe030ca4694c306360a943de94b3191a1214013891b1116225c9e488e50022011c9c39831137618bc3d9861f040609cc60c40c3831606e40e6938727b63a34ba493b128820d842e0407d80064d5cbde95e90bd5014e001801b0016167ca46852d0f360ffc3af92811382299ca6191f90c2e59ac19083232ff617f402980030ebe530c3cd86d5116e5e0c03bc1cd03421f12029c4790b3e014c5ee8bdf1a1e01f405740538f2201dc6098c15179a2ee460c851700a501de350807700fa02bc6218bd7186e0edc33b407d910e222c9c9891b32d62f4ca0d8bd080ef167c6118c2518522f3c3ac8b9a80c3059c2c74027aa9e09fa008cc1b175a2adc621400b8016006c008802700fa01dc0618aad1e2e0fac03087b70b8e1af436b84d707b1030e013801b0016004403e80770d5a07ac06180cf8a5a09bc2d640c3800607ac36b89ab026d01de067832d09e60e9403080c30b36029415b80770d0d030e27983a501860182067c5af0a5a36342f4829504de5d241f485ad084254a420f407d804e0044005807d30ca0db43078de080fb0044013800b003601f43ce852d00b502961058c5c80fb61943ce852d04de07f4196829501863e6c62f8c65189230f437685170871009e008802704d901866108c651892318c39e85f51051009e013801100361e74030859b05f217a42798295017e0174289814080c316b40f085e8804f004413680110016006c0308003090a14b42f484f3052a02fc06083cb1f36009c130809900fe0c6ca61841331521d241e6889f2b4a0d04aed85ed008e09d462f81d518350186242879d0a5a09bc0618c0e8023002c00d85af0a5a22fc0b79809014a09940088aad00b601842cd9449020e0fb4a59836d0c1e05246f3922f238e2afc01b81c080c3000c45f85ad0dae4dc4bc180ce80b709bc2d689ab00c10046001935702de22fc008805b019e2984ab8899900fa5694af286b3134607f43b4860f307a0a5c92140cf9b9e) (ReplayFast.packedGroup 6 0x10f402485570a9e035c0a38f2b036e45dc8658035042616c491c97dd20d20674919946129a648bc918832b10ba48f422e8e9b04322afc4a881d3275a4c5caee808500f60b4c43388990142168437e421389da48ec06c85330aaa48dc8658035084a10f4024814704260162212c0f301d6039491c8fe7037641a2109c4ed01b214cc032923a836f13b406c8555246e155c29980d7032a065c834923328c2084c865923b087a012421281b712e1109691d843d02225c6a109d22f04322afc116895103a6084c16b923d0c0a5a5a06cc13b01af13b491d81af0046043408a8f9b22ee06540cb90692466108406c84c5099e48e491b85b100921094b358139219648ec03d80d705ae2afcb934425a476111c865810d0849036608a9177032a41a40d78f9b2196043401184ed2476036403d80fd247216c42238139084b14ccb8d442181c203cc06c84c52471051e0a390ca88373cac0674257adba500cb5896a90d5a095a209c5cf1439073629481cc880b216c66b41418d5205021c2c3d30eae0e049b197f10cde199c4358384850b16fc168426f8aee164c0f5851f04de15dc96641078d5611c436b916d020e0a14b4d4403b29a2d121ebc3d714ad100637187c087fb0f7c1e88d4887ef1b9436f931487bb0d7c518430586a61dc429e42af825a0c120fbc4bd2b65015e157805703ed0e4e0969414864b5a2436a8f6d116e1e6c264843107f20284015802d07260c921ecd2c1042d0f063c88c8e876b0ed42a843b7a8c262821d3c2730ebe1d8c2d3439d8a3e062a1ccc54100090dee3b18639292e150c3c240df8d2e61fa04fd4b5013e037a1b7c4ef107e551a104d3630f9a22a4b6985b50b6608249d043658e720cfa01bc03724650d2e35187a2869303a4255841a868b1cf4b39433b9a7634e4a1b8d348667274416e432f9ea60c1202dcb4700b62ce2196c22724090c5e2dd82d0815f1ab405742cbb0da66f4165430b8cda0cfa183caad025612ec9f243058ea2552217cc1430f11027e04f80a085eb0dcca6a42d18b2a0b4215bc6d5056e635a175c1650d010ba66ea84f285b704549d6946128850b5607e944085a316f4003400380060b52166c00314a1095e0018256857f000c37b425d8006097215cc00318a10ade00189088043000c01042b3800611ba0e3c003038d015e0018056855f000c24942ad800634ca153c00314790a960018ae88547000c3bf42978006283a14ac00330650a3e0018994851b000c1fe4285800636ca13fc003060909de00183f684eb000c1b24273800610d2138c00312e909b6001985a848f000c3bb421b80062a8a10bc0032c55082e0018f2c8407000c6ef420180060a120f2c00314e9078600198d083b7000c16641d5800610020e0c0030bc506e600182748343000ca3e418f8006141a0c5c0031289060e001874682fb000cbc14179800665ca0b8c0030fb9055e001986e82ab000c4cb414b80064dca0a0c003319904f600197be826f000cb13412b80066032091c0032f65046600194c2820f000cb9641018006579207ac0032d210346001967e819f000cb1440c58006127a061c003268102fe001854c8163000c8f140af80064be2052c003062d0286001868e810b000c39d407d8ec6305a03bc1650c1501761d88d4480b72d04cd58b34808f0f4c58f40078b26001a013c35f1359006e4d1848480271aacb44401187622182005c1650199001e008859d003600440058007008e2d140b7852d07fe004c59b859f291a1b543cd80270eca4f6cb2c92e1317a18541e69655061a076c9878e690a5629f40ba8b430e7a1d3c330805a804f167c0138b33286e2ce202dc21b15a9009e5b2807715bd004e00980271ba22d540bc8b7a804f16bc02d805d0d8601f426d802721d647ac23f919a808f000c00889c10f36006c08c859f291a4a0430b80070016011c45a82b2808f05bc940861716821db42d7812b09c5001e023801b0a5a004400583ff0b3e52340038093020e02145bf8b73173e2d9c5708b1f1732145c05292a4810b167ca468107166e167c050948d010a2d342878b57159e2c4c5a98517014b22ec3a79508810b021456a866b15bd021603b873d0e9e50dca1e895d16322de448d8919025a1b2420c889727922294c45927324e2439c062853f0c4a1464b93407796fa1b345cb8b1d0a2e22ec3ac9508800f167c0038b5916fe2dcc5b380af263a4a92003c5870b3e16bc02d805d000e0f349ed807d09b601dc938841915b501f65a6865316ad01de36184db004e06748f5405d96d62d2c5b8824715a5001e001879b00ba1ef40e683e30a8a530c39d8acd06da0c8408b82a312be21fc8a785a324925fec10b946b146e0bac003405da7b6497c930841909b62d4a02dc59f15a22d7c5b282471691011e001801b00221e6c005875f2502167c53391f90c2e523419097fb0565009e23280af09b6221c44884b080271a543508b548023002c00881ef001600445a3816f0eda08ec1f4926121c2476493191932c264f9c4f640118016004402d8b4500262d1c2cd81230ee5004e5a2802704e2011c00989250f6a1ec41e686cf15fe096c55698a8808f09c40238013124a4e6202dc01b0a5a00443ce800b04de2d1c02d8b5916fe2dcc5708b1f0a2e555ca03405b8a5a1e74067826f168e131c049805b135619041d2958d095d))))) (q (q (q (ReplayFast.packedGroup 6 0x47cc025804d05da260a036c6d5014101ae036806b23e10e36360881a870b12a428843718f320dbe36c824a86c71b0cc9b416b8ebe1e1208dc11b11b605aa02ecb4300ba375a19bc63730f10cae5a1835f16090ca6a0d879508d209149944325b23236ea189cb3316862cdc06d8b38861309241d7891f06f90b4e6968226857f29f406842b38d6260fa14ccb7d2da62dc2142ccd71a0a0d7c6cf40b398ae2d1462b80b318ae2c1213cc2992c021e1213bc6ab0ebe1e6c2d294e909ea0c94146424b8d5a2ab4189812b05ee3fe4961845d113108861d295410d110836caf8dd083d316fc18b41d7917a24a4410858880631c540184155829a03c44fe413582d2548c9ee8a08821708a411686f0817f1654001405188d227da001c0bf159a02fc00080510b2e000c09a85a1021614245fe8c0918022fa45fd869f0d863b241f396b3175104d66078c0117d20e145ed40bf8392165c00180bf02aa16841f481d7036a04d48ad83fd1371075e1f481c9146601cc8ad8f151b7a36946bc8d092a024e220aac0bf0f320004028851f0b521d9c1ce815500c215cc98c81cf0af2050c19a83670ab64afca3c84290cad055602885970a1202fc0e48003036a0cdc09a9160817f1e6400081c900a2165c001815503062a0453e80bf0b4214242288221263102fe5a38b39155202fa0aac00302aa16840f74155800201442cb80030b5214241ce8a8108a22aa48cd40bf911e2cca000c5970a3e1e6405f872d00024afc0aa85732632050c691971282ab000c05f80012a82017c4818aa9231102fe0e480030a3e1e64042839d0306155c02f83e903d1000600183c30392165c28f87990e5a00042b99319039e14c40a1855b1c3e11342d084cd097a133c2648a7307d22074601841f0127241c8ec400180be2cec00180510b2e2d0400080930b4208344ff40938392142455489c480a3165c0018c2b00a216a41ce98132f5a024c50a8a2d08f620941f2409383ae0cd498c40519856000c3cc85a1012601442a980bf0846109c2a1815503ae017c0f741558a3e115ca3c40938b42000c3cc80930306072401081ee81271684396815503ae017c00180930b2e08365a38b391646199459941d78dce2a040e0c1c90041024e615809282ab147c3cc85730ab605060a1931881271cb42d086a90a3e28540a0805f0ae6137404941418d52147c49a89ff0ae6024e22b8f6d28f100de8da9065032a45d2001c003073a0c8428f87670232554c2d08597006e604cc30814100be2bfc0498451159a2cd45888aeb16720f6c1b74141b026165c3b3851f039e4c642bc87ad13de4afc339861128bd00de2cb851f00061d9c08c839d0b421e641c397ad0a1200dc0e793190286382483b40378392017c1b68b3b0126061c017cb0516220f745a140038f3216a4001872d06460c84017838d077e0e1c3d58141006e06e42af8966806f0c6c02f838d03820e1c19087c3266a262457f803704ee0dc41594037860600da0a0c51f0ae6137498c896702860284266855a805f000c190832306361cb42d4851f0f3205042b984dd302605541f687c3073e09840178477084e10342ad81711d020eda0aac4dd12ce604c3cc86e529ea09e40e793190af251dca2f414180060c84191831b0e5a16a402f8b4702821b7421593752a6a1f0c30c820d04b6617caa0896702aa0b5c13c865d08ba5f6a0a0c0030636017c59d81c906420c8c39685a904962bfcaa08b0506da147c3cc827903ae2d0c11d80150f6a24a447285970e820a140a08093086650ccb298cf4850b12e44b383291286130449a42798a3e1abcc1a93b90a5e5b944b3424b85560fb41cf867b0f59000e2d4851f0f3202140c180b10ed2155ca608799077a1eac00481c906da2cec1258a310c1e047c1f6800305d9092e26184b9098a06e405083ed329e262457f881d244e2b241028ada844f0c0c04d422182861fea109cd3d0b2236f20aac7990d520552030c05f2d66084c51a816f03920024010859714b6456478a806118fe35e413c8da480c33c5463f8d791b4a36dc9c480ab00c222f437486eb1116239412542138392017c1de98b50b2e604caa983030a920d8c7a641478ae6001208ec45d00f6226415f8a2116c2130c05040d78ffa049a04dc09b028e46e204dc0d7035e2a747c0809b2ae20474865818524620e9c004407588fa0fbc03a41fb8fea205c69841b7898a063a0a3c1c90137051c04d912f009a1574142409b813616f491c409b8b7648ec22381b720d216fc8dc809b0b5e0b4402892370a72589450641b78b7e012c18b41478b7648ea06cc4bd2919035e04d8acc81670eac591409b835e3cac06b8ead0136033c310409b835e035c7568f2b036e035c89781af12be3ab4865810f06125f7491c80d90136108402280b3247a07eccae40b3a19602cc0d780d71d5a257c89797dd2472026c2108147021e578c3fa8817038616bc2d8923b02ba1e0c716852f246e5d4491a41fb844e08848fe8c9b242502ce91781af01ae257c7568213225e5f7491c80d90136108402580450612051c20d8fe729a6432c509923113b61fe43f195f1274a47f455f822d03a65a7491e81fb04ca02cc91a42139e5600cc0dbc0cf1fcd0366223843b088248ec91b9235099e150ca4640d7835e035c06c8f9b2ae2188206cc42509da48ec06c8555246e) (ReplayFast.packedGroup 6 0xb0e3c9886503ae2ce2065cb4708ca1a5c59180cb0492093c09a826788ca1a5c44588e5090e594cadd836282e31e4c2e784650d861a5c09a888b11ca21940b8848706c60efc1348aea82e305c457584650d86225c4728431263e2bfa0b8c69702e22c443ab9385071a24a4134888b2561014659a836b0d2e11f437386b70d5e2bac59e85cf00a22d1c0f4850902e21eac92c826708662c420b8c7e7026b24a49c28b1080a35de418b86730ebe1f041e686b715d60dac23e86e70a121eac0b880511e62026a028d4e100a22b345888135167105c6bbc879906061954a708acd02e205bc16144298d620602210c3d508da05a4a97871f0e261c64390981a88331b840a543f98b920b421bdc523064602121a9c239067d0ceec369848866707a402f42eb885e075a0dcc4e50719060623881b880a32fa40c085a11a7234ec02881810b42167c3af879b052a0bac1998cfd025a05bc51a9102866711a4272844485d706042d080510dc61d7c3e083cd1a860bac19985830b020bec069870d0f0e66bc26297531dc50cce28b8879137a35041ac875919ee04b4667830f06a6201c42942eb83021684028875f0dc60ccc3c289bd0c9e0da4175433383021684028875f0dc6160c2c082eb85f6034c386878709fa090a069c3c509fa034c4f29307066509e6210808307f1060602881811a8207a43cd847d0b4a0dec28f93190ae615e40a18ac1085251e42cc41c58a3e4c642b98143037f156c98a9712830334dc0c08d390b3a11945f48d3b089234f20c0c051030214cc3af85f904f21e6c14a841922921d642d281bf17de29ec2ae85bf05a106fe0968cfb1162185c94041818ebe1e6c299829508ae35345f5816f164a0594881405185d6351c02881e90392008459140518b2a2c8c004805f257e5acc0b78d4500a214cc23e818108ee11bc6a093db317a61e42ca85a5097a0b240e480611e2a3dbc2b0833a830314ccc4181bf0182165400481c500c238d42b0818088ef16540e48f1523dd11be30d861f1ad10cee6ae8d0f0fe22fca175c79f00a211bc1758d610a6611f419d446f9a8e0144a1b82ea88af2fac0968cf885d7014467f845717ea04b46af8d711a9e4a949b1891d0a6605bc59682eb08dd115e23e845688df50f4aa791030e8a0e940638ce288af167c2cc44518b5e1692028c47d08a2115c23785a1087235846b28bf70c9a0144597446f964e11446ac84571aa611bc239c009302511be23484571aaa355c27289f717d9114622884578b3a34e2228cd451a72168469e86a1101e246c489891d11164e4c3e6845117de2fac23484d90b1a24cc56644519a7634dc234844989b211164fb8b22812705840d781951e6a065c83a81ab098a024a220c1652da510e60b78002886b0ea4a26417fa2b605fc85544338eae0e32218c8e511161a5c24386f5014e0b94a954241848267aa123c0fd048d10be23484e514ed10b64e88159335d082e36a820a88571b54057442798e2089a082c6d90636096c3ce86ad015e0bdcbf998172956041409095c9010a34fc16e4425a96666221bec31506f9082ec32879b0d5a04f4105442388fa16620f3c73d0edd00e60b5878713ba00e40f3411b829e5552025c04b023507a602581e885a3012c168431780960c5a00ec04b003900e6025803880fb012c03e44218096305a0acc04b02b1106e0258bbe881b012c66443fd809619221fdc04b103d0fe602588148487012c12142fb80960bea19cc04b06710bce02582f283bb012c0ee43ef80963da2020c04b00810f9e025896483cb012c0f240d5809603521eec04b2ee1005e0258016878b012c4d043378096266a171c04b0a090b2e025971e84fb012c4c642618096239a11fc04b12fd08d602589768243012c1fd410980962402082c04b12cd021e025896280e3012c0434007800e13d428080710f7a046428f85a480e301c4003850103165eb445b94e904c22cda003c07107761b54355879b0e161c1411f8007020a0c0456383e32ace299c09193db2f3e536c11a82e2800f0c6c3cd80070162001c03885bb02121b54355870b00e21e6c45b93db0241001e18d839d00965a0c03880070d561b543cd827d071253a4050427d8d561b543858705047e22dc44a93db0e5609f429841218d5605e4a7482b902420282146c31b0739062e45b800882131e6c1c481230b4901c6025831b0d561b543cd807103160422038c04b0daa0c6c355879b00e2062e3b3818b12f2149c05240718daa654c8b686ab0e0e1c2c22e850300e2012c18d879b0ebe305c11bc0b10b49042618d98bf0d5604242c9801929d223b41e2410980960c6cc5f86d50d560a3442f986507420424c3682cb0d1a5b1419b833d046e0c0427f96932eda1c12146c28d0f361b54355813d0f7a082a146c8b7063662fca59831b30da5b1419f42618f361b5435580a104c214cc1c493db051a02ec15c8120851b1b54299995322da1692090c2610176048428085a482431aac3828635047e09f2038c6ab0f361694a74916d051a048c0d0826100e20e2405d93db057101c63cd812304be01c409084530daa052c8b686ab07ba1d94083c10705710f7618d879b07f20cdc16543c58f361d7c1e285a51eda0fe414643b7ada616342348d748757052c772416782ce244c9c992b913a501ae2708774809b000c2d3404b80d6)) (q (ReplayFast.packedGroup 6 0x473c921809b0212065409291890116488c15a8115256e496c019907100aa08a48e7814d01e24eb45e4808300f6495c21e80a327e2105c2d7940b0dce0e12045c115256e496c8e7809b0116029c019822901e24eb45e4925711d2028c3f085af28165e34056847d04ca098c4f4992d2605042604580a70136053407881bd007a205c15582b50fbe488c05695dd04c503b6221844b087a040c92a925d24ae125c22684bd03ee2724c77850880cf051429c925524ba10fc019804501da48c408484072d4221c4436887d07e2081c2fc85fb0c4a12a4911814900cd0426022925d24aa14e40a280ed2462157421f8033082a055443e88ab0ad2636431687c901d604248e7415581da48c421f803307e2081c2fc85fb0c36187425492232aaa0526b8480e320e103b621f803301da08ac3e987c92aaa21cc43e84070c360fc2084c55d021211842e495be823b490c7a5821f045208b49119231023a497209dc04900aa5c2c92b411db2665dbc0ed4103887a110c92b83f324a903de31895d4816b11c4208943b0b2602d4398853108be03dcc6284f50c8a5c840aa993925ae150c0b940f7a876104405a87310a62117c399867f0f3a165c358969508e2196cafe97130b06052403898c301ee134cbb2840b07920cfa05ac103016a020c03d943b0d621044b4a811d0cb6090c2c18a46823b6314a568122820702d403d86b108225a542c9943b253229a45b1802525ae0474c6140b58d621044b4a859328764a640a498c3016a29b45b1813b0246009496b83612e26169a05ac4110d6250ecb4a814931865c842c9929908e207c408180b508a6215c26986e10b4d02d620886b128765a540a498c30b2601c405a841b0f0605520a4c45d09ee01c2081c6b108225a542c998c302064e44165410388221ac4c619721253207c419396950b2650ec238810300fe10dc22f84530c96191ca5682c502923714bed816b0c520d9473f800915fe026c55f8e9b0ab1040e20886b131865c8494c81f10b2e5a542c9943b00e2679c05a841b010e0554b89877d259e085c0f0811902ea040c04d41558d62630cb908471056624c4170413b88e21e6c37081c68207049454b40a3809210f40aa4053820601c2021c3f3097e1264bb5860903b25014050404185a22cea01bc1c9006e05dc3b68c0300822cec8ad81b30362058c84c8a3f02f600d40678d2f207e010c05184ed00a659ac09c813b034653a4251808100f600a4011918b054e02ec221931722ea29949f941639676300c020881d019e28fa01bcb3b006e072451f4113852e2284a1784c50936044a01bcc031676058c0e48c030082033c59d881d02f6028c08b966b027204ec6978053010201ec014802301764b7ca7484a504ea00dc1a08683262e0e8c16c8ca719a216e450b40418f3a01020bbcb3b03920962051cc030062028c0e491d918062cec0bf8177032a40620bfcb3b180606c40d981c902f634bc12c876d031220742a381a30aaa14cc84c903f231a00d4021843d0ad63b142a3818302864e3c4a7917b044a459a0bdc17f02f6061484c4197934e065c0ce903a8313072459d8a3f0062300c051cdbd07be3422020ca331d8900c659d879b0ece300c05182ab0062018428f824f04a2017c004811901a20c7418f86ff1466460484c8189030a3ecc0bf96e7319e0102128c51f0ece09440b7424f8062147c3b38b3b049e094608c805e8083147ca72939104a2166402085751c5a14bca1483e70c6a11d2020c5311b8a1024020425187ba33ba127ca8f014508fe4218dba80631e6c01885a104434c640a1863c8063028c1558c03167600c42d0824f1b4a09440b7823f0a925acc1108d890c1634f446093cd0ce108febbc85a10556300c11f9155264e40d40648d88847f300c78a8d8908420af4348823e84a3028c01885a1049e36943ca82ab1806554c2a4830304a23af46c48db718fe11b4c31860a84a35de42d087670f36512412894e30632153c1384251872a060a127cc0305422cea018cc0316760a846dd8db7167636940518c030d2a099c69e89a507620f5401894308147300c59d82b1196a028c53382511a79028e158824f18061d9c3cd8b3b00be147c0688119061a070470c8d270146358a158ccb516760ac40308a6708710ac62998324849f32d40e4824f18062cec1588f15146605bc8b242b18ece4dba150c1651b49099e3b398e10cfa1d1428f811919b5093e59d824f07621a546018f2f1a1109461d881631b4a1754684424f86ee10e46dd423f874a0ec43d68dba841f602410741f3b17e1aac06a41879e622d020b8c2f304a21ae452782a1017207cc038416ba6da59b411f41358d861cf434a8003166604d430b8627151504d6377835d11e9000e0f48423026a2cd40018595167605aca7888f526b611940b8416b8b2a2ce459e8b3b08ca1b0c23e842f117a16340b080bf062504d60018b4281971d9c05f851f04e1000e001805183d22cea001c051166a1194361836b01962cf40018b4714ee04d2001c5af0f5a061c0b586170c722cfc4878b370006147c1d340cb8b5e014459a84650d860dac34b80cb0ebe1eb40c3816b0c2e2ce43ca8171117a225c47293b70de621941588545087216920b8cb390b1a2a4c0b080be8197014459a84650d860dac5a3817116460b0c124824d049e032c13383791451) (q (ReplayFast.packedGroup 6 0x114206bcc011a0e04b46ca40738606061c04d403780e600da062c59d087102f63cb88fc815b0a2c6ce40a78f360ada051c17b1a5d01962688064813b1e3c554408d8e8209aa045c73f1d6900e63af8038811307a42cc40798f3a0dea03ac5c507f1019e13a826c80cb03ec10d4063855a0a6a02cca910c8a2a5202ace8d159901262c0858300e1011620783fd31d1005e336872d002e1e1a021d4ad0549010643c81c4806b16843cd822080671b542ce879b0d52055c000402b805600cc05691ce806700ac0708f4b006641c407480e301ce49647fb92310b8600d402093910179010613f81d50506031201ac6fb02fa123c14740339e96033c0158f4b1fee03bc92c84c50b864e440c7402b80c600cc2d78043006a00ac89d90d9021e04fc02091cf024a0ba40454041806616bc0e44035806616bc031925b1e9600d421b8447036e496201ac0330b5e018c01a92570082010e0e4940a8083018c92d802b227616bc7a584c52b9206dc7fb845508ba019a01ac03300c64364015913b006a010402191cf28165f748c481931715010e0198035099e16bc7a580f92efe273cc6e97191fee55dc8c4809d0086113c0db4043805644ec86c810f027e01147a5925900860fdc05084a1089a179c2f680652dd1010e015913b21b204fc92a848301ed010601a84cf0b5e018c92d802b22764364087813f0a665c2c92a81270ff21f8c43b804124b2502cbbf98dd1fee0224bad404181fa113cbc080750a1500d603180410092502a019c06324b600ac89d8f4b006600d429c92570086035c024d0d92efe273c024404185d25f742e1844f0081010ebbc802b024a0c5c60140358066018c92d802b22764364087813f0086015401a82190ace283445687f502520c9c02c977b0249016677680d8806b00cc021806324b600ac89d90d9027e00d4022805880ab00cc021806324b600ac89d90d9027e00d402280592486018c92d802b2276436409f8567115622b43ff87f513be0d6cc00404380c6496c015913b21b2043c09f84470886112c21e810324b2495492e925705d205649218043026620043fa80552146278202ac4972e55010e015913b1e960d340219222806700cc031925b005644ec86c810f027e3d2cb8d81271716111c221844b087a040c3f9925924aa497492b84990ffe12fc4ef804324460d3c1a692532486091c0ac81248067018c92d802b22764364087813f008a14cc29c9257024e1fe401997272e0e015492c403380665de48e74033805644ec86c810f2e1a06bc031925b005644ec29c9257024a064c0cd84cf2312494c019944880c716ec0e480eb01ca023492c802b22764364087813f006a473c03c81252f9e512406c809b099e049c92b87f900c608741118a9880f3023492c80eb1e96028c03c80cf20e2029c0b785a70b4a073437098ed12461d7c1708df08147023492c91cf01e6028a075c08d24b200ac89d90d9231203ac8e780f3176903ae8c480e5011a496486c815b01da03ac56640ed805644ec86c810f027e01140cf90712dce55dc98885631fee2a6c267809b248603bc92b822933a90396bbc80e481d75dd454d40e5811a4964015913b21b2473c0798bb5231203948388125014e05bca7085a681cb00ac89d90d9239e03cc155810f027e011406c812701161fe43fa819b108e205c92981c3059e0b5c04d9223043a657427482ee81b33d2c06bc0cf00f1029e015913b21b2043c09f85330a8604c492b880508760d22046c5cb239e02340569189005644ec0c980f08083462486c8f4b0081023605385cb0119029eb2082e8811b43648e780ad2fba00ac092808d2275028e015913b21b20236087813f011707ec0934065865a4972019c2bb05ae00cc04d405581b24952024ca9b2311010612b8a9a80670874911402b89da010401580331fee03bc97792588067022c020402ba4b600ac7fb80ed2312436408880e524860544053803324ae012421e96e9045208940759231240a49540ff85db01ad00ce07691890222010407f80e52486054405381532efe028c02a96e9043208b44ad925c80570394921925b02a203b405391890082054c01992570aaa028cbc9802b021a4364ae9925901ee120c92a813b01d65ba2019c0e52486496c0a8843d0066012403293a50ff203b48c495d521b101960769189011a029c07292430082054c114822d01d648c492e806504fa4962076d7a10081029e02090d923122a6c045c0ff1ee10196154925480830194b358041014e2b32020c065270e473c02085af09da502c92d80ed014e3d2c8c4819520e206ec0898ff7129a022a078ce3721b1010627680a7008103ae9218225021101968e780ad014e14cc2a3855524b6495c0a78049087a436401a80e501d63fdc078806500b1042608e920481e3496c21e8049239e053c7a585af2816022c08980f120e211f424b978d24aa1f8443a97848117473c92d940b248643640a7809b011608a44ea97dd0ff257548c440f1a486436401a925b13924974c6c822d2aa903ae072924321b200d42a3925b0aaa495c21e8049239e053c29980ad014e03ac2d7940b037641c424e97cb231204440ca889d24622724c6c977c81d7496c21e91cf029e14cc97140e59e96050a056c0f301d6039492c8ff7037641c2053c4f314aa373a051c4470206574c92c408ba0e2) (ReplayFast.packedGroup 6 0xcdc605801317fe0116022861703cd004e0458c05002630342ae8011181230042ba85a117fa231c5fd85030819022e00984d5181a1574a1094b6802730340088c090daa3004045861701b2301434d8743296e246446980db17fe4d9c3878c0b17fa1df400940db981a0364602869b0116185c2ae8573181603cc1a240d98116185c606855d0022302460083370c6e302c60381e70e9a2ffc565851f0ece03ea045c0111812022c60286a70a5e4aa2045cc0d01b22ffc2b98c0b0aba52dc48c88d301163bf460340d9981a004460486d5008a302c06c875f066e2ff460287430025011660081e7286e2feca1d8c05296e186c48c8c07114a56e4c5e401b80223024600807f010615c42be845b08be16040228bff1806302c602801b290e27746038c0d0c36079a00dc5710afa169a009c57317fe004460481eb0b06160406d80df07de006c5fd86ab00260ae200dcc0d0036300206fc57317fe30340088c09180245b45fd801b8036542a06dc3393059006e2428acc8023004400d859501b600142d340db8022006c2ca8c0301b62ff42ae85731816165c5fd92b501ed006e06d8bfd0022006c489927d01be051c2b983f5181d037e606801118162c8460785a10009036e008855d01b6300c06f8bff0ae6302c07c8a87181903e606d801101be2ffc2b98c0309c23004361855d0b2e2fec34b89c70b66391c21788c881bf30040088533000a233460740db802216542b7857f17fe0014605874f181e5a2c08440118022303c06d8c0d1802245c5fd859301f1004608188f301f2004460592810b3e185c5fe80df0b262fea081d27d272603e4600810317fe63dc952810f181d040e07c80db181a1a54600810317fa4d7c2ce8c0e8207166c07cc01101b63034600898112fa300c00d891b1226247444b88e5272649f43e6810717fa03e40818c0e820f1a5423686c30c0213841b192a5096212b42d985b70456039c21f811a8037303434a801b0f4d03e62d08bff1802036c9c988f90cce506c5fd96d30dc20044605875f181a1a543c286170de2027453383aa8023036c6068c010eda042448d891311ca041c0868c0300222f2c07c8bfd0b422ffc02f80ec81f31cf46008a890c02241420a861701f1004606d876d021a300c084891d0f9a244c08393931236222c606873d0d2a30045668009002228140158be917f6121418d8419073a1692086c5930219043e2cf8bfc821b036c60681091226041c074c0e917f504266518c0c820f211460740fd88d21394c5981d681b703f406d85950b2e2fec05f8c03159a30045ff851728362224460936317524f3449598f7181e554c7c796b317d202741e684351795036e60580fd1802165c5fd85951806036c05f8bfe81fb041c607810917fe04346058c010b2e2fec06d80fc821b30040848bff0a2e05bc0b08acd0dce554c5338ba90b2e2edc77283030d322fecc1886c5048a11a40558e5513d504260b7851f0ece0e74138839529c5041e5668c010b2e2fec2ca8c030a76040e9c28bda81fb165460140fb959a07f408c8f1c81f362f4603401ba96e3014566801b1e3903de2d08c0e81e71d445ed40f18b422ffa00dc01b03f903be3ce86b528563e3c1c480a081d7070456640e98b3a3004a1b8bfe81c719cc49f406d8f3601b2047c1e90041011e9b78072807b0f2400383ca801b2ce4075800d06ee00f453e8047000e0e74047807329c255741d2816101c6244c9c996d3166d038eab2958715f1023e01e800d000e0ddc53e80470ebe046428a808f055601ca047caff317e55741d281610b164d8c48e80e8807b2bac02384af160a4a5c48c884d007a023c58840918daa07ca047cb050e8a0c3c19583b50662077c94c8b3c807b011c5829297123a1f3448993931236225c07587450b262cec588830f011e2cf419b80e3168200f459a408f8ebe023c4318190807b11b427088ef10a2509c361858d096216dc048814f007903b648c88d3123a1d3c2b08cd5041103562708134801b003459b85170b2e03545978afb04922b348a98b1e801b165c06a800d174603b42d08b6681db165c06a8b2f15f62c7c2368acd277a4f7448840eb801a2d1a074d5870f523204b26833715ed03565918aeb159a09241d78169258a22141c193630e2e2474462405ba58a244c9c98884801b2ce4588800d008e016c0748aef01c6074406a8c8081d366ac9af8af72c9e074202dc00d008e1ebc074964f01c6016a074c04716221a8c59e80d58e8603acac7400d808e003406a8ae701d22bfc58c8b1d0d464d7c5908b0f0f3a096c58a8123163503a63678b1d0e7a2a3442740d5808e1d5c074899315e62be439e8b21250e4d4457b81610d5603b412d86d90302035457783a1074a08c2076caff14464dfcac7892903a24f24a1d995f0c2e2842074c757008e1a8c0748aff14464dfc494892511ca1f2ca5b95110e261cf49418b7d172211b4a1d8b650c2e02d44db820c81d3003402386a301d203ae1ef8acc81d303ac074894881d725b45be40e9a6be563c4b6874316ca10a45c840478b2e2d12006c59701d22dfc57d80eb008e003449292932ffa2c7a023c59701d2011a075c59706ee05d2074c3770b2e03a40ba83d3062a1d5c53840e99632281c56640e58eaa145ca4e89130f4e197c331947481c7529c05a40e18d56041a06cc4a90a66)))) (q (q (ReplayFast.packedGroup 6 0x147c020401b80062d1c2cb801b03d22ccc59c8b3b2e260ffc0238b410d2e03f2023c1cf0a3e1d8cb8984590ae64ff4a3c9357017d006e2cb8b3300062d1c59c8a9326c608ec1c0400380362ce4001809d008e21a49b196d30c162cdc2d08b34808f011c00d800302de027405383cd16460c44b28837f19762baa053c1e9014d006e023800303d205bc00d80a7817e3e3a00dc0030f1e05bc023875f0f325de43d7801b014e06d406480c507b2035c87840c9800605bc05f83cd00061e3c02387af0036029c0da80cb07520322065c16f2ef21e643af83d921e21ebc00d8d39025a33da064c31106fe21a42cb9363076d029e0018047064e07a469e80311b2e369469583111f1e0f34306404783d200cc01cc327008d000e0f48033064e000c02380138daa1aa40f4875f116e0cdcaa98a6730261b4c0538039006a01e41c38389042a16940ee806c80071ebc0f4801b00062d046db8dab2aa632141d980130b2e35f2001c7af03d2006c0198799000636e459d80311b2e36943af955314ce05941ec8f8f18fe15241818d09076604b489494d321e9000e0f48033064e000c023c05f1685000e3d7801b0ebe554c00181b5008d000e53395530ebe1ebc0f4801b0066000c06480cb030e383c0b285a131da0a2c1e696d31182204c0d4812d0b2e31cc68083b30025032eaa98a67044d03260f481c90f5e006c3cc8d871b5a64842d0875f2aa6299c1ec8303334e035c882400383d207243d7801b006613840018dad3242554c53383031966669c06491b7285e4132001c4a9000611b427087af13ee006a019c1e9006603ec59d40a983d2084a019c0a901f600cc06585a10007000c06fc5971665032e0818033015200143b680fb064e0db42318b36806703ec3b68327170a0c9c05481070066604c082876d0d521e640f485a5059a07241b680cb0f7a038c9c380df220e413c0d291bc819707a40e486d50d521e6444a8203052a119a019d8130ece032c019410781f62d02082c0fb159902a6054876d064e07a402f8b390e961db419381050cce0ccc0f4804d02c208eca5f410583d21db4193805f03d2165c599846915720584026410386be2c4407dc76d064e0cca07cc79501d10236469884d2fd6613c04640f782de02fa07ac37107c903ce0c185a681e300440da8da481d70594a2296d2808b05d402240ad815a026a074c31507a2145c41d96670a2e63f2071c9a7032e45ec0ca906a81bf3ae40cc815e81b700342cc40d988d21b0417540a7acae4fbc38340a18a2e1d7439296d281174afcaa081f8809f2454a50403f807e013c045870b0d565a0c044408b807e013c4e8894b261102063ce8182809f0c6c19f808b007e028436a98bf009e029c1b98e2930da268c35680810e0a4b8432c40a786360284c5f86d5067e022c01f80a70602090c35696a6814f028436a831b011600fc0fa834305fe60540fc404f86360d0c19f808b007e619402783a081430c6c1a1833f011600fc050986507421a0c12d804f809e61b405340a186360d0c19f808b007e0284a599309304a61b4341804f014f07d41b940a1ad061e741cb80a105a216a40918088814301d418d879d016101d60f485a6807f00fc03a85a709f616b203ac007302601d42cc403f86360e7401f4081863602bc09081ed303900fe06d831b303a028418d803f07420204bee930907da252c3ce9687259e0b7425c808b05c616a2050c79d007e03d418d83a12612036c4a583ed01425f7407180a701be607201fc25b07da020401f80db05e900fe18d803f05be53ea01fc353007d020618d8081046a1da412d825500f6036c06c94d52d6a61a4cd7976d259902060f1831b0742020406d879d303a037c07486d92fba0b7438097bb01ea04f4ccc85a926ae4a3a074c6d926ea647c16a870305b9037e18d83a126121e7416481d3259e63bc3b481f90202041206dc0db06d2535206dc0db06ce535206dc31b0f3a060c17180db00e213e42d240db89fa169206cc31b0f3a116c19f834302ba08e403882e309fa08da053c233045e0cf2045c23d0cd101161e4802a803f4d5c95f87990b4e017c0c181cf0ae650acb2a882280274e6c40481ca8023006c00980111812300400f804517fe23345fe887903d6301c07086c706a9011600f87630a3e004c0088c092632073c0f593fd0546185c602882307fe17846069813008309cc05f401f8036302c3d78c01003e2ffca5e8c0d0b2a169a00fc01b18161d2c5668c01003e303439e950502c202741998c0d159a006c600837530ca301c24293fa803f0044604859501d5006e60780111812006c60685950115006e00d8013002230240f485a501d61d9c3cd8040803703c40088c090026167c6018c010a66006c5fd801f008a302a00fc6ab0daa1d7c13b887922da007c13c401b980200446049437181650d419b87431809004e0098c030b2a15fc6068c0b0036303c2c980e88037004c6018595181a15fc605873d0ade2ffcb3e8c00802716bc00d8c0d1802004c607801118122b340e480a701ca2ffc2b98020814f2b3478e848503fa6194a598161079a364a00dc5970022302435487990b5e006cc098acd039214a40538257143230ac38540a78bd20e9c01040138b5e0044604801301171aa4c098597159a072405385e929a6062a009c01118123004606808b180a) (q (ReplayFast.packedGroup 6 0xc3c05040bf804e1d7c3b380db039203f4034856123da001405f40db8ebe072401080e08157653c891408d8d4a0ca2013c08d004e1d9c6cb4027804e1d7c3b3879b01560f8c2cf80c51b3e31ec0088d851b2a1cf41838d9d0d0a2cda055c7bd004e1d9c396859f01b602ac0928c6b1756523c64941258ebe1d9ca59836d050a491206dcbff19620f6c68240ab824a51241d140278ece1d7c13280ab015a1b543b28d051b3632c412280db00220f6c01340db8eca1d9c6cd80ab1962091406286a30f2202346cb8d05000e00446ba951d3219009e6cf8d05050a335c187802701b61fb430b82e52e9a3662094c009167502ae396955d02c262fc1d28265011a1d7c3b38d97018a367c39e859f1b2a36144148d75007a19f46ce408d8ece1d7c396808d196262fc2d78132811b04a43b3813518f61a8c3af8d9f0e7a1d946cd8d0505560914056813b074a0d2c48d8919106a4f244fc980f0c2e36643539791011a077c66b827b000e35d40558b3682771d9c09a812918f600ac1dc8b36826b04a43b3875f1b3e1d946cd8d050e5a04d465881311b3a1ab409d87bd298904ee1d283bb19ae2cdca778919328202346cc41358b5e1d7c3b3872d317e04ce0048b368263081444041298ece0312093c051021a00aa081c103044d014ebe1829f2cbe5aecc87845d00a5049612d94b482435a1405d402987d206841f64025804a00a412940db8d961d6cc1540018002036a01ec00100790476000823e8237000420140b3800202ca08ac00119c9044e000988e80bb000402e411180020b1a087c0010e3504360008832821300047c4408980020222083c00131590416000949a82070004a0940fd8002475a07dc001079103de0008c8881df000468940e7800232fa071c0011c3503860008b4481bf000469440d980023592069c0011c1903260008d46818f00046c840c580023682060c0011bb502fe0008dd2817700042cc40a980020f1a04bc00101760a4404b8f88811700040ba407f800236ea034c0011bad01864e88097313d014600083ca808f11b494b891b1226662c1e04045882a352a00fc74b07be54343dc892703320cba009c5170e7a1d3c2b0963d2566082448e400d80020112001c79d063603ca000c00300020ef4c0a800100060ef4a6a92ab0472022a001c1e9039205bc0018013001a188c00981e91b6e1e048b24003801a1e3c034800d017e5c840f48003003e03c48b2401f83d2004400680bf0f32007c63f83ad015200c4030800505da1d7c17c401f801a06d48b2400383d200440068d3d1a7627ec7014001801a07a400180011541000e00f800d02de07a43cc805f00060e2c1c781831f1d000e05f801303d2007c006816f00be299c18180010392000c7a64041871e060a00fc00d03d2017c2d38041003d000e0018c9c800307a40e480c9017e000448183c302de02748ac400183d2031400085a70b4a1b8402380bf0bfa0304a7480ee8003031402081e90f5a28ec0004047818a4c6406281e90026169c4de800501f9004e009876d008d004e00681e908e61e6400680bf0026014436a80432ef21d7cc0986a9116e080c2f4401380f6004a034c5e90019004e0099813077a1aa40f48051116e0f9402080690b49014600980e300a201ec03f800d30260ef40b781e903921aa43cc86d722320bec0bc807187d6107c51f40518da6604c35480bf0f32038c7b6807104864c64070805080e31aa47b686d7048601c41e2870715063972034cf6d0dae0bec069921c80a30da42c180cb0f1a01a4523404783d2070400640138006338c05f81e930260f0c0098046801b003405f8aea801b00340638003166e2c140738b46801b000c02887af018e02fc3cc8b39166e2c1428f8a8101ee5a1c0f78b43167e0ef400685d10d8e4ecc599892908d21a944d495371571014606f805116722c449c2892911161d5c36086990f2611a406c84e50372627459e826910c902b618180ac818f000c58280c7079a640453f8b22818f2ce4063810301f6506c06f40fb81f6000c58288c1279a604c1d283bd16460df45884103818e07a459d85331682165c599831328364d8c1c08f8f168d03ee05f8aeb00062c141248245164629f457f83bd28a1031e05f80c716720e049b1941b01eb003459940c79672031c0b08003160a55a404e40c7818e145c2c588c1279a02fc5918aeb14122c42063c0f515fe031c0018b052d062d0207ac3e3168d031e28b858b117a02fc37382ab0606061c3628533159a000c5828b1115d60ef4063812d0d3209142cb8ea713522cca05fc10301f65accaa99779020a03240b780f50212041c4a980fb2d6604140f480bf29d21b8caa9816f0f325de435b89bd0bd217f41364109828e188c8b2410781f61d7caa980bf03d2390a07ac0bf03d203ec3af98ed2aa603d207dc0fb020b000cb598b04820707a405f85a680af015c3e240bf817e554c0b740fd8006338207bc79901ed03eeb59833281ef1d8c04240e7873a0c6c07b40e383d216a2065c3350cd903260f48003154d031600181e909cd029e1e78315049a1f3c42c82c1265e0d441ab80e704520bc2026c169250a244cb1e87150e2e54b42c540399d1a512408f40338ba2673a001c03303d2000c01c401b861e2c42001c0a703d20c9c00d8003003e0132053c00303d2011e2d380418ec6) (ReplayFast.packedGroup 6 0x1232039c6e700e5016602c848c823b09e4246411b82361232057c0af0919001e003848c822b0dbc246410384de123200ec01d0919040612e848c81ef575c246402180421232078c9d1091903aecaf848c81cf0fec24640dd8a56123200cc0190919035e4a5848c818f66bc24640bf866e1232056c12b0919029e091848c814b5d3c246409b916e1232040c1eb091901fe8f3848c80f31b5424640778d5a123202ac6ab09190116328848c80730bfc246402f8a061232013c2fd0919004e39e8ca8800b0224041800501ce004c370814b000a00446598013000a2bfc634958912264e4c22088f08027001457f801303d232d2009c005196612340028caf08da13844fb8010801f1384053938c800b07a4002802700260aac027879d091a00440178303001e109c04d82e7051631cc09683d922060594039400f8022003c1e6848d0b4200e406380f70966051c0a0804480730aac181848d0d2a109c04d8e0f09c2029c44984ee805f004c00880270556619401785a10f3a4c640a085fd25a20372017c013001e1efc09985a4800b009c009800f0f7e0aac246802f0a923424c328cdb061e01fc34a8c031b4a00e4190832303ca35e40188004807301fcc328cdb0e8a09541d0803116760e940758d96805f009c155802f19b661941134005801e0f340028d970cda506c1ac8855117500be03f8745064e123434a8c0300622cec6cb811d01d63692013c013009e009c246811907321e1430b89bd06ce003c49785150f3a04040b087bf0556004401780a52ade602410786910072342459d8d971b4a1104096875d00aa22ecbfd88a52b1500e60e48011091a01dc2c588bd11ca1b1437886ef08d6135415a803880ef2ce406b80f1222d01566848d971b4a36d4c8396d2805f004c00783950101009e009800f071600ac08687bf009e602403c81e50175004e00981e902521692009c0ad004e07a42468129000a0aac02786e10296049402f83cd06da004c04d955f262257cc09c9609005e300c5c78054805f0db4017401386da001415580770022004c03f811508c60312009c73d2c7a004c48c8d971a12336c7a982ae80271cf4b1e891912264e4c00980bf0809004e68280131a0d02fe469873d026227cc10840ad804e0aac05e8102804f123409d804f023207a40948005055624bc05f80ad004e004404d82e70a920e4c639413b83d204a42d281358dc204ce0a580ba817b12bc05e41298b3a04a4146805e825300c42d0848d009e1e741bb82bf159a07245c2836d160a471c07e9921248e2cd2092c59f31d9046e027820a820f167405d40979016025a013c02732dd024e0968107227e47649c385ab0126464a06ec0dd05d9020e027936e80ab44dc8e39957032610748bf40398106416a007c00f0ebe07a4c76400f8022015408d875f08021f0437080392aee05bc007411b8f36050202ac11b0a8e1d7c3e0868305b601540d6411b823604949ed85730ebe1f04370868307461ce40df41258f36010208dc75f0f821b8434193db2ac60e6c9ab87390ae61e14c69855a81d302ec074816e80cb019425340e9872e048a072cab1136a390205ec0510055029e9ad87cb10924efa041d07d0b6241ea03ecb3700fa2c8c0708b4701062bfc0538a6f15d5029e59c808315fe2c8c070807d168e1d5438e89252526069c58287cb26b6506c599929b327d020e03e8b4701c22c8c59c851701062d04c7b8917124e249459987cb2f322c14053929b167a173c3a180bd1621029e03e8b39168e038404580e4810701f4053807d16722d1c07080e501c201f45a38b3905ee145c3aa8b23074a046cb248b3d0e86529203ec07d0ebe2b34299879b16220a54096816f013a440a03ecacd01c22c8c3cb8b430e7a1d3c58880e9167101360268b3880f7020c03d857b00f9029e5a3808b16462c44c928aea8077003405381250075029e35682651646049457f824d0eda1b9c1eb80e116222d1c3ab937f0d9e282c494892d107a029c86d8205167d04960f586d904960032083c533025a280206dc04f0a8901de5a180bf002232f406d8d1107b601dc03481072d1a24943e588b9314a338a083cdd900ef01a406d804f017e09543ce82e500ee61941dd89a3023205840808dc30a2a05b43a18dad012a06345278d7e80ef004467188b912264e4c02f859f1b1e01dc6d640db997a01a46a286950156004205fc6e705a501ae6e8869500d502ae7ab89a481434d6c3e5829280ab518c3bd9460809f07a4013c04f1806013c3af87bd02521d940278db51a12009c3b3872d317e0e6ca7580ab1969013e05080270ebe013c2b08d10809f02840278b1100aa07248f64055836a2f6a027c04f0ebe1d9c17092c7000a02840d58d0f0daa02bc39687bd298a062cb8c8054809f0284639875f004e02fc5ed8d111622013cac440a1817e1d7c3de80a10e7a1d1467194b3020e001c05d40a18f7a02fc3af87670e5a028406d8dd12c7a244c9c9810704aa52cc1d1805f02c20a62083c75f0e5a0b4cc5f80090001036e05087bd017e009c3b2875f0e921cb42b080db0002002401583b919060d1c64240dba966531402f832b01b502863de80bf004e1d7c3a4872d01760284003856100be049c19594c501b71de41d295a681431ef405f8791004e1d7c39680bb000e0db402f810706562c1479c8b7d02c2))) (q (ReplayFast.packedGroup 6 0x8ca6897210022004ca81808b00525be470b4015ae42004400680132a060c5c04580e509da24bc0904013801a02a41cf800f09e61e7400180ff01ae010a007d7790f89003600786830d16000c006827f00c1003600685e8801f0034005868d0d061a2c33d8003015e02b4054800f05120a04092807101ba02ec063802f092e039c52380450091003e001868d0d0602bc054800d00161a2c3e28283050e018c1b48052801b002c34686830006003405780a903d2003c00995bf002e0cfa009c00301e2048c2e5830a801f000c3468683015e02a43458201050203c409185cb01960d02006c00f03d2003407d86830006097c12d831b29ca20b405281231cbd003e341867b000602a412d833b00fe0722006c00303d20034adf8122801b000ca72805880175de4001808e800f000c00f4005823e0042001c1e90392000c02f8009000e00440da80051dd613cc0b7831b0b4e147c058400580060024002816f09e5001e0018009001a004c087802a800707240058011001e36342f480cf05da13b44978003000a1d7c00380a88007002c2f4800f00ce000a005c00f002a1ebc00881c9298e0064005801b30423ffa00dc8bf2bd603ca00ac01b001e005400e88bf00825be200ec00f00220724a6391d9036a36f200ac0150182005407e8011000a058400783a5019203bc06283d11022535a00ac01b0d2a003c1d287a712264e4c0b08014803700140b740198022044c08240159b465b4c6d8400f8392003c002801526ae1e746e7809500964b94058400f805605bc00a800f011500563e281310b4d003e00280a9001e051c0e48f210176048405b8086801f00b4012400d801a00240188c031b72003c06f80d901a60174071400f9a7a0ec4015400d9b7204440068d671ab615b4008400d801a0f346dc8111076218ec0b39564801b05bc01b400380a2000c07d400781960212000c0e100021ebc03a8b390002001c3d7800d001e00542fb8925267a232c3e580a116660584a5b83a5167a16a4075801d0169005600087571621003e000800d0206005400085f7267a12da003c001001a00ec2f74001968e000403e8b23001a00ec59c8b430e7a004404e85a1166a182c4609363279a247458893e300dd00060f480bb001a2d1c0008007006a004a003c00d168e2ce40008007160a014457580910b42006c57f4001801a2d1c0f48b37001e2ccc00c80008037011c59a401983d253a4094400f9672001c5828745001e2cfc00d8032800f2d1c0078b3f001a2ce40038b3300322cdc08d8aeb011a036a00ccb47009e0ddc53e879b01a1003e0068b4703d2003c00380ba801f2d1c0f48b3b160a1d140078019002604340594019966e003459c80bf00322c4459e8b33061e104a007c00d168e00d4041400d81c2003403e8005168e013434a98f7124a1f2c00780692c96016a034c011001a045c588823b32a1016e006807d298a5144039400f809a004400783cd31ee24943e58927114a3d4c49488e50eaa1b042d786952c6e1e8465187150e2e2c4409689b12a8614fc21e810b116501360068b36801f003459b800d00fa001400783cd009a63dc49287cb00b658dca5b8b05167a0c6c4d1807304b60e840b0808880b70e94406404d801a01a403e400f801a01f40028b4716760044006807d000a2c441ef8092801b027c007809d00222ce400680a900f62c8c02680e1019a016c5a383a5020e15e40b8409f81c2003c3b1851f023207a404f80bc809b2bfc0708011014e013459140a780d2004457f83e1014e146c07040a7800a003c07083a5014e02f459c89171666164c04f40a78ec60fb4130400f814e2ce40708917001e004c07a40a7801e01a60028b46801f07bc07085a1001e01a406a8b34813f1d8c28f9319039e15cc08c80bb09223d542fe90770482371406188fb0c065a8a044cb47025e2ce2035c3950f3a060c2d285a7000a03a200fc01f017501a62ce803080bb05a428b874f062a03e409683d125a6214c4518304801f02240088069000a16842ce8db9001e01745be8dff036a0ec4035405d802200140b4805d00b5003e34a8d5f1646353c0da800e811300440348695000a367c04481e91b72027c054807d13f611049b1891d296e58fc6b5929b1a69027e0028d5f002207a46dc808900d21a543cd807d015606d41d88cc30eea169427281371bdd0226643808900d200140088d9f00fa110498d95888113325c03480051abe0044692831507a20c22041c0a90026049a00fc0a70b51004e044833303d2004c09a879d0026007c57f81370175007e04482ab025626241f68424802702241b6812b16762c143ce80110392471c07e8013162202e45a1801f168e001403c808301b601dc04f9488803f0044260823b0b62563c331801e81732cd40da8d88816703845a18b39166e004c07687a481135de41dd803f000a09541dd93090f3a02240f483ed026e16a2058cdcf03d202c409040a9815202ca033c29d0176125425180b92e262e0c2d285a70dc2019a098cd51017502ce059802a80b7016cb2640b18162169a095c1e900be2e12002c6e7000903a6074848c806b00d4246405380a61232035c6e700d500a6014848c825310ac246403b80761232030c06109190496529848c824710b4246403d807a1232036c06d091900fe01f848c811f023c24640918122) (q (ReplayFast.packedGroup 3 0x14035809a800f001c004c16f0009001e0f48009000a22fc0938255000d00260028003007e0e4445f81e9000d00160f481c9000600840078081001201dc002800d0152004403280150026169a00ac00300f2015c00180090252008404d83870176060ca74400d80060024013803930ca00343af804902390036004800301ee01c420f80970145001600180210102003400785a707da15cc3b182f90009004e1f681411039003e0018081022a0022006c00d000601e408080ba80130024007800d00a203ec084879d063607a40c180bb000653a401e8028801307a4004800f801e003400180152af60154bae809900da) (ReplayFast.packedGroup 0 0x800b00125de4003800303d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37034 : (runProg 6 (evenMask 217) (s37034,get4 s37034 0) p37034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h106 h109 h110 h111 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37034 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,(R (R Z6862 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z917,(R Z4342 u91 91),(R (R Z7521 u64 64) u128 128),Z917⟩,⟨Z1718,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),Z1718,Z1718⟩,⟨Z2639,Z5732,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z171 68),Z3645,(R Z7037 u74 74),(R u68 Z171 68)⟩,⟨Z1104,Z4602,Z1104,Z1104⟩,⟨Z1931,(R (R Z5121 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u117 Z2744 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3840,Z7182,(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R Z4782 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2070,(R (R (R Z5431 u32 32) u91 91) u96 96),Z2070,Z2070⟩,⟨Z2901,(R (R Z6398 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z660,(R (R (R Z4071 u32 32) u79 79) u96 96),Z7353,Z660⟩,⟨Z1471,(R (R Z4882 u78 78) u109 109),Z1471,Z1471⟩,⟨(R u106 Z2282 106),(R (R Z5596 u32 32) u96 96),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,Z6719,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3491,Z6902,(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z4406,Z7588,(R u4 Z980 4)⟩,⟨Z1790,(R Z5001 u79 79),Z1790,Z1790⟩,⟨Z2672,(R Z5837 u109 109),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z218 65),Z3696,(R Z7068 u74 74),(R u65 Z218 65)⟩,⟨Z1124,Z4676,Z1124,Z1124⟩,⟨(R u110 Z1967 110),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2761 53),Z6170,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z446,Z3880,Z7217,Z446⟩,⟨(R u121 Z1279 121),(R (R Z4812 u78 78) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5479 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2927 57),Z6454,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z717,Z4146,Z7400,Z717⟩,⟨Z1498,(R Z4902 u78 78),Z1498,Z1498⟩,⟨(R u111 Z2444 111),(R (R Z5623 u32 32) u96 96),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6748,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z6924,Z88⟩,⟨(R u68 Z1016 68),(R (R Z4454 u32 32) u96 96),Z7691,(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R (R Z5031 u79 79) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2699,Z5866,Z2699,Z2699⟩⟩,⟨⟨(R Z280 u78 78),Z3741,(R Z7096 u74 74),(R Z280 u78 78)⟩,⟨Z1155,Z4722,Z1155,Z1155⟩,⟨Z2010,(R (R Z5246 u32 32) u96 96),Z2010,Z2010⟩,⟨(R u53 Z2808 53),Z6250,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3990 u78 78) u91 91),Z7265,(R u4 Z551 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u111 Z2216 111),(R (R Z5516 u32 32) u96 96),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2950 57),Z6546,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4206,Z7438,(R Z783 u32 32)⟩,⟨Z1544,(R Z4934 u79 79),Z1544,Z1544⟩,⟨(R u111 Z2485 111),(R (R Z5639 u32 32) u96 96),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R Z3259 u128 128),Z6781,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3589,Z6965,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z4498,(R (R Z7786 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z1865,(R Z5054 u79 79),Z1865,Z1865⟩,⟨(R u53 Z2722 53),Z6006,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3794,(R (R (R Z7144 u64 64) u74 74) u128 128),Z334⟩,⟨Z1180,(R (R Z4749 u78 78) u79 79),Z1180,Z1180⟩,⟨Z2038,(R (R Z5348 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z6322,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,(R Z4023 u78 78),Z7301,Z599⟩,⟨Z1403,(R Z4852 u78 78),Z1403,Z1403⟩,⟨Z2248,(R Z5564 u109 109),Z2248,Z2248⟩,⟨(R u121 Z3027 121),(R (R Z6650 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z869,(R Z4282 u109 109),Z7468,Z869⟩,⟨Z1573,(R (R Z4957 u79 79) u91 91),Z1573,Z1573⟩,⟨Z2581,Z5659,Z2581,Z2581⟩,⟨Z3375,Z6819,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,(R (R Z6883 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z940,(R Z4358 u91 91),(R (R Z7545 u64 64) u128 128),Z940⟩,⟨(R u106 Z1743 106),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z5744,Z2649,Z2649⟩⟩,⟨⟨Z175,Z3674,(R Z7046 u74 74),Z175⟩,⟨Z1110,Z4614,Z1110,Z1110⟩,⟨(R Z1949 u46 46),(R (R Z5125 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R Z6114 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,Z7192,(R u68 Z379 68)⟩,⟨(R Z1233 u96 96),(R Z4794 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2077,(R (R (R Z5436 u32 32) u91 91) u96 96),Z2077,Z2077⟩,⟨Z2908,Z6412,Z2908,Z2908⟩⟩,⟨⟨Z669,(R Z4093 u79 79),(R (R Z7361 u64 64) u128 128),Z669⟩,⟨Z1475,(R Z4886 u78 78),Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5601 u32 32) u96 96),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z6907,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R (R Z4422 u32 32) u96 96),(R (R Z7622 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1805,(R Z5007 u79 79),Z1805,Z1805⟩,⟨Z2678,Z5851,Z2678,Z2678⟩⟩,⟨⟨Z243,Z3722,(R Z7072 u74 74),Z243⟩,⟨Z1128,Z4682,Z1128,Z1128⟩,⟨Z1977,Z5231,Z1977,Z1977⟩,⟨(R u117 Z2781 117),Z6190,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3884,Z7228,(R Z464 u42 42)⟩,⟨Z1299,(R (R Z4818 u78 78) u109 109),Z1299,Z1299⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z5492 u91 91),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 Z2936 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z728 u47 47),Z4166,Z7409,(R Z728 u47 47)⟩,⟨Z1506,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1506,Z1506⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨(R Z3183 u46 46),(R (R Z6763 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R (R Z6931 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z4462 u32 32) u96 96),(R (R Z7717 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R (R Z5035 u79 79) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2705,(R Z5958 u74 74),Z2705,Z2705⟩⟩,⟨⟨Z301,Z3761,(R Z7108 u74 74),Z301⟩,⟨Z1160,(R (R (R Z4736 u78 78) u79 79) u91 91),Z1160,Z1160⟩,⟨(R u111 Z2014 111),(R Z5313 u91 91),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2818 53),Z6269,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7277 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1346,(R Z4838 u78 78),Z1346,Z1346⟩,⟨Z2224,(R (R Z5520 u32 32) u96 96),Z2224,Z2224⟩,⟨Z2999,(R (R Z6566 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4226,Z7444,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4938 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u110 Z2495 110),(R (R Z5643 u32 32) u96 96),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3327,Z6785,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3595,(R (R Z6981 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1079,Z4518,Z7806,Z1079⟩,⟨(R u53 Z1879 53),(R (R Z5060 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R Z7161 u74 74),(R u4 Z341 4)⟩,⟨Z1189,(R Z4754 u78 78),Z1189,Z1189⟩,⟨Z2047,Z5357,Z2047,Z2047⟩,⟨Z2866,(R (R Z6346 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨Z615,(R Z4028 u78 78),Z7314,Z615⟩,⟨Z1436,(R Z4858 u78 78),Z1436,Z1436⟩,⟨(R Z2266 u42 42),Z5573,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z6669 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z887,Z4298,Z7477,Z887⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2599,Z5677,Z2599,Z2599⟩,⟨Z3384,Z6829,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3462,(R Z6888 u74 74),(R u1 Z15 1)⟩,⟨Z966,(R (R Z4370 u32 32) u96 96),(R (R Z7566 u64 64) u128 128),Z966⟩,⟨(R u106 Z1755 106),(R Z4991 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,Z5807,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z186 1),Z3680,(R Z7053 u74 74),(R u1 Z186 1)⟩,⟨Z1116,(R Z4638 u109 109),Z1116,Z1116⟩,⟨(R u110 Z1955 110),Z5137,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2753,(R Z6130 u74 74),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z392 1),Z3868,Z7196,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,(R (R (R Z5440 u32 32) u91 91) u96 96),Z2081,Z2081⟩,⟨(R u57 Z2914 57),Z6422,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4122,Z7365,(R Z678 u46 46)⟩,⟨Z1481,(R Z4891 u78 78),Z1481,Z1481⟩,⟨(R Z2321 u47 47),(R (R Z5606 u32 32) u96 96),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6736 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z6911,Z35⟩,⟨(R u68 Z1002 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R (R Z7651 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1815,(R Z5011 u79 79),Z1815,Z1815⟩,⟨Z2684,Z5856,Z2684,Z2684⟩⟩,⟨⟨Z251,Z3729,(R Z7077 u74 74),Z251⟩,⟨Z1132,Z4694,Z1132,Z1132⟩,⟨(R Z2001 u47 47),(R (R Z5238 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2785 117),Z6226,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z515,Z3950,Z7238,Z515⟩,⟨Z1310,(R Z4825 u78 78),Z1310,Z1310⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z5504 u91 91),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 Z2940 121),Z6506,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z759,Z4182,(R (R Z7422 u64 64) u128 128),Z759⟩,⟨Z1510,(R Z4919 u79 79),Z1510,Z1510⟩,⟨Z2472,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2472,Z2472⟩,⟨(R (R Z3232 u47 47) u64 64),Z6769,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3569,Z6936,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z4467 u32 32) u96 96),(R (R Z7732 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),(R Z5043 u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2710,Z5974,Z2710,Z2710⟩⟩,⟨⟨Z310,Z3776,(R Z7123 u74 74),Z310⟩,⟨Z1165,(R (R Z4740 u78 78) u79 79),Z1165,Z1165⟩,⟨(R u111 Z2023 111),Z5333,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2822 53),(R (R Z6290 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4002 u78 78),(R (R Z7292 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1363,(R Z4843 u78 78),Z1363,Z1363⟩,⟨Z2230,Z5540,Z2230,Z2230⟩,⟨(R u57 Z3003 57),(R (R Z6598 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4246,Z7453,(R u1 Z814 1)⟩,⟨Z1565,(R Z4943 u79 79),Z1565,Z1565⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5647 u32 32) u96 96),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,(R (R Z6792 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3632,(R (R Z7000 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1090,Z4530,(R (R Z7822 u64 64) u128 128),Z1090⟩,⟨(R u117 Z1900 117),Z5087,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,Z7173,(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),(R Z4759 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2055,Z5405,Z2055,Z2055⟩,⟨(R Z2881 u64 64),Z6358,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4039 u78 78),(R (R Z7331 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1444 u91 91),(R Z4873 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2270 106),Z5584,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3068,(R (R Z6686 u64 64) u128 128),Z3068,Z3068⟩⟩,⟨⟨Z899,(R (R (R Z4318 u32 32) u91 91) u96 96),Z7490,Z899⟩,⟨(R u1 Z1663 1),(R Z4972 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),Z5687,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3390,Z6839,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,(R Z6892 u74 74),(R u65 Z21 65)⟩,⟨Z970,Z4386,Z7580,Z970⟩,⟨Z1782,(R Z4997 u79 79),Z1782,Z1782⟩,⟨Z2667,(R Z5819 u109 109),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3686,(R Z7059 u74 74),(R u65 Z208 65)⟩,⟨Z1120,Z4654,Z1120,Z1120⟩,⟨Z1962,Z5192,Z1962,Z1962⟩,⟨(R u53 Z2757 53),(R Z6150 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,Z7202,(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2099 57),(R Z5453 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z710,(R (R Z4137 u32 32) u96 96),Z7386,Z710⟩,⟨Z1490,(R Z4896 u78 78),Z1490,Z1490⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R (R Z5619 u32 32) u96 96),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6740 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,Z6920,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4447 u32 32) u96 96),(R (R Z7677 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R Z5026 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z5861,Z2694,Z2694⟩⟩,⟨⟨Z270,Z3735,(R Z7086 u74 74),Z270⟩,⟨Z1146,Z4702,Z1146,Z1146⟩,⟨(R u111 Z2005 111),(R (R Z5242 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2789 117),Z6238,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z3980 u78 78),Z7248,(R (R Z544 u79 79) u91 91)⟩,⟨Z1319,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z1319,Z1319⟩,⟨Z2198,(R (R Z5512 u32 32) u96 96),Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R (R Z6529 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z771,(R Z4196 u91 91),(R (R Z7433 u64 64) u128 128),Z771⟩,⟨Z1520,(R Z4925 u79 79),Z1520,Z1520⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5635 u32 32) u96 96),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3237 u47 47),Z6777,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3579,Z6941,(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z4482 u109 109),(R (R Z7758 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),(R Z5049 u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,Z5986,Z2716,Z2716⟩⟩,⟨⟨(R Z329 u79 79),Z3786,(R (R (R Z7136 u64 64) u74 74) u128 128),(R Z329 u79 79)⟩,⟨Z1176,(R (R Z4745 u78 78) u79 79),Z1176,Z1176⟩,⟨Z2032,(R (R (R Z5344 u32 32) u96 96) u109 109),Z2032,Z2032⟩,⟨(R u117 Z2836 117),Z6302,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4016 u78 78),Z7297,(R u68 Z589 68)⟩,⟨Z1394,(R Z4847 u78 78),Z1394,Z1394⟩,⟨Z2235,Z5557,Z2235,Z2235⟩,⟨(R u57 Z3013 57),(R (R Z6628 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4264 u32 32) u96 96),(R (R Z7460 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1569,(R Z4951 u79 79),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5651 u32 32) u96 96),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,Z6806,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3639,Z7025,(R u68 Z167 68)⟩,⟨Z1100,Z4546,Z1100,Z1100⟩,⟨(R u117 Z1913 117),(R (R Z5116 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z6078,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3830,Z7178,(R u68 Z365 68)⟩,⟨Z1215,(R Z4765 u78 78),Z1215,Z1215⟩,⟨Z2062,(R Z5420 u91 91),Z2062,Z2062⟩,⟨Z2892,Z6374,Z2892,Z2892⟩⟩,⟨⟨Z654,(R Z4043 u78 78),Z7343,Z654⟩,⟨Z1449,(R (R Z4878 u78 78) u109 109),Z1449,Z1449⟩,⟨Z2276,(R (R Z5591 u32 32) u96 96),Z2276,Z2276⟩,⟨(R Z3075 u64 64),Z6714,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z913,(R Z4328 u91 91),(R (R Z7500 u64 64) u128 128),Z913⟩,⟨(R u65 Z1700 65),(R Z4978 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5698,Z2613,Z2613⟩,⟨Z3417,Z6848,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R (R Z6868 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z924,(R Z4346 u91 91),Z7525,Z924⟩,⟨Z1724,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1724,Z1724⟩,⟨Z2645,Z5737,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z172 68),Z3647,(R Z7038 u74 74),(R u68 Z172 68)⟩,⟨Z1105,Z4606,Z1105,Z1105⟩,⟨Z1937,(R (R Z5122 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2745 117),(R Z6102 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,(R (R Z7187 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1230 u96 96),(R (R Z4784 u78 78) u91 91),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2072,(R (R (R Z5432 u32 32) u91 91) u96 96),Z2072,Z2072⟩,⟨Z2904,(R (R Z6400 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z663,(R (R (R Z4072 u32 32) u79 79) u96 96),Z7354,Z663⟩,⟨Z1472,(R Z4883 u78 78),Z1472,Z1472⟩,⟨(R u106 Z2284 106),(R (R Z5597 u32 32) u96 96),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3098,Z6720,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,Z6904,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z4410,(R (R Z7596 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1796,(R Z5003 u79 79),Z1796,Z1796⟩,⟨Z2673,Z5838,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z219 65),Z3718,(R Z7069 u74 74),(R u65 Z219 65)⟩,⟨Z1125,Z4678,Z1125,Z1125⟩,⟨(R u110 Z1968 110),(R Z5210 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2762 53),Z6174,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z452,Z3881,Z7218,Z452⟩,⟨(R u121 Z1280 121),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5481 u91 91) u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2928 57),Z6470,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z719,Z4154,Z7401,Z719⟩,⟨Z1499,(R Z4903 u78 78),Z1499,Z1499⟩,⟨(R u111 (R Z2448 u109 109) 111),(R (R Z5624 u32 32) u96 96),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨(R Z3180 u64 64),Z6749,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,Z6925,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,(R (R Z4458 u32 32) u96 96),(R (R Z7696 u64 64) u128 128),Z1023⟩,⟨(R u4 Z1833 4),(R (R Z5032 u79 79) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2701,Z5867,Z2701,Z2701⟩⟩,⟨⟨Z281,Z3756,(R Z7098 u74 74),Z281⟩,⟨Z1156,Z4730,Z1156,Z1156⟩,⟨(R u111 Z2011 111),(R Z5289 u109 109),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2809 53),Z6254,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3992 u78 78) u91 91),Z7266,(R u4 Z554 4)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u111 Z2220 111),(R (R Z5517 u32 32) u96 96),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2951 57),Z6550,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4210,Z7439,(R Z784 u32 32)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4935 u79 79),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),(R (R Z5640 u32 32) u96 96),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3317,Z6782,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3591,(R (R Z6970 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1070,Z4502,(R (R Z7790 u64 64) u128 128),Z1070⟩,⟨Z1871,(R Z5055 u79 79),Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6010,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3797,(R Z7145 u74 74),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z4750 u78 78) u79 79),Z1181,Z1181⟩,⟨Z2042,(R (R Z5349 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u117 Z2847 117),Z6326,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z602,(R Z4025 u78 78),Z7302,Z602⟩,⟨Z1404,(R Z4855 u78 78),Z1404,Z1404⟩,⟨Z2259,Z5568,Z2259,Z2259⟩,⟨(R u121 Z3028 121),(R (R Z6652 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z877,Z4286,Z7469,Z877⟩,⟨Z1594,(R (R (R Z4958 u79 79) u91 91) u109 109),Z1594,Z1594⟩,⟨Z2582,Z5660,Z2582,Z2582⟩,⟨Z3376,Z6820,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z6884 u74 74),(R u1 Z12 1)⟩,⟨Z941,(R Z4362 u91 91),Z7555,Z941⟩,⟨Z1744,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1744,Z1744⟩,⟨Z2658,(R Z5793 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z176 1),Z3675,(R Z7047 u74 74),(R u1 Z176 1)⟩,⟨Z1113,(R Z4622 u109 109),Z1113,Z1113⟩,⟨(R Z1950 u46 46),(R (R Z5126 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),(R Z6118 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z384,Z3861,Z7193,Z384⟩,⟨(R Z1234 u96 96),(R Z4796 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2078,(R (R (R Z5437 u32 32) u91 91) u96 96),Z2078,Z2078⟩,⟨(R Z2909 u128 128),Z6414,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4095 u79 79),Z7362,(R Z675 u46 46)⟩,⟨Z1476,(R Z4887 u78 78),Z1476,Z1476⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5603 u32 32) u96 96),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3102 u122 122),(R Z6732 u74 74),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z6908,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z4426 u32 32) u96 96),(R (R Z7626 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1808,(R Z5008 u79 79),Z1808,Z1808⟩,⟨Z2679,Z5852,Z2679,Z2679⟩⟩,⟨⟨Z248,Z3725,(R Z7073 u74 74),Z248⟩,⟨Z1129,Z4686,Z1129,Z1129⟩,⟨Z1984,Z5233,Z1984,Z1984⟩,⟨(R u117 Z2782 117),Z6206,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3885,Z7229,(R Z466 u42 42)⟩,⟨Z1300,(R Z4819 u78 78),Z1300,Z1300⟩,⟨(R u106 Z2164 106),(R Z5493 u91 91),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2937 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4170,(R (R Z7410 u64 64) u128 128),(R Z729 u47 47)⟩,⟨Z1507,(R Z4912 u79 79),Z1507,Z1507⟩,⟨(R u111 (R Z2452 u79 79) 111),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u110 Z3204 110),Z6764,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,Z6933,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1033 53),(R (R Z4464 u32 32) u96 96),Z7721,(R u53 Z1033 53)⟩,⟨(R u4 Z1838 4),(R Z5038 u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2706,Z5962,Z2706,Z2706⟩⟩,⟨⟨Z302,Z3762,(R (R (R Z7117 u64 64) u74 74) u128 128),Z302⟩,⟨Z1161,(R (R Z4737 u78 78) u79 79),Z1161,Z1161⟩,⟨(R u111 Z2018 111),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u53 Z2819 53),Z6270,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7281,(R u4 Z561 4)⟩,⟨Z1347,(R Z4840 u78 78),Z1347,Z1347⟩,⟨Z2225,Z5530,Z2225,Z2225⟩,⟨(R u57 Z3000 57),(R (R Z6568 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4230,Z7447,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z4939 u32 32) u79 79) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2498,(R (R Z5644 u32 32) u96 96),Z2498,Z2498⟩,⟨Z3331,Z6787,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,Z6983,(R u68 Z160 68)⟩,⟨Z1082,Z4520,(R (R Z7807 u64 64) u128 128),Z1082⟩,⟨(R u53 Z1881 53),Z5064,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2731 53),(R Z6030 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R (R (R Z7162 u64 64) u74 74) u128 128),(R u4 Z345 4)⟩,⟨Z1192,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1192,Z1192⟩,⟨Z2050,Z5362,Z2050,Z2050⟩,⟨Z2869,(R (R Z6348 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4032 u78 78),(R (R Z7319 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z4868 u78 78) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2267,Z5574,Z2267,Z2267⟩,⟨(R Z3050 u91 91),(R (R Z6670 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z890,Z4302,(R (R Z7478 u64 64) u128 128),Z890⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z4968 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2602,Z5678,Z2602,Z2602⟩,⟨Z3385,Z6830,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R Z6889 u74 74),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),(R (R Z4372 u32 32) u96 96),(R (R Z7577 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1761,(R Z4993 u79 79),Z1761,Z1761⟩,⟨Z2663,Z5811,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3682,(R Z7056 u74 74),(R u65 Z202 65)⟩,⟨Z1117,(R Z4642 u109 109),Z1117,Z1117⟩,⟨Z1957,Z5139,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R Z6134 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,Z7197,(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R Z4801 u78 78) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2082,(R (R (R Z5441 u32 32) u91 91) u96 96),Z2082,Z2082⟩,⟨(R u57 Z2916 57),Z6425,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z706,Z4126,(R (R Z7369 u64 64) u128 128),Z706⟩,⟨Z1484,(R Z4892 u78 78),Z1484,Z1484⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z5607 u32 32) u96 96),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6737 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,(R (R Z6916 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4442 u32 32) u96 96),(R (R Z7659 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1816,(R (R Z5021 u79 79) u109 109),Z1816,Z1816⟩,⟨Z2690,Z5857,Z2690,Z2690⟩⟩,⟨⟨Z254,Z3730,(R Z7080 u74 74),Z254⟩,⟨Z1134,Z4696,Z1134,Z1134⟩,⟨(R Z2002 u47 47),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2786 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,Z3954,Z7239,Z517⟩,⟨Z1311,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1311,Z1311⟩,⟨Z2189,(R Z5506 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z6510,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z760,Z4186,Z7424,Z760⟩,⟨Z1517,(R Z4920 u79 79),Z1517,Z1517⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5632 u32 32) u96 96),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z6770,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3574,Z6937,(R u4 Z144 4)⟩,⟨(R u117 Z1056 117),(R (R Z4468 u32 32) u96 96),(R (R Z7740 u64 64) u128 128),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R Z5044 u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,Z5978,Z2713,Z2713⟩⟩,⟨⟨Z317,Z3778,(R (R (R Z7127 u64 64) u74 74) u128 128),Z317⟩,⟨Z1166,(R (R Z4742 u78 78) u79 79),Z1166,Z1166⟩,⟨Z2026,(R (R Z5340 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 Z2833 117),(R (R Z6292 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4006 u78 78),Z7294,(R u68 Z577 68)⟩,⟨Z1364,(R Z4844 u78 78),Z1364,Z1364⟩,⟨(R u111 Z2232 111),(R Z5551 u109 109),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3010 57),(R (R Z6600 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4254 u91 91),Z7455,(R u65 Z840 65)⟩,⟨Z1566,(R (R Z4944 u79 79) u109 109),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5648 u32 32) u96 96),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,Z6796,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,Z7004,(R u68 Z164 68)⟩,⟨Z1093,Z4538,(R (R Z7826 u64 64) u128 128),Z1093⟩,⟨(R u117 Z1903 117),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6054,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,Z7174,(R u4 Z352 4)⟩,⟨Z1209,(R (R Z4760 u78 78) u109 109),Z1209,Z1209⟩,⟨Z2056,Z5407,Z2056,Z2056⟩,⟨Z2882,Z6362,Z2882,Z2882⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4040 u78 78),Z7332,(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z4874 u78 78),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2271 106),(R (R Z5587 u32 32) u96 96),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3072,(R (R Z6688 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z901,(R (R (R Z4320 u32 32) u91 91) u96 96),Z7491,Z901⟩,⟨(R u65 Z1689 65),(R Z4975 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z5692,Z2609,Z2609⟩,⟨Z3412,Z6842,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R Z6895 u74 74),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4390 u109 109),Z7582,(R u4 Z973 4)⟩,⟨Z1787,(R Z4998 u79 79),Z1787,Z1787⟩,⟨Z2668,(R Z5821 u109 109),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3689,(R Z7061 u74 74),(R u65 Z212 65)⟩,⟨Z1121,Z4658,Z1121,Z1121⟩,⟨(R u110 Z1964 110),(R Z5193 u91 91),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2758 53),(R Z6162 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,Z7204,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),(R (R Z4809 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z5462 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R (R Z6446 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z711,(R (R Z4138 u32 32) u96 96),(R (R Z7387 u64 64) u128 128),Z711⟩,⟨Z1495,(R Z4898 u78 78),Z1495,Z1495⟩,⟨(R u111 Z2432 111),(R (R Z5620 u32 32) u96 96),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6742 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3539,Z6921,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4448 u32 32) u96 96),(R (R Z7681 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R Z5027 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,Z5862,Z2696,Z2696⟩⟩,⟨⟨(R Z275 u78 78),Z3737,(R Z7087 u74 74),(R Z275 u78 78)⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z2007,(R (R Z5243 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2805,Z6242,Z2805,Z2805⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z3982 u78 78),(R (R Z7256 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1325,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1325,Z1325⟩,⟨(R Z2210 u47 47),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z6530 u64 64) u128 128),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z773,Z4198,Z7434,Z773⟩,⟨Z1531,(R Z4928 u79 79),Z1531,Z1531⟩,⟨(R u111 (R u110 Z2481 110) 111),(R (R Z5636 u32 32) u96 96),(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨(R u111 Z3254 111),(R (R Z6778 u64 64) u128 128),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3583,(R (R Z6945 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),Z4489,(R (R Z7762 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u68 Z1862 68),(R Z5050 u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2717,Z5990,Z2717,Z2717⟩⟩,⟨⟨Z330,Z3787,(R Z7137 u74 74),Z330⟩,⟨Z1177,(R (R Z4746 u78 78) u79 79),Z1177,Z1177⟩,⟨Z2033,(R (R Z5345 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z6306,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4018 u78 78) u109 109),Z7298,(R u68 Z590 68)⟩,⟨Z1396,(R Z4848 u78 78),Z1396,Z1396⟩,⟨Z2239,(R Z5559 u109 109),Z2239,Z2239⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4266,Z7462,(R u65 Z851 65)⟩,⟨Z1570,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1570,Z1570⟩,⟨Z2560,(R (R Z5652 u32 32) u96 96),Z2560,Z2560⟩,⟨Z3357,Z6809,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R (R Z7026 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1101,(R Z4590 u109 109),Z1101,Z1101⟩,⟨(R Z1919 u109 109),(R (R Z5118 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2741 117),Z6082,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,Z7179,(R u68 Z366 68)⟩,⟨Z1218,(R Z4766 u78 78),Z1218,Z1218⟩,⟨Z2064,(R (R Z5423 u91 91) u109 109),Z2064,Z2064⟩,⟨Z2895,Z6378,Z2895,Z2895⟩⟩,⟨⟨Z655,(R Z4044 u78 78),Z7344,Z655⟩,⟨Z1450,(R (R Z4879 u78 78) u109 109),Z1450,Z1450⟩,⟨Z2278,(R (R Z5593 u32 32) u96 96),Z2278,Z2278⟩,⟨Z3076,Z6715,Z3076,Z3076⟩⟩,⟨⟨Z914,(R Z4334 u91 91),Z7503,Z914⟩,⟨(R u65 Z1703 65),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z5699,Z2623,Z2623⟩,⟨Z3418,Z6850,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R (R Z6873 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z935,(R Z4350 u91 91),(R (R Z7530 u64 64) u128 128),Z935⟩,⟨(R Z1734 u42 42),(R (R (R Z4985 u32 32) u79 79) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,Z5738,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7042 u74 74),(R u68 Z173 68)⟩,⟨Z1107,Z4608,Z1107,Z1107⟩,⟨(R Z1945 u46 46),(R (R Z5123 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2747 117),(R Z6106 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,Z7190,(R u68 Z377 68)⟩,⟨Z1231,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1231,Z1231⟩,⟨Z2073,(R (R (R Z5434 u32 32) u91 91) u96 96),Z2073,Z2073⟩,⟨(R Z2906 u128 128),Z6402,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z664,(R Z4074 u79 79),Z7356,Z664⟩,⟨Z1473,(R Z4884 u78 78),Z1473,Z1473⟩,⟨Z2287,(R (R Z5599 u32 32) u96 96),Z2287,Z2287⟩,⟨(R (R Z3099 u122 122) u128 128),Z6722,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z6905,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z4414,Z7597,(R u4 Z984 4)⟩,⟨Z1799,(R (R Z5004 u79 79) u109 109),Z1799,Z1799⟩,⟨Z2675,Z5842,Z2675,Z2675⟩⟩,⟨⟨Z225,Z3719,(R Z7070 u74 74),Z225⟩,⟨Z1126,Z4680,Z1126,Z1126⟩,⟨(R u110 Z1970 110),(R Z5219 u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2763 53),Z6178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z461,Z3882,Z7220,Z461⟩,⟨(R Z1282 u91 91),(R Z4815 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2123 121),(R (R Z5485 u91 91) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2929 57),Z6474,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z722,(R Z4158 u109 109),Z7402,Z722⟩,⟨Z1500,(R Z4904 u79 79),Z1500,Z1500⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6751,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3547,Z6926,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4459 u32 32) u96 96),(R (R Z7704 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨(R u4 Z1834 4),(R (R Z5033 u79 79) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2703,Z5915,Z2703,Z2703⟩⟩,⟨⟨Z290,Z3758,(R (R (R Z7106 u64 64) u74 74) u128 128),Z290⟩,⟨Z1157,(R (R Z4733 u78 78) u79 79),Z1157,Z1157⟩,⟨(R u111 Z2012 111),Z5303,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2810 53),Z6260,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3994 u78 78),(R (R Z7271 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u111 Z2221 111),(R (R Z5518 u32 32) u96 96),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2953 57),Z6562,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4218,Z7442,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R Z1548 u96 96),(R Z4936 u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u110 Z2491 110),(R (R Z5641 u32 32) u96 96),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3319,Z6783,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3593,Z6973,(R u4 Z157 4)⟩,⟨Z1076,Z4506,(R (R Z7796 u64 64) u128 128),Z1076⟩,⟨(R u53 Z1874 53),(R Z5056 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z6022,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R (R (R Z7151 u64 64) u74 74) u128 128),(R u4 Z339 4)⟩,⟨Z1182,(R Z4752 u78 78),Z1182,Z1182⟩,⟨Z2044,(R (R Z5350 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u117 Z2848 117),Z6330,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z603,(R Z4026 u78 78),(R (R Z7306 u64 64) u128 128),Z603⟩,⟨(R Z1420 u32 32),(R Z4856 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z5570,Z2261,Z2261⟩,⟨(R u121 Z3036 121),Z6654,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z882,Z4290,(R (R Z7473 u64 64) u128 128),Z882⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z4959 u79 79) u91 91),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2585,Z5662,Z2585,Z2585⟩,⟨Z3380,Z6823,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3458,(R Z6885 u74 74),(R u1 Z13 1)⟩,⟨Z950,(R Z4368 u91 91),(R (R Z7556 u64 64) u128 128),Z950⟩,⟨(R u106 Z1746 106),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2659,Z5800,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z180 1),Z3677,(R Z7048 u74 74),(R u1 Z180 1)⟩,⟨Z1114,(R Z4626 u109 109),Z1114,Z1114⟩,⟨(R u110 Z1952 110),Z5134,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2751 117),(R Z6122 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z387,Z3862,Z7194,Z387⟩,⟨Z1235,(R Z4798 u78 78),Z1235,Z1235⟩,⟨Z2079,(R (R (R Z5438 u32 32) u91 91) u96 96),Z2079,Z2079⟩,⟨(R Z2910 u128 128),Z6416,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4102 u79 79),Z7363,(R Z676 u46 46)⟩,⟨Z1478,(R Z4889 u78 78),Z1478,Z1478⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z5604 u32 32) u96 96),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z6733 u74 74),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,Z6909,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z4434 u32 32) u96 96),(R (R Z7632 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1813,(R Z5009 u79 79),Z1813,Z1813⟩,⟨Z2681,Z5854,Z2681,Z2681⟩⟩,⟨⟨Z249,Z3726,(R Z7074 u74 74),Z249⟩,⟨Z1130,Z4690,Z1130,Z1130⟩,⟨(R Z1998 u47 47),(R (R Z5235 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2783 117),Z6210,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z512,Z3886,Z7232,Z512⟩,⟨Z1302,(R Z4823 u78 78),Z1302,Z1302⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5500 u91 91),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z2938 121),Z6494,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z731 u47 47),Z4174,Z7411,(R Z731 u47 47)⟩,⟨Z1508,(R Z4917 u79 79),Z1508,Z1508⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨(R (R Z3206 u122 122) u128 128),Z6767,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3566,Z6934,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4465 u32 32) u96 96),(R (R Z7722 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R Z5041 u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z5966,Z2707,Z2707⟩⟩,⟨⟨Z303,Z3763,(R Z7118 u74 74),Z303⟩,⟨Z1162,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z1162,Z1162⟩,⟨(R u111 Z2020 111),(R Z5322 u91 91),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2820 53),Z6274,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R (R Z7282 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z4841 u78 78) u109 109),Z1349,Z1349⟩,⟨(R u111 Z2226 111),(R Z5534 u109 109),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3001 57),Z6578,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4238,Z7448,(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R Z4940 u79 79),Z1553,Z1553⟩,⟨Z2507,(R (R Z5645 u32 32) u96 96),Z2507,Z2507⟩,⟨Z3337,Z6788,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3613,(R (R Z6991 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1087,Z4526,(R (R Z7817 u64 64) u128 128),Z1087⟩,⟨(R u53 Z1885 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6034,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R (R (R Z7166 u64 64) u74 74) u128 128),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z4756 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,Z5384,Z2052,Z2052⟩,⟨Z2878,Z6350,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4034 u78 78),Z7321,(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z4870 u78 78),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2268 u42 42),Z5575,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3052,(R (R Z6672 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z895,Z4303,(R (R Z7482 u64 64) u128 128),Z895⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z4970 u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2605,Z5679,Z2605,Z2605⟩,⟨Z3386,Z6834,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3469,(R Z6890 u74 74),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),Z4374,Z7578,(R Z968 u91 91)⟩,⟨Z1765,(R (R Z4994 u79 79) u109 109),Z1765,Z1765⟩,⟨Z2665,Z5814,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3683,(R Z7057 u74 74),(R u65 Z206 65)⟩,⟨Z1118,Z4649,Z1118,Z1118⟩,⟨(R u110 Z1959 110),Z5163,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2755 53),(R Z6142 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,Z7200,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z4802 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R (R (R Z5442 u32 32) u91 91) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6426,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z707,(R Z4130 u91 91),(R (R Z7376 u64 64) u128 128),Z707⟩,⟨Z1485,(R Z4894 u78 78),Z1485,Z1485⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6738 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,Z6917,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4445 u32 32) u96 96),(R (R Z7666 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1817,(R Z5024 u79 79),Z1817,Z1817⟩,⟨Z2692,Z5859,Z2692,Z2692⟩⟩,⟨⟨Z258,Z3732,(R (R (R Z7081 u64 64) u74 74) u128 128),Z258⟩,⟨Z1135,Z4697,Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R (R Z5240 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2787 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z3976 u78 78) u79 79),Z7242,(R (R Z540 u79 79) u91 91)⟩,⟨Z1315,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1315,Z1315⟩,⟨Z2191,(R (R Z5509 u32 32) u96 96),Z2191,Z2191⟩,⟨(R u121 Z2942 121),Z6514,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z762,Z4190,Z7425,Z762⟩,⟨Z1518,(R Z4921 u79 79),Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5633 u32 32) u96 96),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6773,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,Z6938,(R u4 Z145 4)⟩,⟨(R u117 Z1058 117),Z4470,(R (R Z7747 u64 64) u128 128),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R Z5045 u79 79),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,Z5981,Z2714,Z2714⟩⟩,⟨⟨Z323,Z3780,(R Z7128 u74 74),Z323⟩,⟨Z1169,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1169,Z1169⟩,⟨Z2030,(R (R Z5341 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u117 Z2834 117),Z6294,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4008 u78 78),Z7295,(R u68 Z580 68)⟩,⟨Z1365,(R Z4845 u78 78),Z1365,Z1365⟩,⟨(R u111 Z2233 111),Z5552,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3011 57),Z6602,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4261 u32 32) u96 96),Z7456,(R u65 Z843 65)⟩,⟨Z1567,(R Z4946 u79 79),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5649 u32 32) u96 96),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,Z6797,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3635,(R (R Z7008 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1097,Z4540,(R (R Z7832 u64 64) u128 128),Z1097⟩,⟨(R u117 Z1907 117),(R (R Z5102 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6074,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,Z7176,(R u4 Z353 4)⟩,⟨Z1211,(R Z4763 u78 78),Z1211,Z1211⟩,⟨Z2059,Z5417,Z2059,Z2059⟩,⟨(R Z2883 u64 64),Z6366,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4041 u78 78),Z7334,(R (R Z651 u79 79) u109 109)⟩,⟨(R Z1446 u96 96),(R Z4875 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2272 106),(R (R Z5589 u32 32) u96 96),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3073 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z908,(R Z4322 u91 91),Z7492,Z908⟩,⟨(R u65 Z1692 65),(R Z4976 u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u122 122),Z5693,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3413,Z6843,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R (R (R Z6900 u64 64) u74 74) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),Z4394,Z7586,(R u4 Z976 4)⟩,⟨Z1788,(R Z4999 u79 79),Z1788,Z1788⟩,⟨Z2670,(R Z5823 u109 109),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z213 65),Z3690,(R Z7062 u74 74),(R u65 Z213 65)⟩,⟨Z1122,Z4666,Z1122,Z1122⟩,⟨(R u110 Z1965 110),(R (R Z5195 u32 32) u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2759 53),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3878,Z7208,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),(R (R Z4810 u78 78) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R (R Z5473 u91 91) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R (R Z6448 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z713,(R (R Z4140 u32 32) u96 96),(R (R Z7391 u64 64) u128 128),Z713⟩,⟨Z1496,(R Z4899 u78 78),Z1496,Z1496⟩,⟨(R u111 Z2433 111),(R (R Z5621 u32 32) u96 96),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6746 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3540,Z6922,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z4450 u32 32) u96 96),(R (R Z7687 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5028 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,Z5863,Z2697,Z2697⟩⟩,⟨⟨(R Z276 u78 78),Z3738,(R Z7089 u74 74),(R Z276 u78 78)⟩,⟨Z1153,Z4708,Z1153,Z1153⟩,⟨(R u111 Z2008 111),(R (R Z5244 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2806,Z6245,Z2806,Z2806⟩⟩,⟨⟨Z546,(R Z3986 u78 78),Z7259,Z546⟩,⟨(R Z1336 u122 122),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2212 u47 47),(R (R Z5514 u32 32) u96 96),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2947 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4202 u32 32) u96 96),Z7435,(R Z779 u32 32)⟩,⟨Z1533,(R (R Z4929 u79 79) u109 109),Z1533,Z1533⟩,⟨(R u111 (R u110 Z2482 110) 111),(R (R Z5637 u32 32) u96 96),(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨(R u111 Z3256 111),Z6779,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3585,(R (R Z6958 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),Z4490,(R (R Z7768 u64 64) u128 128),(R u117 Z1065 117)⟩,⟨(R u68 Z1863 68),(R Z5052 u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,Z5994,Z2718,Z2718⟩⟩,⟨⟨(R Z332 u79 79),Z3789,(R Z7139 u74 74),(R Z332 u79 79)⟩,⟨Z1178,(R (R Z4747 u78 78) u79 79),Z1178,Z1178⟩,⟨Z2034,(R (R Z5346 u32 32) u96 96),Z2034,Z2034⟩,⟨(R u117 Z2844 117),Z6310,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4019 u78 78) u109 109),Z7299,(R u68 Z592 68)⟩,⟨Z1397,(R Z4850 u78 78),Z1397,Z1397⟩,⟨Z2242,(R Z5562 u109 109),Z2242,Z2242⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z859,Z4270,Z7466,Z859⟩,⟨Z1571,(R (R Z4954 u79 79) u91 91),Z1571,Z1571⟩,⟨Z2574,Z5654,Z2574,Z2574⟩,⟨Z3359,(R (R Z6817 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3642,(R (R Z7030 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1102,Z4594,Z1102,Z1102⟩,⟨Z1924,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1924,Z1924⟩,⟨(R u117 Z2742 117),Z6094,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3837,Z7180,(R u68 Z367 68)⟩,⟨Z1221,(R Z4767 u78 78),Z1221,Z1221⟩,⟨Z2066,(R Z5424 u91 91),Z2066,Z2066⟩,⟨Z2897,Z6382,Z2897,Z2897⟩⟩,⟨⟨Z657,(R (R (R Z4069 u32 32) u79 79) u96 96),Z7347,Z657⟩,⟨Z1469,(R (R Z4880 u78 78) u109 109),Z1469,Z1469⟩,⟨(R u106 Z2279 106),(R (R Z5594 u32 32) u96 96),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3086,Z6716,Z3086,Z3086⟩⟩,⟨⟨Z915,(R (R Z4338 u91 91) u109 109),(R (R Z7511 u64 64) u128 128),Z915⟩,⟨Z1706,(R (R (R Z4980 u32 32) u79 79) u96 96),Z1706,Z1706⟩,⟨Z2634,Z5707,Z2634,Z2634⟩,⟨Z3420,Z6854,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R (R Z6877 u64 64) u128 128),(R u1 Z9 1)⟩,⟨Z938,(R Z4354 u91 91),(R (R Z7538 u64 64) u128 128),Z938⟩,⟨(R Z1736 u42 42),(R (R (R Z4986 u32 32) u79 79) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,Z5740,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z174 68),Z3671,(R Z7044 u74 74),(R u68 Z174 68)⟩,⟨Z1108,Z4610,Z1108,Z1108⟩,⟨(R Z1948 u46 46),(R (R Z5124 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6110 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,Z7191,(R u68 Z378 68)⟩,⟨(R Z1232 u96 96),(R Z4793 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2076,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z2076,Z2076⟩,⟨(R Z2907 u128 128),Z6406,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z666,(R Z4086 u79 79),Z7357,Z666⟩,⟨Z1474,(R Z4885 u78 78),Z1474,Z1474⟩,⟨Z2293,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2293,Z2293⟩,⟨(R (R Z3100 u122 122) u128 128),Z6725,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z6906,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z4421 u32 32) u96 96),(R (R Z7604 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1802,(R Z5005 u79 79),Z1802,Z1802⟩,⟨Z2677,Z5846,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3721,(R Z7071 u74 74),Z228⟩,⟨Z1127,Z4681,Z1127,Z1127⟩,⟨Z1973,(R (R Z5222 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2780 117),Z6185,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3883,(R (R Z7226 u64 64) u128 128),(R Z462 u42 42)⟩,⟨Z1288,(R Z4817 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z5490 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z6486,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z727 u47 47),Z4162,Z7403,(R Z727 u47 47)⟩,⟨Z1505,(R Z4905 u79 79),Z1505,Z1505⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6757,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,Z6927,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4461 u32 32) u96 96),(R (R Z7711 u64 64) u128 128),(R u53 Z1030 53)⟩,⟨(R u4 Z1836 4),(R (R Z5034 u79 79) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2704,Z5954,Z2704,Z2704⟩⟩,⟨⟨Z291,Z3759,(R Z7107 u74 74),Z291⟩,⟨Z1158,(R (R Z4735 u78 78) u79 79),Z1158,Z1158⟩,⟨Z2013,Z5309,Z2013,Z2013⟩,⟨(R u53 Z2817 53),Z6266,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3996 u78 78),Z7272,(R u4 Z557 4)⟩,⟨Z1343,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1343,Z1343⟩,⟨(R u111 Z2222 111),(R (R Z5519 u32 32) u96 96),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2955 57),Z6564,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4222 u109 109),(R (R Z7443 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z4937 u79 79) u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u110 Z2493 110),(R (R Z5642 u32 32) u96 96),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3321,Z6784,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3594,Z6976,(R u4 Z158 4)⟩,⟨Z1078,Z4510,Z7801,Z1078⟩,⟨(R u53 Z1877 53),Z5057,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2728 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R (R (R Z7157 u64 64) u74 74) u128 128),(R u4 Z340 4)⟩,⟨Z1186,(R (R Z4753 u78 78) u91 91),Z1186,Z1186⟩,⟨Z2046,(R (R Z5351 u32 32) u96 96),Z2046,Z2046⟩,⟨Z2859,Z6342,Z2859,Z2859⟩⟩,⟨⟨Z609,(R Z4027 u78 78),Z7311,Z609⟩,⟨Z1435,(R Z4857 u78 78),Z1435,Z1435⟩,⟨(R Z2264 u42 42),Z5571,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3037 121),Z6666,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z885,Z4294,Z7474,Z885⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z4963 u79 79) u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2598,Z5676,Z2598,Z2598⟩,⟨Z3382,(R (R Z6828 u64 64) u128 128),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3460,(R Z6886 u74 74),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R (R Z4369 u32 32) u96 96),(R (R Z7560 u64 64) u128 128),(R Z964 u91 91)⟩,⟨(R u106 Z1752 106),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,Z5802,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z181 1),Z3679,(R (R (R Z7052 u64 64) u74 74) u128 128),(R u1 Z181 1)⟩,⟨Z1115,(R Z4634 u109 109),Z1115,Z1115⟩,⟨Z1954,Z5135,Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R Z6126 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,Z7195,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z4799 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2080,(R (R (R Z5439 u32 32) u91 91) u96 96),Z2080,Z2080⟩,⟨(R Z2911 u128 128),Z6418,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4114 u79 79),Z7364,(R Z677 u46 46)⟩,⟨Z1479,(R Z4890 u78 78),Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R (R Z5605 u32 32) u96 96),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3105,(R Z6734 u74 74),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z6910,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R (R Z7642 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1814,(R Z5010 u79 79),Z1814,Z1814⟩,⟨Z2683,Z5855,Z2683,Z2683⟩⟩,⟨⟨Z250,Z3727,(R Z7076 u74 74),Z250⟩,⟨Z1131,Z4692,Z1131,Z1131⟩,⟨Z2000,(R (R Z5236 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2784 117),Z6214,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z514,Z3911,(R (R Z7237 u64 64) u128 128),Z514⟩,⟨Z1305,(R Z4824 u78 78),Z1305,Z1305⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z5501 u91 91),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z2939 121),Z6498,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z758,Z4178,Z7412,Z758⟩,⟨Z1509,(R Z4918 u79 79),Z1509,Z1509⟩,⟨Z2454,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2454,Z2454⟩,⟨Z3211,Z6768,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3568,Z6935,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z4466 u32 32) u96 96),(R (R Z7726 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),(R Z5042 u79 79),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,Z5970,Z2709,Z2709⟩⟩,⟨⟨Z304,Z3775,(R Z7122 u74 74),Z304⟩,⟨Z1163,(R (R Z4739 u78 78) u79 79),Z1163,Z1163⟩,⟨(R u111 Z2021 111),(R (R Z5327 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2821 53),Z6286,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7286 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1358,(R Z4842 u78 78),Z1358,Z1358⟩,⟨(R u111 Z2228 111),Z5539,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3002 57),Z6594,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4242,(R (R Z7452 u64 64) u128 128),(R (R Z810 u78 78) u96 96)⟩,⟨Z1564,(R Z4941 u79 79),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5646 u32 32) u96 96),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3339,Z6791,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z6992,(R u68 Z162 68)⟩,⟨Z1088,Z4529,Z7821,Z1088⟩,⟨(R u53 Z1891 53),Z5079,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2735 53),Z6038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3809,(R (R (R Z7172 u64 64) u74 74) u128 128),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),(R Z4757 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2053,Z5388,Z2053,Z2053⟩,⟨(R Z2880 u64 64),Z6354,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4038 u78 78),Z7323,(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z4872 u78 78),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 Z2269 106),Z5583,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3066,Z6682,Z3066,Z3066⟩⟩,⟨⟨Z897,(R Z4314 u91 91),(R (R Z7488 u64 64) u128 128),Z897⟩,⟨Z1659,(R (R Z4971 u79 79) u109 109),Z1659,Z1659⟩,⟨(R Z2607 u122 122),(R Z5684 u109 109),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3388,(R (R Z6838 u64 64) u128 128),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R Z6891 u74 74),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),Z4378,Z7579,(R Z969 u91 91)⟩,⟨Z1777,(R Z4995 u79 79),Z1777,Z1777⟩,⟨Z2666,(R Z5817 u109 109),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3684,(R Z7058 u74 74),(R u65 Z207 65)⟩,⟨Z1119,Z4650,Z1119,Z1119⟩,⟨(R u110 Z1961 110),(R Z5169 u109 109),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2756 53),(R Z6146 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,(R (R Z7201 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R (R Z4804 u78 78) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2095 57),(R Z5445 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z6430,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z708,Z4134,(R (R Z7382 u64 64) u128 128),Z708⟩,⟨Z1487,(R Z4895 u78 78),Z1487,Z1487⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z5618 u32 32) u96 96),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6739 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,Z6919,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4446 u32 32) u96 96),(R (R Z7672 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1818,(R Z5025 u79 79),Z1818,Z1818⟩,⟨Z2693,Z5860,Z2693,Z2693⟩⟩,⟨⟨Z264,Z3733,(R Z7084 u74 74),Z264⟩,⟨Z1137,Z4698,Z1137,Z1137⟩,⟨Z2004,(R (R Z5241 u32 32) u96 96),Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z6234,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3978 u78 78),(R (R Z7247 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1316,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1316,Z1316⟩,⟨Z2197,(R (R Z5510 u32 32) u96 96),Z2197,Z2197⟩,⟨(R u121 Z2943 121),Z6526,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z767,(R Z4194 u91 91),Z7428,Z767⟩,⟨Z1519,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1519,Z1519⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z5634 u32 32) u96 96),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6774,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3577,Z6940,(R u4 Z146 4)⟩,⟨(R u117 Z1059 117),Z4478,(R (R Z7753 u64 64) u128 128),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z5048 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2715,Z5982,Z2715,Z2715⟩⟩,⟨⟨(R Z328 u79 79),Z3784,(R Z7131 u74 74),(R Z328 u79 79)⟩,⟨Z1172,(R (R Z4744 u78 78) u79 79),Z1172,Z1172⟩,⟨Z2031,(R (R Z5343 u32 32) u96 96),Z2031,Z2031⟩,⟨(R u117 Z2835 117),Z6298,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4014 u78 78),Z7296,(R u68 Z581 68)⟩,⟨Z1367,(R Z4846 u78 78),Z1367,Z1367⟩,⟨(R u111 Z2234 111),Z5555,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3012 57),(R (R Z6626 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4262 u32 32) u96 96),Z7459,(R u65 Z845 65)⟩,⟨Z1568,(R Z4948 u79 79),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5650 u32 32) u96 96),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R (R Z6805 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3637,(R (R Z7021 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1098,Z4542,(R (R Z7842 u64 64) u128 128),Z1098⟩,⟨(R u117 Z1909 117),(R (R Z5115 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z6077,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3829,Z7177,(R u68 Z361 68)⟩,⟨Z1212,(R Z4764 u78 78),Z1212,Z1212⟩,⟨Z2060,(R (R (R Z5418 u32 32) u91 91) u96 96),Z2060,Z2060⟩,⟨Z2891,Z6370,Z2891,Z2891⟩⟩,⟨⟨Z653,(R Z4042 u78 78),(R (R Z7342 u64 64) u128 128),Z653⟩,⟨Z1447,(R (R Z4876 u78 78) u109 109),Z1447,Z1447⟩,⟨Z2274,(R (R (R Z5590 u32 32) u96 96) u109 109),Z2274,Z2274⟩,⟨(R Z3074 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z911,(R Z4326 u91 91),Z7495,Z911⟩,⟨(R u65 Z1698 65),(R Z4977 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u122 122),Z5697,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3415,(R (R Z6847 u64 64) u128 128),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z6901,(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z4398,(R (R Z7587 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z1789,(R Z5000 u79 79),Z1789,Z1789⟩,⟨Z2671,(R Z5826 u109 109),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R (R (R Z7067 u64 64) u74 74) u128 128),(R u65 Z214 65)⟩,⟨Z1123,Z4674,Z1123,Z1123⟩,⟨Z1966,Z5202,Z1966,Z1966⟩,⟨(R u53 Z2760 53),(R (R (R Z6168 u64 64) u74 74) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3879,Z7216,(R Z436 u74 74)⟩,⟨(R u121 Z1271 121),(R (R Z4811 u78 78) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5476 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2926 57),Z6450,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z716,Z4142,(R (R Z7397 u64 64) u128 128),Z716⟩,⟨Z1497,(R Z4901 u78 78),Z1497,Z1497⟩,⟨(R u111 Z2435 111),(R (R Z5622 u32 32) u96 96),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3158,(R (R (R Z6747 u64 64) u74 74) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3542,Z6923,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4452 u32 32) u96 96),Z7688,(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R (R Z5029 u79 79) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2698,Z5865,Z2698,Z2698⟩⟩,⟨⟨(R Z279 u78 78),Z3739,(R (R (R Z7094 u64 64) u74 74) u128 128),(R Z279 u78 78)⟩,⟨Z1154,Z4714,Z1154,Z1154⟩,⟨Z2009,(R (R Z5245 u32 32) u96 96),Z2009,Z2009⟩,⟨(R u53 Z2807 53),Z6246,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3988 u78 78),(R (R Z7264 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2215 u47 47),(R (R Z5515 u32 32) u96 96),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z6544,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z780,(R (R Z4204 u32 32) u96 96),Z7437,Z780⟩,⟨Z1535,(R Z4933 u79 79),Z1535,Z1535⟩,⟨(R u111 (R u110 Z2484 110) 111),(R (R Z5638 u32 32) u96 96),(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨(R u111 Z3257 111),Z6780,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3586,Z6964,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4494,(R (R Z7781 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R Z5053 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),Z6002,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3791,(R Z7143 u74 74),(R Z333 u79 79)⟩,⟨Z1179,(R (R Z4748 u78 78) u79 79),Z1179,Z1179⟩,⟨Z2036,(R (R Z5347 u32 32) u96 96),Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z6314,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4022 u78 78),Z7300,(R Z595 u74 74)⟩,⟨Z1398,(R (R Z4851 u78 78) u109 109),Z1398,Z1398⟩,⟨Z2247,(R Z5563 u109 109),Z2247,Z2247⟩,⟨(R u121 Z3026 121),Z6646,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z864,Z4278,(R (R Z7467 u64 64) u128 128),Z864⟩,⟨Z1572,(R (R Z4955 u79 79) u91 91),Z1572,Z1572⟩,⟨Z2576,Z5657,Z2576,Z2576⟩,⟨Z3373,Z6818,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3644,(R (R Z7036 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1103,Z4598,Z1103,Z1103⟩,⟨Z1925,(R (R Z5120 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u117 Z2743 117),(R (R Z6098 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3839,Z7181,(R u68 Z371 68)⟩,⟨Z1224,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1224,Z1224⟩,⟨Z2068,(R Z5428 u91 91),Z2068,Z2068⟩,⟨Z2898,Z6394,Z2898,Z2898⟩⟩,⟨⟨Z658,(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z7352 u64 64) u128 128),Z658⟩,⟨Z1470,(R (R Z4881 u78 78) u109 109),Z1470,Z1470⟩,⟨(R u106 Z2280 106),(R (R Z5595 u32 32) u96 96),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3087,Z6718,Z3087,Z3087⟩⟩,⟨⟨Z916,(R (R Z4340 u91 91) u109 109),Z7516,Z916⟩,⟨Z1712,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1712,Z1712⟩,⟨Z2635,(R Z5729 u109 109),Z2635,Z2635⟩,⟨Z3422,(R (R Z6855 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37034 ok37034)
