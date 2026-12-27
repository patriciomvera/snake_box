import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s37378 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227913) (lf 990879888347725836) (lf 90117)) (node (lf 7046832169) (lf 1035926879268028468) (lf 891816092124102704) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 9371729710346070769708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345474209) (lf 9371909871923351961676) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1646737) (lf 3522871) (lf 8117540248023215046670) (lf 1646737)) (node (lf 26941189316623) (lf 963883579015348302) (lf 8117540284307098763344) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 8264979110216524578862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080992019110461640) (lf 139646433460308) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1204243) (lf 3391845) (lf 855787293360242710) (lf 1204243)) (node (lf 103915996995733) (lf 131950321795184) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556881) (lf 1008905280631341108) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718383) (lf 936826794463068174) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241296397) (lf 113254932398087) (lf 1044936279357980728) (lf 6241296397)) (node (lf 103916332548268) (lf 102260219002910) (lf 103916332548268) (lf 103916332548268)) (node (lf 66526963769417) (lf 8322482230) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 1022425978875985968) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335431) (lf 3326229) (lf 1153035863212032012) (lf 1335431)) (node (lf 3959808043) (lf 117656670355510) (lf 1153049059767681072) (lf 3959808043)) (node (lf 127008023109831) (lf 918828890037256236) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 1144026463994871884) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11476885643) (lf 3178821) (lf 990879888884596756) (lf 11476885643)) (node (lf 105015105904807) (lf 125353386082388) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886822541) (lf 1026916379263664174) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 1026943868396666976) (lf 614443) (lf 614443))) (node (node (lf 5704458261) (lf 3375473) (lf 936836693758705690) (lf 5704458261)) (node (lf 31339772796951) (lf 139646433460231) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728707) (lf 1008908577555300406) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1022407285433204758) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123156108083344) (lf 9060712478) (lf 972885282389688388) (lf 123156108083344)) (node (lf 34638576148511) (lf 1144026463994478622) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 8855364999165921312826) (lf 1728667) (lf 1728667)) (node (lf 13872496543863466164312) (lf 140752723574840) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1351813) (lf 3178789) (lf 828750301896310798) (lf 1351813)) (node (lf 26941055131685) (lf 139647037456438) (lf 1153030368606601272) (lf 26941055131685)) (node (lf 7047159881) (lf 8412679162496524402732) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563847118798886) (lf 1080977168320561230) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 25840603766799) (lf 3457359) (lf 972880883537870868) (lf 25840603766799)) (node (lf 7583703087) (lf 1080981567373705302) (lf 7583703087) (lf 7583703087)) (node (lf 12322920480632667160590) (lf 9372026949020989390894) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194637) (lf 1144039658134405220) (lf 7584194637) (lf 7584194637))) (node (node (lf 83573018345606) (lf 3473785) (lf 1153030366593335322) (lf 83573018345606)) (node (lf 8120639541) (lf 95661135872030) (lf 8120639541) (lf 8120639541)) (node (lf 48934106488855) (lf 117653516222518) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 124806919094328) (lf 958547) (lf 958547))) (node (node (lf 99517413499043) (lf 1035922481221517356) (lf 7674593222366639472676) (lf 99517413499043)) (node (lf 4228325425) (lf 139646433132574) (lf 4228325425) (lf 4228325425)) (node (lf 1843415) (lf 8486511182484352008250) (lf 1843415) (lf 1843415)) (node (lf 14093884496544902529086) (lf 140752723689542) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598033) (lf 3522861) (lf 7010555459613533536270) (lf 598033)) (node (lf 130304812916909) (lf 1026932874152804428) (lf 140751985410136) (lf 130304812916909)) (node (lf 12175202411205714526218) (lf 9372026947921477763116) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1908841) (lf 123153356161108) (lf 1908841) (lf 1908841))) (node (node (lf 3288473615) (lf 3490135) (lf 747685509140365334) (lf 3288473615)) (node (lf 3959873587) (lf 1035953267681312868) (lf 3959873587) (lf 3959873587)) (node (lf 44535523155985) (lf 8855355988668131672116) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523751535) (lf 1022407284762116108) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 3473791) (lf 1044926383753330726) (lf 12416393365)) (node (lf 11585104749883086422042) (lf 98964368424990) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577650887) (lf 1080987063388209206) (lf 16577650887) (lf 16577650887)) (node (lf 1859763) (lf 1044959919126413348) (lf 1859763) (lf 1859763))) (node (node (lf 88859811120682653817520134) (lf 1026916381478387758) (lf 7231952430489609371686) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1144039658134208542) (lf 1613893) (lf 1613893)) (node (lf 193520556769360) (lf 927853681478058060) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249059040) (lf 6789068428839538032652) (lf 17249059040) (lf 17249059040))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 1153018271025725452) (lf 155659)) (node (lf 12416524455) (lf 98964972961844) (lf 1044938479454978096) (lf 12416524455)) (node (lf 1630279) (lf 94563637575724) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 8855464088253328293964) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7379454317793767374980) (lf 3440955) (lf 720658413683654676) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 1080977169192976462) (lf 1153049061915164752) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 7600977388355065577518) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080992019110232232) (lf 8486529212276024311894) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812127763) (lf 3359079) (lf 8117423158830949711894) (lf 1812127763)) (node (lf 134702859493557) (lf 1144046255673950320) (lf 134702859493557) (lf 134702859493557)) (node (lf 8855446076609906966728) (lf 1026919679140855860) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 1022399588717477908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 34636696870935) (lf 117656670355486) (lf 118759873577048) (lf 34636696870935)) (node (lf 1564735) (lf 1035930175722176542) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297449857048) (lf 918836584202731578) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147447) (lf 1044959919931719728) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 3277079) (lf 720657313769357326) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 131948911968261) (lf 990895284463304760) (lf 90067113590792198824411146)) (node (lf 8486466157489772093574) (lf 7896134299634698403884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644037) (lf 113258019848270) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 3020038157) (lf 3342661) (lf 7674638249566820237332) (lf 3020038157)) (node (lf 131404458745999) (lf 131950455947348) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 8265105211006091182126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941707) (lf 1080987063925211232) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 3482023) (lf 1153011674895384602) (lf 810731505810817156)) (node (lf 34638307581975) (lf 94561624227870) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734814781461) (lf 1144016568389681206) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419314385) (lf 1022421579084578838) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422871587) (lf 783720902222528556) (lf 972886381901316166) (lf 3422871587)) (node (lf 69823216705567) (lf 1026933971449659422) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555767885) (lf 1008908577555513402) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872496542763149099064) (lf 124809335242844) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 188423) (lf 3309861) (lf 891800696679612430) (lf 188423)) (node (lf 11068532859376786292748) (lf 1026922978548154426) (lf 1153040264211398712) (lf 11068532859376786292748)) (node (lf 15638012103) (lf 8412724198492798189612) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777063) (lf 1144027563506466894) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 43433863536651) (lf 3244369) (lf 1153025968144105492) (lf 43433863536651)) (node (lf 132503030849709) (lf 1144031962157006934) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405666967751) (lf 927840484519755828) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 126452159676518) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3219847) (lf 1153049058291286042) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 963865983540641822) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12618104419557713690646) (lf 131948912214070) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974899) (lf 124807858618438) (lf 974899) (lf 974899))) (node (node (lf 125906229502117) (lf 94566926483500) (lf 7231952429390097743908) (lf 125906229502117)) (node (lf 21475344432) (lf 1080981565829988382) (lf 21475344432) (lf 21475344432)) (node (lf 17114603735) (lf 9371954898024021098554) (lf 17114603735) (lf 17114603735)) (node (lf 17249067255) (lf 140752723771472) (lf 17249067255) (lf 17249067255)))) (node (node (node (lf 79791760605869320014184452) (lf 3522863) (lf 1153022669206519822) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 1080976069815566412) (lf 8117540274411494113342) (lf 130303739076749)) (node (lf 13758980235) (lf 9371756733043346669614) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 1080989262411497556) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3227993) (lf 855771900197453846) (lf 5436219409)) (node (lf 12148170915) (lf 125353386246244) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 8855364995867386429492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 1022418279878557708) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 139647037456389) (lf 882802294725836848) (lf 14564139161)) (node (lf 105016045559963) (lf 113254932594718) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076770979996205891734) (lf 1035953265466703926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 124807187578918) (lf 8389599349) (lf 8389599349))) (node (node (lf 1035920284480454790) (lf 95666438078510) (lf 972880884745830438) (lf 1035920284480454790)) (node (lf 55531042021443) (lf 1144040757645852702) (lf 55531042021443) (lf 55531042021443)) (node (lf 17248821469) (lf 1008918473160163404) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 7969669056758351577100) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548899) (lf 3162383) (lf 1153022669072302092) (lf 548899)) (node (lf 15637749925) (lf 1144013270325116980) (lf 1153025970023153712) (lf 15637749925)) (node (lf 56630687948871) (lf 94566053494828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1035940072535146572) (lf 1876195) (lf 1876195))) (node (node (lf 1812062219) (lf 3350935) (lf 846761402273316884) (lf 1812062219)) (node (lf 105015240155307) (lf 1144027563506122759) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301381) (lf 9371864819434403758126) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007725) (lf 1035945570361720918) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 3539303) (lf 1153040261929697302) (lf 14161191059)) (node (lf 134702859460773) (lf 8322482183) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609906933904) (lf 1080962874937835572) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510795824) (lf 1022421578950361108) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1288063580369010702) (lf 125353386082334) (lf 882809991307231294) (lf 1288063580369010702)) (node (lf 8523341883) (lf 1144016568389681182) (lf 8523341883) (lf 8523341883)) (node (lf 123159866687640) (lf 8855355991966666555450) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986798679) (lf 1022421581366280248) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 6124994650483552600078) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 8926462006) (lf 8117423177522647384120) (lf 11611234443)) (node (lf 5436416071) (lf 963864884029325356) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 963883578277150798) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 95117487743115) (lf 3293511) (lf 7010591491709087449108) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 8926494804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1695823) (lf 8855446057362144362542) (lf 1695823) (lf 1695823)) (node (lf 1958059) (lf 1144037459111116896) (lf 1958059) (lf 1958059))) (node (node (lf 98966248267908) (lf 3424627) (lf 7010591495007622332442) (lf 98966248267908)) (node (lf 93696104730988573316399126) (lf 963864884028997662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 1080976068271767606) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445818464107210014928) (lf 1022438071759241238) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013854883) (lf 94567060127788) (lf 990906277968969808) (lf 12013854883)) (node (lf 69823216607263) (lf 1144027563506122782) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 102262635135034) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347548) (lf 990896378270679102) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1237127) (lf 3260711) (lf 1044923084010487822) (lf 1237127)) (node (lf 97318390292621) (lf 102263642095674) (lf 990896384243367998) (lf 97318390292621)) (node (lf 14564335817) (lf 8486529189186280128556) (lf 14564335817) (lf 14564335817)) (node (lf 135805726941383) (lf 1035945568885194836) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723237347941498886) (lf 3391829) (lf 1153035863748902932) (lf 81605370723237347941498886)) (node (lf 1080961229026328744) (lf 1080987064797626464) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 13893198023) (lf 98964100005940) (lf 13893198023) (lf 13893198023)) (node (lf 16175177957) (lf 1144046255204139120) (lf 16175177957) (lf 16175177957))) (node (node (lf 3825410069) (lf 3441021) (lf 855774099891798052) (lf 3825410069)) (node (lf 101716906541208) (lf 95665565057054) (lf 101716906541208) (lf 101716906541208)) (node (lf 16577667287) (lf 1008923970718318646) (lf 16577667287) (lf 16577667287)) (node (lf 2023669) (lf 127558583844968) (lf 2023669) (lf 2023669))) (node (node (lf 8412526040113556504708) (lf 810743599498428462) (lf 7674728330355460833316) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1026943867054456862) (lf 4765294659) (lf 4765294659)) (node (lf 2089167) (lf 1080966173204283450) (lf 2089167) (lf 2089167)) (node (lf 17249067199) (lf 140752723837016) (lf 17249067199) (lf 17249067199)))) (node (node (node (lf 1384583) (lf 3375413) (lf 7305766415188206534670) (lf 1384583)) (node (lf 8707655931444491223180) (lf 112159246745676) (lf 1153035866970128452) (lf 8707655931444491223180)) (node (lf 1679437) (lf 1008901980485500974) (lf 1679437) (lf 1679437)) (node (lf 66527500738633) (lf 1080990361923141716) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940559) (lf 3318163) (lf 972865490509299734) (lf 14026940559)) (node (lf 1482805) (lf 1144039658738401380) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461164236816) (lf 1080962874132299828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449731119) (lf 1022431474018287628) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959644179) (lf 98965106622494) (lf 1044931881311469616) (lf 3959644179)) (node (lf 105015911276699) (lf 125351036895262) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426882133) (lf 1144039658134208566) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566565) (lf 1022431475763118118) (lf 8389566565) (lf 8389566565))) (node (node (lf 2751782949) (lf 1144009971924451374) (lf 1153049059096592422) (lf 2751782949)) (node (lf 55531042086981) (lf 8322482206) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 112158239785036) (lf 15101272225) (lf 15101272225)) (node (lf 3326211) (lf 1153006176397639692) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 1153025967607234572) (lf 1335429)) (node (lf 1400875) (lf 113258623778870) (lf 1153035865627951152) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 8412553061706957799468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 1080976069077368908) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3473729) (lf 855771900063236116) (lf 13624254603)) (node (lf 131403519221927) (lf 123154228576340) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 927837188803641390) (lf 121510062301325) (lf 121510062301325)) (node (lf 909387) (lf 9372026971011221946454) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 3391851) (lf 103364831690778) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 139646433427463) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933443) (lf 1144013269855338548) (lf 5704933443) (lf 5704933443)) (node (lf 141303419363537) (lf 1022438071625023508) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 123156108083344) (lf 8053309445) (lf 990896382364319806) (lf 123156108083344)) (node (lf 4228243487) (lf 1008918473160097822) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 927843783457488954) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 990893079735795768) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 303109) (lf 3440927) (lf 720660612304289806) (lf 303109)) (node (lf 12550758563) (lf 8321941511) (lf 8117450199120411656248) (lf 12550758563)) (node (lf 5973286981) (lf 1080958476085788716) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 1026933972792016974) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 3440973) (lf 8117396136133673811988) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 1008923973335646294) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322920481182758551622) (lf 9371972905825460846638) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1071986468854513834) (lf 1080989262948466788) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 47832447049751) (lf 3375481) (lf 140750106083354) (lf 47832447049751)) (node (lf 66524279136309) (lf 94566053412894) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762974708232082422267924) (lf 1026933971449659446) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464106941382832) (lf 1022413882771505178) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88253503491431971867082756) (lf 927836090164428844) (lf 1044956070567280732) (lf 88253503491431971867082756)) (node (lf 17047216314) (lf 126450682986526) (lf 17047216314) (lf 17047216314)) (node (lf 8389369941) (lf 963872582892437562) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 1022431477910601798) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 598023) (lf 3375405) (lf 7305658328797149446158) (lf 598023)) (node (lf 103915728511141) (lf 112159112200268) (lf 140750643232836) (lf 103915728511141)) (node (lf 5302231115) (lf 9371972904725949218860) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 1144031961552699476) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 927837190414786694) (lf 3359063) (lf 720660612841160726) (lf 927837190414786694)) (node (lf 1080961228892078224) (lf 123154362990688) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781587041621250719886) (lf 8264979113515059462196) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906676909) (lf 1022398488668962828) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805780631) (lf 3359103) (lf 140748495519780) (lf 10805780631)) (node (lf 32439015923739) (lf 837768490630152222) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415255) (lf 117656066375734) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 124807187562532) (lf 2023651) (lf 2023651))) (node (node (lf 56628003266595) (lf 927837189676056622) (lf 846773498109362214) (lf 56628003266595)) (node (lf 13624729795) (lf 1144037459110920222) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800657) (lf 1144016568390189114) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153061708850118846) (lf 140753059471464) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1384581) (lf 3359031) (lf 1153029266276384782) (lf 1384581)) (node (lf 1433647) (lf 1144026464598868044) (lf 8117504250012521594950) (lf 1433647)) (node (lf 51132727140365) (lf 1144009971319881774) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 131949717749844) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11879587985) (lf 3473761) (lf 846773497035620374) (lf 11879587985)) (node (lf 11363716797751741530148) (lf 126452763689062) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353743) (lf 8265105214304626065460) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194287) (lf 1022399588314824718) (lf 16175194287) (lf 16175194287))) (node (node (lf 102264984453258) (lf 102263507337246) (lf 882806692772347960) (lf 102264984453258)) (node (lf 855787295844155546) (lf 8321941534) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769429) (lf 1144040757645852726) (lf 66526963769429) (lf 66526963769429)) (node (lf 7852564533) (lf 140752723427366) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288670245) (lf 98964972666932) (lf 8117396151526836600880) (lf 3288670245)) (node (lf 97926681115943860034904068) (lf 7895990184446622285868) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890961617) (lf 8486466156383682871372) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 855771899526365196) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 140748226920460) (lf 286725)) (node (lf 7046897705) (lf 1035926879402246196) (lf 936852088397889584) (lf 7046897705)) (node (lf 1026930679425286276) (lf 8412526040109193527340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345441489) (lf 1008918474770874444) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1384601) (lf 3309881) (lf 1153040261392826382) (lf 1384601)) (node (lf 34637904994319) (lf 1008919575154917454) (lf 1153040265822011472) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 837765196256067630) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080992019110461608) (lf 8855446079352376918102) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1543675923) (lf 3424613) (lf 972880883672088598) (lf 1543675923)) (node (lf 99517816152213) (lf 131950456012912) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579089) (lf 1008905280899776564) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040714415) (lf 1022431474152505358) (lf 16040714415) (lf 16040714415))) (node (node (lf 156136825372684) (lf 113258757996574) (lf 140749837697080) (lf 156136825372684)) (node (lf 12685099188) (lf 963872580610506782) (lf 12685099188) (lf 12685099188)) (node (lf 103971162662587912732344344) (lf 139646433427510) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523817079) (lf 1022431476434206768) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597575) (lf 3162391) (lf 1153040261258608652) (lf 1597575)) (node (lf 3154468875) (lf 123154362794038) (lf 855787295641944120) (lf 3154468875)) (node (lf 7896134315035445444742) (lf 918828890305691692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 1008919572671791182) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13624369291) (lf 3195205) (lf 140748226986004) (lf 13624369291)) (node (lf 105015105904783) (lf 126452763508820) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 95665565368366) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 8855473106447699329120) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5704687637) (lf 3408241) (lf 972865490777735194) (lf 5704687637)) (node (lf 34638441930791) (lf 139647037456508) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 1026922976333217846) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 1022413882503069718) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2617548835) (lf 139646903238686) (lf 990899680899203140) (lf 2617548835)) (node (lf 69823216705591) (lf 113255335444510) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 927843785873408058) (lf 1663131) (lf 1663131)) (node (lf 13872496543863466164280) (lf 140749837393976) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1613957) (lf 3195173) (lf 103364831592462) (lf 1613957)) (node (lf 24741897609229) (lf 918836587491065914) (lf 8117504242315940200504) (lf 24741897609229)) (node (lf 13490512069) (lf 963864886311043116) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 1080977168588996686) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43432789811215) (lf 3490127) (lf 990895282047385620) (lf 43432789811215)) (node (lf 7583703085) (lf 117656670666838) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 95665834098734) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 1080990362460094566) (lf 7584194605) (lf 7584194605))) (node (node (lf 963853893275631750) (lf 3506553) (lf 1153035864151556122) (lf 963853893275631750)) (node (lf 66524279119913) (lf 837765192095219742) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426915254295) (lf 123151745450038) (lf 65426915254295) (lf 65426915254295)) (node (lf 958515) (lf 15235252384) (lf 958515) (lf 958515))) (node (node (lf 125905692565667) (lf 1080958477495304236) (lf 6789194542823244169252) (lf 125905692565667)) (node (lf 175926021652528) (lf 1008923970718318622) (lf 175926021652528) (lf 175926021652528)) (node (lf 1843407) (lf 8855446063959214129210) (lf 1843407) (lf 1843407)) (node (lf 1720444884832141374) (lf 1022435876628267088) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 335897) (lf 3359023) (lf 7674638246268285353998) (lf 335897)) (node (lf 130304007577741) (lf 1026932874287022156) (lf 140752253845596) (lf 130304007577741)) (node (lf 13893214411) (lf 94566322470956) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 123153624596564) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5435957263) (lf 3539287) (lf 792721505414152214) (lf 5435957263)) (node (lf 3959840803) (lf 1080989263820882020) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192783) (lf 918833288083767348) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1022408384273760268) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 3506559) (lf 140748629737510) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 1144013269854748702) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14430036119) (lf 123153356161078) (lf 14430036119) (lf 14430036119)) (node (lf 1728691) (lf 140752723410980) (lf 1728691) (lf 1728691))) (node (node (lf 88859811120685952419553286) (lf 1035923580733145134) (lf 8560118003799113007142) (lf 88859811120685952419553286)) (node (lf 42336097181763) (lf 1080990361923141662) (lf 42336097181763) (lf 42336097181763)) (node (lf 1585320401323098192) (lf 927853681746493516) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304291786976) (lf 846758103201513484) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 7010591487311040937996) (lf 286731)) (node (lf 15637749927) (lf 98964099989511) (lf 140750106263600) (lf 15637749927)) (node (lf 56630687899719) (lf 963864884029079596) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445746396616225063072) (lf 1026932873280389196) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1006739467) (lf 3473723) (lf 7969669061156398088212) (lf 1006739467)) (node (lf 91277957943850287122137102) (lf 113258758340686) (lf 8560280160873489334360) (lf 91277957943850287122137102)) (node (lf 121509793849541) (lf 918829987132964910) (lf 121509793849541) (lf 121509793849541)) (node (lf 1080992018976014504) (lf 1026938370838528086) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10134659219) (lf 3424615) (lf 1153025968278323222) (lf 10134659219)) (node (lf 101716973625493) (lf 1144046255808168048) (lf 101716973625493) (lf 101716973625493)) (node (lf 8265082710607389065360) (lf 8855473082258443518004) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129454063665) (lf 124805308383252) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636696870927) (lf 117656804573214) (lf 120958896832604) (lf 34636696870927)) (node (lf 4228341815) (lf 1080966172666970142) (lf 4228341815) (lf 4228341815)) (node (lf 123709622509721) (lf 7896125300132025040954) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 140752723509296) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3293463) (lf 7674512145478718750734) (lf 1335443)) (node (lf 11745468587) (lf 131950321729590) (lf 1044938479991849016) (lf 11745468587)) (node (lf 8486466157489704943750) (lf 8265069181109560524844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644005) (lf 8412679181188222074958) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 5167521805) (lf 3162439) (lf 8117360107336654782484) (lf 5167521805)) (node (lf 7010555477762724118670) (lf 8926462036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 963865985822670894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941675) (lf 1080987064193646688) (lf 1941675) (lf 1941675))) (node (node (lf 83572884127876) (lf 3539313) (lf 846773497304055834) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 837764092583575582) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076869) (lf 112155823800374) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419314353) (lf 1022425977131155478) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11208532131) (lf 810742499852582956) (lf 990900780410830918) (lf 11208532131)) (node (lf 34638307647519) (lf 1080977167783411742) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725987057749) (lf 1026922976333430842) (lf 68725987057749) (lf 68725987057749)) (node (lf 1024123) (lf 17181728956) (lf 1024123) (lf 1024123)))) (node (node (node (lf 319495) (lf 3162407) (lf 936836692953399310) (lf 319495)) (node (lf 11068532857727317475340) (lf 1080966174076698682) (lf 1153042463234687032) (lf 11068532857727317475340)) (node (lf 14027399365) (lf 8855446056262632734764) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288199) (lf 1144027563506499662) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 43433863667727) (lf 3260753) (lf 7674728321559367811092) (lf 43433863667727)) (node (lf 132503030833321) (lf 1026943869269082208) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 98961684086836) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 1144040757646000230) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 3375485) (lf 792723705108496420) (lf 1677910037)) (node (lf 101716906541208) (lf 1008901980485435422) (lf 101716906541208) (lf 101716906541208)) (node (lf 12618104419007622332438) (lf 8053751862) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 811059) (lf 124808529707088) (lf 811059) (lf 811059))) (node (node (lf 6641602578041397330052) (lf 1144008872278605868) (lf 1153022670682914852) (lf 6641602578041397330052)) (node (lf 175926021652528) (lf 117655797940254) (lf 175926021652528) (lf 175926021652528)) (node (lf 17114603727) (lf 9371972912422530613306) (lf 17114603727) (lf 17114603727)) (node (lf 141304358953151) (lf 1022438076188426328) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1106053) (lf 3211569) (lf 855787292823371790) (lf 1106053)) (node (lf 130304812884109) (lf 112159112495180) (lf 1153040264614051902) (lf 130304812884109)) (node (lf 1695947) (lf 837765192095285294) (lf 1695947) (lf 1695947)) (node (lf 66527500755017) (lf 125352379449428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731956877) (lf 3277145) (lf 882793497961725974) (lf 9731956877)) (node (lf 12148170899) (lf 125353252061284) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 927840487338524724) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 1022421578413490188) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 94567060045854) (lf 936845490254381104) (lf 1269787)) (node (lf 103916399648939) (lf 5637586974) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777753) (lf 1080989262411497526) (lf 1777753) (lf 1777753)) (node (lf 8121131109) (lf 1022421580158320678) (lf 8121131109) (lf 8121131109))) (node (node (lf 1035923583082487942) (lf 95666572296238) (lf 140750106181670) (lf 1035923583082487942)) (node (lf 46734412161093) (lf 131949449314334) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 1026932871938080844) (lf 15101304993) (lf 15101304993)) (node (lf 3195139) (lf 1153003977374351372) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 855787292689154060) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 102263507337270) (lf 7969876242132420296752) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 94566321930284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 1035940072803582028) (lf 1892579) (lf 1892579))) (node (node (lf 9597722763) (lf 3375425) (lf 1153006176934510612) (lf 9597722763)) (node (lf 97318524510351) (lf 1144027564110495822) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 927837186387722286) (lf 130306155323589) (lf 130306155323589)) (node (lf 893003) (lf 9371981935014948159574) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 3211625) (lf 1153042460952985622) (lf 10403111059)) (node (lf 134702322458773) (lf 9060712568) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609772716176) (lf 9372026952319524274228) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363561) (lf 1022425976996937748) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1288063580368977934) (lf 126452897726494) (lf 891817190561988670) (lf 1288063580368977934)) (node (lf 4228309039) (lf 927853678659469342) (lf 4228309039) (lf 4228309039)) (node (lf 119311374549144) (lf 918836586618650682) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986798647) (lf 1022424879901212728) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1089541) (lf 3490077) (lf 7010438366023221690382) (lf 1089541)) (node (lf 11745452195) (lf 9060679734) (lf 1153025970560024632) (lf 11745452195)) (node (lf 5973286983) (lf 1008900880974118956) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 9371909873022863589454) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835723) (lf 3342663) (lf 7231952420594004721684) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 9060712532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139655) (lf 1008901982096457774) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859787) (lf 1144037459111149664) (lf 1859787) (lf 1859787))) (node (node (lf 1237015) (lf 3473779) (lf 1153022670011826202) (lf 1237015)) (node (lf 1515577) (lf 1008900880973791262) (lf 1515577) (lf 1515577)) (node (lf 51132995510293) (lf 112158508154934) (lf 51132995510293) (lf 51132995510293)) (node (lf 9445818464107210014896) (lf 1044959918186889238) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1351717) (lf 837764097616855084) (lf 140751448309840) (lf 1351717)) (node (lf 140200551866543) (lf 117653516222494) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402717) (lf 102262903570490) (lf 8389402717) (lf 8389402717)) (node (lf 1711436586065756268) (lf 1044959920871243838) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1368199) (lf 3309863) (lf 140748226936846) (lf 1368199)) (node (lf 103915460059301) (lf 1144016568860000314) (lf 1044939579771912254) (lf 103915460059301)) (node (lf 15638077641) (lf 8855464070661142249516) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 1080981565829988436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 783705509597364358) (lf 3424597) (lf 1153040261795479572) (lf 783705509597364358)) (node (lf 8855234388183685070992) (lf 1080987064931844192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13893197967) (lf 98964368441396) (lf 13893197967) (lf 13893197967)) (node (lf 16175177933) (lf 1144046255204171888) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893717) (lf 3473789) (lf 882795697656070180) (lf 5972893717)) (node (lf 12416516248) (lf 95665833492510) (lf 12416516248) (lf 12416516248)) (node (lf 14564384919) (lf 1026938369496236086) (lf 14564384919) (lf 14564384919)) (node (lf 2007267) (lf 17181728928) (lf 2007267) (lf 2007267))) (node (node (lf 8412526040113757855876) (lf 95666437537838) (lf 7969876235535350530084) (lf 8412526040113757855876)) (node (lf 13356277955) (lf 1080987063388209182) (lf 13356277955) (lf 13356277955)) (node (lf 17114521807) (lf 1080966173472718906) (lf 17114521807) (lf 17114521807)) (node (lf 17114783983) (lf 1044959922884509788) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646727) (lf 3391797) (lf 7969849201842958352398) (lf 1646727)) (node (lf 8707709976289488486540) (lf 1144026463994478597) (lf 1153040265016705092) (lf 8707709976289488486540)) (node (lf 51132458688525) (lf 1026916379263418414) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500738601) (lf 126451891093588) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715085) (lf 3375457) (lf 990879889018814486) (lf 10805715085)) (node (lf 31339638579221) (lf 1080990363466727526) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573325) (lf 98964100251700) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194343) (lf 1022435872064864268) (lf 16175194343) (lf 16175194343))) (node (node (lf 3959644171) (lf 3624124421) (lf 140749300826160) (lf 3959644171)) (node (lf 105015911211163) (lf 126450682740766) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106603545) (lf 1080990361923141686) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566549) (lf 1022435873809694758) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288670247) (lf 98964972421172) (lf 846777896827027504) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 139646433427486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 112158508220492) (lf 17248821457) (lf 17248821457)) (node (lf 3416479) (lf 792721504743063564) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 7969876222341210996748) (lf 1597573)) (node (lf 3154485291) (lf 113258757996598) (lf 8117540266714912718896) (lf 3154485291)) (node (lf 127008023060679) (lf 837764096744439852) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 9372026965513663807564) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403045515) (lf 3506497) (lf 891800697082265620) (lf 10403045515)) (node (lf 105015240155279) (lf 123154362794068) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 927837189072076846) (lf 130306155323533) (lf 130306155323533)) (node (lf 909355) (lf 117656066654294) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 3457387) (lf 855771900465889306) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 139647037456504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761491) (lf 918836583665713206) (lf 1761491) (lf 1761491)) (node (lf 141303419363505) (lf 1044959918052671508) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15033704600) (lf 8053309447) (lf 1044939577892864062) (lf 15033704600)) (node (lf 8523341871) (lf 1080976068271767582) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 7896134307331279798330) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 990893081346408504) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 565253) (lf 3473695) (lf 8117261024846317568014) (lf 565253)) (node (lf 12550758539) (lf 9060712502) (lf 1153029269094957112) (lf 12550758539)) (node (lf 7047028805) (lf 94566053740588) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 1035941172046774350) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3457357) (lf 1153022669609173012) (lf 918828891447050372)) (node (lf 3288719405) (lf 1026938371710943318) (lf 3288719405) (lf 3288719405)) (node (lf 100949364581849158054887438) (lf 9371981913024715604014) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941613) (lf 9372026978707803340900) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 3408249) (lf 8117423161029972967450) (lf 84022336846697872777953286)) (node (lf 8120639543) (lf 94566321848350) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726246480931749908) (lf 1080977167783411766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445818463007429755056) (lf 124805576917028) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 88255274378863047984037892) (lf 94566926155820) (lf 140752253616220) (lf 88255274378863047984037892)) (node (lf 139650796044462) (lf 131948912214046) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389369933) (lf 963872583160873018) (lf 8389369933) (lf 8389369933)) (node (lf 1711436585663037532) (lf 1022435875957178438) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 598021) (lf 3391789) (lf 7674593210272011567118) (lf 598021)) (node (lf 97318390243469) (lf 112159246417996) (lf 140750777450566) (lf 97318390243469)) (node (lf 5167996995) (lf 8855473077860397006892) (lf 5167996995) (lf 5167996995)) (node (lf 8781695141208057757862) (lf 1026943867054456916) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 927837190347636870) (lf 3408215) (lf 7969687076654419230742) (lf 927837190347636870)) (node (lf 1466419) (lf 123154363023456) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 7600977391653600460852) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 1022399588180606988) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 3383707) (lf 855775199403425830) (lf 12416393367)) (node (lf 11585104751532957909034) (lf 927840484519739422) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14430134471) (lf 1144031961552699446) (lf 14430134471) (lf 14430134471)) (node (lf 2023635) (lf 1022425978070679588) (lf 2023635) (lf 2023635))) (node (node (lf 56628540203047) (lf 95666437783598) (lf 8560081975002093977638) (lf 56628540203047)) (node (lf 14161600707) (lf 1035953265466703902) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401323098192) (lf 1144016568390221882) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358904033) (lf 720654015100207116) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1646725) (lf 3408183) (lf 1153030365788028942) (lf 1646725)) (node (lf 26941189349415) (lf 113258623828046) (lf 1153035867104346182) (lf 26941189349415)) (node (lf 51132458639373) (lf 7600896323561772761134) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404901) (lf 1144046255204073556) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14027071633) (lf 3490145) (lf 1153018271696814102) (lf 14027071633)) (node (lf 11363716797751741530132) (lf 126452897906790) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123709085573265) (lf 963869284357554228) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718439) (lf 124805308334094) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111373) (lf 102263641554974) (lf 936849888300892216) (lf 1812111373)) (node (lf 846779546229620890) (lf 139646432886814) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287332377) (lf 131949449314358) (lf 53332287332377) (lf 53332287332377)) (node (lf 7852433461) (lf 124807187660848) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825541157) (lf 98965106884660) (lf 1153022671488221232) (lf 3825541157)) (node (lf 125907840311491) (lf 8412499018511429255212) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890961569) (lf 8855401037858544992332) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 882793497290637324) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3293449) (lf 846773496364531724) (lf 548869)) (node (lf 11342766245) (lf 1080962875541815348) (lf 972880885416919088) (lf 11342766245)) (node (lf 1026932878448541828) (lf 918828887084285996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 1008918475039309900) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1646745) (lf 3359035) (lf 1153042460416114702) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 1026933973664432206) (lf 8560280156475442823248) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 837765196524503086) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 1008923972329013334) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812111379) (lf 3457381) (lf 140750106050582) (lf 1812111379)) (node (lf 103916265447589) (lf 131950321827952) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353737) (lf 8486529193584326639668) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 1044959917650018318) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 156136825323532) (lf 8926167070) (lf 104466222415934) (lf 156136825323532)) (node (lf 12685099180) (lf 1008908577555300382) (lf 12685099180) (lf 12685099180)) (node (lf 103972048106303450790821912) (lf 139646433460278) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147495) (lf 1022435874480783408) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1204363) (lf 3211543) (lf 1153042460281896972) (lf 1204363)) (node (lf 3959775267) (lf 125353251864630) (lf 882808893406216248) (lf 3959775267)) (node (lf 8486430125394151096454) (lf 9371864818334892130348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 1080977167783460942) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7453250302387237781643) (lf 3227973) (lf 846773496901402644) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 126452897726548) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 95665833803822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 1035951067651424352) (lf 1958125) (lf 1958125))) (node (node (lf 83418980840614172431630340) (lf 3441009) (lf 990879889287249946) (lf 83418980840614172431630340)) (node (lf 34638441930775) (lf 783720896249823262) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972369477) (lf 102262634922038) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303419347121) (lf 1022418280549646358) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2885984291) (lf 139647037456414) (lf 140750643003460) (lf 2885984291)) (node (lf 34638576082975) (lf 963883575726948382) (lf 34638576082975) (lf 34638576082975)) (node (lf 120960373571738) (lf 927843786141843514) (lf 120960373571738) (lf 120960373571738)) (node (lf 13872496543863466033208) (lf 124807321976894) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1105927) (lf 3227941) (lf 855771899660582926) (lf 1105927)) (node (lf 26941055082509) (lf 102263507550266) (lf 1153035866164822072) (lf 26941055082509)) (node (lf 14027399367) (lf 963864886579478572) (lf 14027399367) (lf 14027399367)) (node (lf 135805726957799) (lf 9372026966613175435342) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 43433863553039) (lf 3178833) (lf 140750106034196) (lf 43433863553039)) (node (lf 7583703057) (lf 117656804884566) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300559) (lf 1144009971320422446) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 1080990362728530022) (lf 8389501029) (lf 8389501029))) (node (node (lf 117657945956486) (lf 3539321) (lf 1153040262198132762) (lf 117657945956486)) (node (lf 8120639529) (lf 927837185984806942) (lf 8120639529) (lf 8120639529)) (node (lf 12618104419557713788998) (lf 125351037141046) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 974947) (lf 124807321747518) (lf 974947) (lf 974947))) (node (node (lf 125906229436579) (lf 1080958477629521964) (lf 846773497975144484) (lf 125906229436579)) (node (lf 175926021652528) (lf 1026938369496236062) (lf 175926021652528) (lf 175926021652528)) (node (lf 2089185) (lf 1008908579166224442) (lf 2089185) (lf 2089185)) (node (lf 1720444884832075838) (lf 1022438075651555408) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 598041) (lf 3457327) (lf 1153018271159943182) (lf 598041)) (node (lf 103915460010125) (lf 1035940073541779532) (lf 140753059151976) (lf 103915460010125)) (node (lf 13758980291) (lf 1144008871808794668) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 1144037459110920276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3178841) (lf 828750302433181718) (lf 3288473613)) (node (lf 3959840787) (lf 1080989263955099748) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192781) (lf 9371864822732938641460) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 1022413881831981068) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 3539327) (lf 103365905481776) (lf 12416458905)) (node (lf 105016045559987) (lf 102258474139678) (lf 105016045559987) (lf 105016045559987)) (node (lf 16577650839) (lf 123153624596534) (lf 16577650839) (lf 16577650839)) (node (lf 1108019663920054450) (lf 1022413883576811558) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 783718705347707014) (lf 1080959577006932014) (lf 1153022670817132582) (lf 783718705347707014)) (node (lf 55530236715075) (lf 126451891093534) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101305049) (lf 9371873843126332932172) (lf 15101305049) (lf 15101305049)) (node (lf 141304291786976) (lf 1153002877862707212) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 7231952416195958210572) (lf 548875)) (node (lf 11879653541) (lf 98964972994612) (lf 7969849220534656024624) (lf 11879653541)) (node (lf 47834057990211) (lf 1008900880973873196) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 9371972922318135263308) (lf 827491) (lf 827491))) (node (node (lf 1812045835) (lf 3506491) (lf 1153003977911222292) (lf 1812045835)) (node (lf 91277957943849737030778894) (lf 113258624155726) (lf 1153042465382170712) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 909421) (lf 1026938371106963542) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3457383) (lf 8117504223624242528278) (lf 10403094675)) (node (lf 134702591025317) (lf 8322482181) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 1035926878395613236) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 13577312605488510992464) (lf 1022407285298987028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 34636696838159) (lf 123154362794014) (lf 127555966599272) (lf 34636696838159)) (node (lf 4228341807) (lf 102262634922014) (lf 4228341807) (lf 4228341807)) (node (lf 123159866687688) (lf 8265060181606887161914) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 103366441852984) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3326231) (lf 1153002877996924942) (lf 1597587)) (node (lf 11611234467) (lf 131948911968263) (lf 140750106329144) (lf 11611234467)) (node (lf 1646665) (lf 8412643133699505373228) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 8486466157483194499150) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5167751181) (lf 3211591) (lf 1153018271562596372) (lf 5167751181)) (node (lf 8781505959783715651750) (lf 8053751815) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 963865986091106350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958115) (lf 9372026976508780085344) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 3359091) (lf 7010555466210603302938) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 927836086473162782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076821) (lf 963882476215304246) (lf 51133264076821) (lf 51133264076821)) (node (lf 132506789224625) (lf 1022431474689376278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11476967587) (lf 810742499986800684) (lf 140750777221190) (lf 11476967587)) (node (lf 69823216672815) (lf 113257751363614) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321749) (lf 1035930175722389562) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 1022424880303865918) (lf 1040507) (lf 1040507)))) (node (node (node (lf 581639) (lf 3211559) (lf 972865489972428814) (lf 581639)) (node (lf 97318390292645) (lf 102263507845178) (lf 1153049060304551992) (lf 97318390292645)) (node (lf 14564270277) (lf 1008900882584829996) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 1008923970718318676) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81604190059559036492267526) (lf 3342673) (lf 1153029266679037972) (lf 81604190059559036492267526)) (node (lf 132503030833297) (lf 1026943869403299936) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730831) (lf 963869282075590708) (lf 16040730831) (lf 16040730831)) (node (lf 8389500973) (lf 1144040757646032998) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 3391869) (lf 828752502127525924) (lf 3825410071)) (node (lf 12416614568) (lf 1026916379263352862) (lf 12416614568) (lf 12416614568)) (node (lf 14564384979) (lf 8322187318) (lf 14564384979) (lf 14564384979)) (node (lf 679987) (lf 124809066578008) (lf 679987) (lf 679987))) (node (node (lf 8412490009117514285188) (lf 1144008872412823596) (lf 855787294299766820) (lf 8412490009117514285188)) (node (lf 21475295280) (lf 117656066375710) (lf 21475295280) (lf 21475295280)) (node (lf 1761487) (lf 1035930177198932026) (lf 1761487) (lf 1761487)) (node (lf 17249067247) (lf 1044959922616074328) (lf 17249067247) (lf 17249067247)))) (node (node (node (lf 1187975) (lf 3244337) (lf 972880883135217678) (lf 1187975)) (node (lf 6936768500368374268044) (lf 112159246712908) (lf 8560280146579838173246) (lf 6936768500368374268044)) (node (lf 1663171) (lf 918829986595913774) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 125352647884884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715087) (lf 3293529) (lf 891800697216483350) (lf 10805715087)) (node (lf 12550824099) (lf 125353386279012) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 1008905279020630068) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523735119) (lf 1022424876948422668) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080595987) (lf 95666571690014) (lf 972874287273410608) (lf 2080595987)) (node (lf 103916399648923) (lf 117653515976734) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287348821) (lf 125352379449398) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 1022424878693253158) (lf 8121131093) (lf 8121131093))) (node (node (lf 1035923583015338118) (lf 95666438111278) (lf 1153025969352065062) (lf 1035923583015338118)) (node (lf 55530505183301) (lf 131949717749790) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101272273) (lf 1035940071327039564) (lf 15101272273) (lf 15101272273)) (node (lf 3260675) (lf 720660612170072076) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 990895281510514700) (lf 1138821)) (node (lf 15637815465) (lf 112159112134710) (lf 1153029268558086192) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 1144008871808253996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 9371981929517390020684) (lf 1859779) (lf 1859779))) (node (node (lf 10403029131) (lf 3408193) (lf 828750302298963988) (lf 10403029131)) (node (lf 105015240155303) (lf 117656670355540) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 7896134300734210031662) (lf 114912724033677) (lf 114912724033677)) (node (lf 892971) (lf 1080981566367072342) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3309929) (lf 792721505682587674) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 139646433427461) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 98964368982068) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 1022431474555158548) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551816850382935736334) (lf 131950321729566) (lf 936853186835775550) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 112155823800350) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905540248) (lf 918836586887086138) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 1022431476971077688) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 106501) (lf 3359007) (lf 8117243010447808053262) (lf 106501)) (node (lf 12550791339) (lf 8321941509) (lf 7674728341350577111096) (lf 12550791339)) (node (lf 7047028807) (lf 1026915279752036396) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 8855446074954330406990) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 774698310208405636) (lf 3195211) (lf 7674674278363839266836) (lf 774698310208405636)) (node (lf 8781505959233624260750) (lf 139646903238740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 1008901982364893230) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 1035953266943115364) (lf 1859755) (lf 1859755))) (node (node (lf 47830836387863) (lf 3506547) (lf 855787293628678170) (lf 47830836387863)) (node (lf 3825655861) (lf 1026915279751708702) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 1144026463994478646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 140752723296278) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 55528894308389) (lf 918828890909671468) (lf 990910676015480920) (lf 55528894308389)) (node (lf 12819316910) (lf 123151745450014) (lf 12819316910) (lf 12819316910)) (node (lf 68725718556749) (lf 8265105217603160948794) (lf 68725718556749) (lf 68725718556749)) (node (lf 1711436586065756252) (lf 1022425980218163268) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1630343) (lf 3326247) (lf 7674584203072756809742) (lf 1630343)) (node (lf 95119232770189) (lf 927853682350473292) (lf 972885284268736580) (lf 95119232770189)) (node (lf 15638143177) (lf 1026915281094344748) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 117655797940308) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 927820697673220230) (lf 3473749) (lf 1153042460818767892) (lf 927820697673220230)) (node (lf 1080961229026328720) (lf 123153356161029) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 13893165199) (lf 1144013269854765108) (lf 13893165199) (lf 13893165199)) (node (lf 16175177901) (lf 139646433460344) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 3506557) (lf 972867690203643940) (lf 5973155865)) (node (lf 101716906541208) (lf 1144009971319816222) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 1080981565829988406) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 1022408385884373028) (lf 2007251) (lf 2007251))) (node (node (lf 1368103) (lf 837765197128482862) (lf 1153042461892509732) (lf 1368103)) (node (lf 13624713411) (lf 123153356161054) (lf 13624713411) (lf 13624713411)) (node (lf 139653010866382) (lf 9372026955618059157562) (lf 139653010866382) (lf 139653010866382)) (node (lf 17114783935) (lf 140752253116508) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1187973) (lf 3424565) (lf 8117423154432903200782) (lf 1187973)) (node (lf 8707709974640019669132) (lf 1144026464464650316) (lf 1153042464039993412) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 95665565122606) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 1144040757645852756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456909) (lf 3408225) (lf 140748227002390) (lf 11879456909)) (node (lf 29140480991253) (lf 126452763656294) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 98964368687156) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 1022438071088152588) (lf 17114734831) (lf 17114734831))) (node (node (lf 12550627475) (lf 8925921310) (lf 103366442352696) (lf 12550627475)) (node (lf 855787295844221098) (lf 131948911968286) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526963769431) (lf 126451891093558) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389566517) (lf 1022438072832983078) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825541159) (lf 918833289090400308) (lf 7231952435987167510576) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 139646433460254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101206689) (lf 1144026463994544204) (lf 15101206689) (lf 15101206689)) (node (lf 3449251) (lf 828750301762093068) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3227925) (lf 1153029266142167052) (lf 1138823)) (node (lf 3959791659) (lf 8926167094) (lf 1153040263674527792) (lf 3959791659)) (node (lf 118211393151171) (lf 918828887621337132) (lf 118211393151171) (lf 118211393151171)) (node (lf 59930162274341) (lf 112158508515404) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11476787339) (lf 3522881) (lf 936836693356052500) (lf 11476787339)) (node (lf 131404458762415) (lf 125353251864660) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 963865983540953134) (lf 130306960629957) (lf 130306960629957)) (node (lf 811051) (lf 1144031961552978006) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 3539307) (lf 882793498230161434) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 139646433460229) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134467) (lf 102260219002934) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 140752723279892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15033704592) (lf 9060679710) (lf 140750240350270) (lf 15033704592)) (node (lf 8523341855) (lf 112158239719454) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 8265069188806141919290) (lf 1810587) (lf 1810587)) (node (lf 139654554501334) (lf 1044959920468590648) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 1155205) (lf 3490079) (lf 1153006176531857422) (lf 1155205)) (node (lf 6862972516324592599178) (lf 139646903238710) (lf 7674737348549831868472) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1144008871808499756) (lf 5973352521) (lf 5973352521)) (node (lf 57731273252903) (lf 1035941172315209806) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 3490125) (lf 855787293226024980) (lf 918828891648401540)) (node (lf 62125695688749) (lf 1026938371845161046) (lf 62125695688749) (lf 62125695688749)) (node (lf 12322920481182758551566) (lf 1080959576134516782) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194661) (lf 125352648048740) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 1153025968546758682) (lf 84023517438318590189256710)) (node (lf 66524279136297) (lf 1144008871808172062) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 113257751363638) (lf 1761367) (lf 1761367)) (node (lf 974965) (lf 124805711134758) (lf 974965) (lf 974965))) (node (node (lf 88255274414891845003001860) (lf 963864887183458348) (lf 140753058922600) (lf 88255274414891845003001860)) (node (lf 17047216302) (lf 8053751838) (lf 17047216302) (lf 17047216302)) (node (lf 15101305037) (lf 9371909862027747311674) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 1022438074980466758) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3440941) (lf 1153012773601722382) (lf 204817)) (node (lf 130304007577765) (lf 963882479503720524) (lf 140751448539216) (lf 130304007577765)) (node (lf 5302214723) (lf 1080958476622889004) (lf 5302214723) (lf 5302214723)) (node (lf 9076843046387410583718) (lf 1035951066443415636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187857) (lf 3424599) (lf 8117261029244364079126) (lf 1187857)) (node (lf 3691421747) (lf 1144037459580928096) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 918833285667848244) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 1022401787203895308) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 3408255) (lf 972868789715271718) (lf 14563877015)) (node (lf 11585104751532957909018) (lf 98961684070430) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14430134423) (lf 1026943867054456886) (lf 14430134423) (lf 14430134423)) (node (lf 2023603) (lf 1022431475628900388) (lf 2023603) (lf 2023603))) (node (node (lf 88858040197222780681601030) (lf 963865986695086126) (lf 1153018272770555942) (lf 88858040197222780681601030)) (node (lf 14161633475) (lf 125352379449374) (lf 14161633475) (lf 14161633475)) (node (lf 193520556802136) (lf 927853679062138956) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304291786976) (lf 1152999579327774732) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1253521) (lf 3424567) (lf 8117504219226196017166) (lf 1253521)) (node (lf 26941189349391) (lf 113258758045774) (lf 1153042464174211142) (lf 26941189349391)) (node (lf 100344827939109294114947140) (lf 837765193840148526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 8322482260) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14027202705) (lf 3514795) (lf 846777895082197014) (lf 14027202705)) (node (lf 101716973740197) (lf 1144040758115811430) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 9371909858729212428340) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 1022413881966198798) (lf 16040911055) (lf 16040911055))) (node (node (lf 6241345557) (lf 112159246352414) (lf 972878685319921720) (lf 6241345557)) (node (lf 855786745484361882) (lf 918836583665713182) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426865737) (lf 131949717749814) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547829) (lf 1022421580829409328) (lf 16443547829) (lf 16443547829))) (node (node (lf 7046766629) (lf 963869285229969460) (lf 855787295105073200) (lf 7046766629)) (node (lf 125907840344261) (lf 783720901215895596) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474257) (lf 963882478497087564) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178761) (lf 936836692819181580) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 7010555458514021908492) (lf 155655)) (node (lf 11879653543) (lf 1080962875676033076) (lf 990895283926433840) (lf 11879653543)) (node (lf 1026932878649892996) (lf 927836086473244716) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345441441) (lf 8486529206778466173004) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1646761) (lf 3391803) (lf 1153049057485979662) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 1026933973798649934) (lf 1153042464845299792) (lf 91277957880799342247591950)) (node (lf 121510062301387) (lf 9371783754641110941742) (lf 121510062301387) (lf 121510062301387)) (node (lf 1049465172316979368) (lf 1008923972597448790) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 3506533) (lf 7969849206241004863510) (lf 3422724115)) (node (lf 103916265447573) (lf 131950456045680) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353681) (lf 8855464075059188760628) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 140752723230734) (lf 1974385) (lf 1974385))) (node (node (lf 17044242358287) (lf 9060384798) (lf 114361827065936) (lf 17044242358287)) (node (lf 12685050028) (lf 1026922976333217822) (lf 12685050028) (lf 12685050028)) (node (lf 103972048137830297584074776) (lf 7600977394952135344186) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147479) (lf 990888681689284656) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335435) (lf 3227927) (lf 1153049057351761932) (lf 1335435)) (node (lf 3959775243) (lf 126452763508790) (lf 972880885953790008) (lf 3959775243)) (node (lf 8486466154191170060422) (lf 927836086876094508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 113257751412814) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1155085) (lf 3260741) (lf 7010555462912068419604) (lf 1155085)) (node (lf 131404458746023) (lf 131950321729620) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 1144009971320127534) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941731) (lf 9371981940512506298464) (lf 1941731) (lf 1941731))) (node (node (lf 99516071190675) (lf 3457393) (lf 140748227035162) (lf 99516071190675)) (node (lf 31339772698647) (lf 810742494416699422) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 102262903357494) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057660081) (lf 124807187447830) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3422855203) (lf 783720902088310828) (lf 936857584882286662) (lf 3422855203)) (node (lf 69823216705583) (lf 1008919572671741982) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 963872580610719802) (lf 1810525) (lf 1810525)) (node (lf 13872496543862660726840) (lf 124807858847814) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 122887) (lf 3260709) (lf 882793497424855054) (lf 122887)) (node (lf 11068532859376786292772) (lf 963872583764852794) (lf 8117540271112959230008) (lf 11068532859376786292772)) (node (lf 14564270279) (lf 9371909854331165917228) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 113258020143182) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 25840603750411) (lf 3211601) (lf 8117423157731438084116) (lf 25840603750411)) (node (lf 91882494582086001678942224) (lf 1144031961552699399) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448519) (lf 1144009971320455214) (lf 14027448519) (lf 14027448519)) (node (lf 7315693645) (lf 9372026979807314968678) (lf 7315693645) (lf 7315693645))) (node (node (lf 117657878806662) (lf 3187075) (lf 1153042461221421082) (lf 117657878806662)) (node (lf 8120639513) (lf 95663149137950) (lf 8120639513) (lf 8120639513)) (node (lf 12618104419557713788950) (lf 126450682986550) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 974931) (lf 124807724400708) (lf 974931) (lf 974931))) (node (node (lf 99517413531813) (lf 94566926450732) (lf 1153018272636338212) (lf 99517413531813)) (node (lf 21475344440) (lf 1035945568885194782) (lf 21475344440) (lf 21475344440)) (node (lf 15101255887) (lf 1008908579434659898) (lf 15101255887) (lf 15101255887)) (node (lf 14093884496544902529086) (lf 1044959922079203408) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598057) (lf 3506479) (lf 7674674275065304383502) (lf 598057)) (node (lf 130304812884133) (lf 1080976069681348684) (lf 1153035866567475262) (lf 130304812884133)) (node (lf 1679563) (lf 1144008871808827436) (lf 1679563) (lf 1679563)) (node (lf 57731273498665) (lf 1035953265466703956) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957261) (lf 3211609) (lf 103364831658006) (lf 5435957261)) (node (lf 12550840499) (lf 125353252028516) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487368) (lf 8265069185507607035956) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8523735143) (lf 828739303894351884) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 8926494727) (lf 855780696961564720) (lf 14563942553)) (node (lf 105016045559979) (lf 112155286749214) (lf 105016045559979) (lf 105016045559979)) (node (lf 135804116066455) (lf 1144037459110920246) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1022418281623388198) (lf 2007157) (lf 2007157))) (node (node (lf 8486285992611741450374) (lf 1080959577141149742) (lf 855787294433984550) (lf 8486285992611741450374)) (node (lf 55530505150531) (lf 126452159528990) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101305041) (lf 963882476215369804) (lf 15101305041) (lf 15101305041)) (node (lf 17248944352) (lf 720658413146783756) (lf 17248944352) (lf 17248944352))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8117396131735627300876) (lf 286739)) (node (lf 12416524453) (lf 98965107212340) (lf 8117423173124600873008) (lf 12416524453)) (node (lf 56630687883331) (lf 1026915279751790636) (lf 56630687883331) (lf 56630687883331)) (node (lf 843875) (lf 8855473095452583051340) (lf 843875) (lf 843875))) (node (node (lf 2885787659) (lf 3522875) (lf 720660612706942996) (lf 2885787659)) (node (lf 97318524510375) (lf 113258758373454) (lf 1153049062720471132) (lf 97318524510375)) (node (lf 121509793849485) (lf 918829989817319470) (lf 121509793849485) (lf 121509793849485)) (node (lf 893027) (lf 9371972927815693402198) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3506535) (lf 1153035863883120662) (lf 12013707411)) (node (lf 103915996881045) (lf 8926494840) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966672) (lf 1080962874669400116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992432) (lf 1022413882368851988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1288063580369010710) (lf 125353251864606) (lf 17181409440) (lf 1288063580369010710)) (node (lf 4228341791) (lf 102262903357470) (lf 4228341791) (lf 4228341791)) (node (lf 1008925627905540248) (lf 8412634134196832010298) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800631) (lf 124807187726392) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597603) (lf 3391773) (lf 720658413281001486) (lf 1597603)) (node (lf 12550774955) (lf 131950455947318) (lf 7969849224932702535736) (lf 12550774955)) (node (lf 4899528773) (lf 927836089292013612) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 963883578008715342) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81000834017446539126980612) (lf 3260743) (lf 846777894947979284) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 9060679764) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898083468) (lf 9371909855430677545006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958091) (lf 123153624793184) (lf 1958091) (lf 1958091))) (node (node (lf 98966046916740) (lf 3391859) (lf 1153018271965249562) (lf 98966046916740)) (node (lf 93696104730989123407757334) (lf 94563637493790) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 1026932871938015286) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419117745) (lf 1022435872735952918) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476983971) (lf 94566925910060) (lf 972891879459455056) (lf 11476983971)) (node (lf 69823216672799) (lf 113258019799070) (lf 69823216672799) (lf 69823216672799)) (node (lf 68725987057741) (lf 1080966172667183162) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 1022435875420307518) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1171591) (lf 3227943) (lf 990879888481943566) (lf 1171591)) (node (lf 103915728511147) (lf 102263507877946) (lf 882809993186279486) (lf 103915728511147)) (node (lf 15638012101) (lf 1008900882853265452) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 1026938369496236116) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370651179753903570950) (lf 3375445) (lf 8117504222524730900500) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 1035951068658057312) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448463) (lf 1008905279020384308) (lf 14027448463) (lf 14027448463)) (node (lf 7315497005) (lf 131949717815408) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972893719) (lf 3416479) (lf 103365100175396) (lf 5972893719)) (node (lf 12416614552) (lf 1080959575597105182) (lf 12416614552) (lf 12416614552)) (node (lf 14564384967) (lf 139646433132598) (lf 14564384967) (lf 14564384967)) (node (lf 111830139851395718072385586) (lf 124809335013468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8412526037914533249156) (lf 810743599364210734) (lf 140750106165284) (lf 8412526037914533249156)) (node (lf 1597507) (lf 1144031961552699422) (lf 1597507) (lf 1597507)) (node (lf 2089175) (lf 9371981919621785370682) (lf 2089175) (lf 2089175)) (node (lf 141304358887615) (lf 140751984681048) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253511) (lf 3309873) (lf 140750105985038) (lf 1253511)) (node (lf 8707709976289488486564) (lf 112159112527948) (lf 1153042463637340222) (lf 8707709976289488486564)) (node (lf 1663115) (lf 95663149203502) (lf 1663115) (lf 1663115)) (node (lf 62129454227497) (lf 1144039658134208596) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456911) (lf 3342681) (lf 936836693490270230) (lf 11879456911)) (node (lf 12550824083) (lf 1144039658604183652) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1026919677798547508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735087) (lf 1022425976460066828) (lf 8523735087) (lf 8523735087))) (node (node (lf 3959676955) (lf 98964972404766) (lf 990888685782925360) (lf 3959676955)) (node (lf 103916399583387) (lf 123151745204254) (lf 103916399583387) (lf 103916399583387)) (node (lf 48934106603593) (lf 125352647884854) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131061) (lf 936839988602601510) (lf 8121131061) (lf 8121131061))) (node (node (lf 1384489) (lf 1144009971790233646) (lf 8117504232420335550502) (lf 1384489)) (node (lf 55531042054213) (lf 1144046255204073502) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821465) (lf 1080976068271833164) (lf 17248821465) (lf 17248821465)) (node (lf 3293443) (lf 846761401736445964) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 140750105968652) (lf 1204357)) (node (lf 15637881001) (lf 112159246352438) (lf 1153030368069730352) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 7527109346167288709164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 1080976068808933452) (lf 1859747) (lf 1859747))) (node (node (lf 11476770955) (lf 3440961) (lf 103364831641620) (lf 11476770955)) (node (lf 97318524477583) (lf 117656804573268) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 8265069182209072152622) (lf 130306960662733) (lf 130306960662733)) (node (lf 909411) (lf 1080981566635507798) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3359083) (lf 828750302701617178) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 139646903238776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 1144013269855305780) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 1022435872601735188) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805772432) (lf 131950455947294) (lf 972881983854805054) (lf 10805772432)) (node (lf 8523341879) (lf 963882476215304222) (lf 8523341879) (lf 8523341879)) (node (lf 123159866572952) (lf 9371864826031473524794) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783975) (lf 1022435875017654328) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 172037) (lf 3408159) (lf 1153003977508569102) (lf 172037)) (node (lf 11745452171) (lf 8926494774) (lf 7969876246530466807864) (lf 11745452171)) (node (lf 5436416069) (lf 1035922479140995116) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 1008919574282502222) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918813498284261508) (lf 3375437) (lf 7969822183543728963604) (lf 918813498284261508)) (node (lf 1450033) (lf 139647037456468) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 9371954891426951331886) (lf 43435743043599) (lf 43435743043599)) (node (lf 1663147) (lf 9371981942711529554020) (lf 1663147) (lf 1663147))) (node (node (lf 47830836371475) (lf 3252619) (lf 990895282450038810) (lf 47830836371475)) (node (lf 31339772813353) (lf 1080958476085461022) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632852) (lf 113255335444534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818464107209818288) (lf 124805308432410) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 55528894341157) (lf 918828891043889196) (lf 140751985180760) (lf 55528894341157)) (node (lf 139650796044462) (lf 125351037141022) (lf 139650796044462) (lf 139650796044462)) (node (lf 6241820749) (lf 8486466146488078221370) (lf 6241820749) (lf 6241820749)) (node (lf 1711436586065690716) (lf 140752723673156) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 139271) (lf 3244331) (lf 1153011674090078222) (lf 139271)) (node (lf 103915460059277) (lf 927853682484691020) (lf 990899682778251332) (lf 103915460059277)) (node (lf 1663051) (lf 1026915281362780204) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 117656066375764) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7600842263877932630150) (lf 3490133) (lf 1153049057888632852) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 123154228772960) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16040714383) (lf 7527109350565335220276) (lf 16040714383) (lf 16040714383)) (node (lf 15906676941) (lf 1022395190134030348) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893333) (lf 3539325) (lf 990882088713158692) (lf 10268893333)) (node (lf 1531963) (lf 98959670804510) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 117655797940278) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007219) (lf 1022418281489170468) (lf 2007219) (lf 2007219))) (node (node (lf 56628003282983) (lf 918829990421299246) (lf 1153049058962374692) (lf 56628003282983)) (node (lf 14161584323) (lf 123153624596510) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 102262903865402) (lf 1843297) (lf 1843297)) (node (lf 17114718399) (lf 140752723869788) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253509) (lf 3522869) (lf 1153025967741452302) (lf 1253509)) (node (lf 8707709976289488437388) (lf 1144026463994478599) (lf 1153049061109858372) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 95665833558062) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 131949449314388) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940557) (lf 3440993) (lf 846767999477399574) (lf 14026940557)) (node (lf 31339638464533) (lf 126452897874022) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 1144013269855010868) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194319) (lf 1044959917515800588) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550627467) (lf 9060139038) (lf 855785095008075832) (lf 12550627467)) (node (lf 855787295844221082) (lf 8053506078) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332287332425) (lf 126452159529014) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852564565) (lf 1044959919260631078) (lf 7852564565) (lf 7852564565))) (node (node (lf 7046766631) (lf 927840488210939956) (lf 7674674293757002055728) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 783720898799976492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17248821409) (lf 8265105227498765598796) (lf 17248821409) (lf 17248821409)) (node (lf 3514795) (lf 103364831576076) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1153030365653811212) (lf 1204359)) (node (lf 3154468899) (lf 9060384822) (lf 1153042462697816112) (lf 3154468899)) (node (lf 127007486173379) (lf 8412634126500250615852) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 1144026463994839116) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624270987) (lf 3547567) (lf 972865490375082004) (lf 13624270987)) (node (lf 131403519221903) (lf 125351037140999) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 1008901980485746734) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007659) (lf 1144031961553010774) (lf 1007659) (lf 1007659))) (node (node (lf 1220629) (lf 3285391) (lf 891800697484918810) (lf 1220629)) (node (lf 9002857885867424645268) (lf 139646903238780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 963872580610506806) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 124805308399638) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 123156108083344) (lf 8926494750) (lf 936856485370658884) (lf 123156108083344)) (node (lf 34638576148527) (lf 112158508154910) (lf 34638576148527) (lf 34638576148527)) (node (lf 1728715) (lf 8486430117691059191866) (lf 1728715) (lf 1728715)) (node (lf 66527500640313) (lf 140749837197368) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1220741) (lf 3522847) (lf 792721504877281294) (lf 1220741)) (node (lf 1417261) (lf 139646432886791) (lf 8117459206319666413624) (lf 1417261)) (node (lf 7047094345) (lf 8265105209906579554348) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798918) (lf 9371981930616901648462) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1171471) (lf 3359055) (lf 882808890990297108) (lf 1171471)) (node (lf 3288719377) (lf 1035945571099918422) (lf 3288719377) (lf 3288719377)) (node (lf 12322920481182758518798) (lf 1080959576402952238) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389533805) (lf 1144039658134372452) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 1153029267081691162) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 810743593928343582) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587159) (lf 1144027563506122806) (lf 48934106587159) (lf 48934106587159)) (node (lf 958563) (lf 124806382223408) (lf 958563) (lf 958563))) (node (node (lf 88255274414894044227608580) (lf 1026915281966759980) (lf 6789149506826970382372) (lf 88255274414894044227608580)) (node (lf 139650796044462) (lf 8322187294) (lf 139650796044462) (lf 139650796044462)) (node (lf 15034196172) (lf 8412724206189379584058) (lf 15034196172) (lf 15034196172)) (node (lf 1720444884832141422) (lf 1044959921408114758) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 335889) (lf 3457325) (lf 846773496498749454) (lf 335889)) (node (lf 103915728511117) (lf 1008918475643289676) (lf 990910677894529112) (lf 103915728511117)) (node (lf 5302214667) (lf 1080958476891324460) (lf 5302214667) (lf 5302214667)) (node (lf 9076870067985174806694) (lf 1080987063388209236) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140973581) (lf 3473751) (lf 1153006177068728342) (lf 1140973581)) (node (lf 3959857203) (lf 1144037459715145824) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 8265060178308352278580) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 124805308317708) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 3441023) (lf 990883188224786470) (lf 10805780629)) (node (lf 11585104751532957843482) (lf 98964099989534) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 118211661586583) (lf 1035951066443415606) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 1022435873675477028) (lf 1859795) (lf 1859795))) (node (node (lf 88859811084653856798556166) (lf 1008901983103090734) (lf 846777896155938854) (lf 88859811084653856798556166)) (node (lf 8338874188302428700867) (lf 125352647884830) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556802128) (lf 7896134317226884448332) (lf 193520556802128) (lf 193520556802128)) (node (lf 17249059056) (lf 720657313635139596) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1384593) (lf 3473719) (lf 1153035863346249742) (lf 1384593)) (node (lf 34637904994343) (lf 963883578881130574) (lf 1153049061244076102) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 7896044228741662457902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 139646433427540) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 1153022669743390742) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 1144040758250029158) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 8855446060660679245876) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911023) (lf 1022421578547707918) (lf 16040911023) (lf 16040911023))) (node (node (lf 6241345549) (lf 113254932398085) (lf 990893083829436472) (lf 6241345549)) (node (lf 103916399665325) (lf 927843783054671902) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526426865689) (lf 1144046255204073526) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443539636) (lf 1022424879364341808) (lf 16443539636) (lf 16443539636))) (node (node (lf 3825606697) (lf 1026919680013271092) (lf 882808892869345328) (lf 3825606697)) (node (lf 918844288368394372) (lf 783720901484331052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 963882478765523020) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 972865489838211084) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p37378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf129fdc16901114fe616493f78df20ac29fac14d02aa151a9f9c1f903714fc69e485a50d72148c2908231045a00c29f7c5b30bbd4fb607d819f010a14429bec70126f94fae3cb86fb0fb14fa63d783a311f54f163ca93c4a7634ec43ec48dd927e23729f3c8fd11854f9644f888ea7c721fc486c92912194d3e3d783a3269d4f8615d8288a7bf1ebc17083a106b522164ac88850f831eb43e0874906b54f764a5895b12b21efa9edcec312954f663d7838b269d4f5e9b686b8a7ab066c7a953598d864d629e9c94f11e94e869d0894ca7a323cc2ef537187661c0435c85a308de11b49b8837c917f256c45f53538c1e4d4a668ccd10dda33ac68a85cd16be33ec9e7c39d27514f363c586e70f7d4f2e07780d4a6e30bb49b853c98d661d7c2d253c7856e0f229e2c13906614f0e208863ea783066c8dd53bf8336463a9dec0ad07e212029ddc6ef0f894ee627a84d8a76f113c044537789b619843985297833a0dec94b82ed26ed4ed64018068833b1adc11c823b0339220e4788882a7671b4c39853b18eba0dd29d7c6e10f7d246e48d86a2a75b1b549c6c46b27194eae09c80cb03254ea63d5878d0f851fce3f9894ca74f08d435c53a58eba0df29c5d38b11b91f163d687c4a74702040428198a7431fcc47a85dea73f1bb43e2539d8f561b3415d87b727370f249ccc94d129e22529cbc6f7263923ee3c787c28fef1fdc47d53958226051a9c9c6e126ff1e3c3df45918ada151a2c6c6cd26fe1efa16ac58d010a1642168c2d500fe0b429c8c6d5070d4e3e37787ad0f1e0eb43e0538d8dee1ae29c5c93f12bd1ec63d687b1271321a49c3c7ad0f161b9c3e046438c1e190a9c2c46326c14e0e3b98cf2a7031b2c3ddc7730f754dfe43487b6a6fb0ecc3ec49178c26185c0f347fb8ff6245c351537b8f721a8c4a5895b122d4dde177846f26ed4de6051817526ef11b4018537588d2119401853738eca0f7605183dd023600c29b8c2ef00610a5614a82d6a6df0b0c387490b9216257a9b6c6150c2e00c29b5c78d0f7d4da64a988bb925222ea668ccd10f7d4d9e36184df08b202b423f53658e1e4d8e4a6894f1245248694e8920a6c31b6c98e535f8272152a9aec6e126b71eb43e0535985861c429abc23505614d5630886d9263921a69a389588ff31fe4434490b927e242a1a7c34f0d454d4e2088642a6a3243449488de99a31e3c668534f85c20d6a9a6c6950d421c4413e84bca697145c2a247bf8f5a1efa9a4c22105820a129a3c95b129521964948864a68b079437f81e8a687014c0f286ff25d9200e48f8802a6830f4c212429980a6192414c81e6863f010410281ab039d0c5618a8757063d4cfe07c81a0a67b014c103829503c902d601e825f01694cee088810f0ec94ce61738374a66f1be405e80b50da6026411b86b8a66b17dc2fa87368a9b15342a88764a66710cc21e91a6a66300fc0b08088a61b193c224930c8ca7184c32986b8a65f06ac0e681cb265b1df418c532b83560732994c319062a1df41088686a64f01541ec846308454c968c9843523354c8e36b86d30d094c8626883d908454a4e949931f0852109c26383d309494c7e221844509494a4e2689292a63b08bc35c531b8dfa4c6623186b8a61b014c9864129821a04a2000c00b000207ec0dc531782f20dcc98ac5a30d714c4e086816102514c4611586db261f119c35c530d83d200bc213455b8ac2156c3b2530b82ca065a984c445098e1442983c5ef260b1ca4289530380aa11240445301a37a1c2c8d952ff8fa245ca97ec6130f2e1d9297dc26525e14be6086830b02514bde97880b725eb1b6c13752f381e6065a978c03d0169210e4a48842a5d7014c97552ed840a4bb2977c165033d4bb602981ab03d14bae0f48019011122ae4a388aaa5d30e94973c0cb03214b963d6878f075e1f1a971c85d0f724b864a587fb110a24b41ad869d0e9d217634786950e9e0d6c498893f11111fd6085812e8a1f1eb41d4850f258d092e2db83f10eee02b4306862312061fd442e88b904964b7e3508480a5bb01f42c752db88da1092761c95b1109143e95c87c08a131424040850e97c73b0c5f152d989ba177a96bc2bb0791092e367824aa5ab072413852d38f5a0e9c37782210f8a4ae41af52d1866a0f1a967c2e706394b362b685da8c63184431852cb83660adc12352c988ce1692963c7ad075205bc962c21d06bd4ab64b283c9113b1fe444e4ec3a55a3b0a961d29d11e54b0609c818ea57f1edc34a835aa57b1dd436687b2a56b1eb495e48878f5a4ad43fd894b255e221c3f9895d257b1f0c3e2873d0d1a1eca957c35d0e864aba95dc7ad02de16cc95a87fb12961ed439e87430f860d7495cc95d256f253c44352b58f5a22144ac835d0e921f0a125c0ad04954ace16f835aa55b4ab476252b186820f1a956c5b325594abe1af86950f654ab676387830f5a4ab44a587fb12b21f0c1d78d72a55b1da476387ad0f694aae2278688a55320444a388c4923315e43d2434f929e24621a6c34f01060d32953c7690d961eca952c5750f0e4a8e3b783410f494a8615d86ef07360f143e0929f91264a764ad8958a5371b343db52998fee258a94bc5a50ec60dea94ac5a90a6906762d285210a4600c20cdc19b00fa0672949c3d908554a4622c841109711a0e03e808305b11a0634080870d05) (ReplayFast.packedGroup 6 0x16cc8c5493588a24c1a499c0552525092e367824a925b1ba494849298f5a5192461c60f1185249e3d69452923f1ebc959491d8092504a48dc7af2589245601c93f292131eac94d48fb8f5a23ea480c16125f10d7e3d7835e8c3f183430f463f8c1e18fa0ddc039037506f601c81bc837300e40dc43f580760fd21f9c03b07e50fde01d83f6815f00d4057413f809204fa09ec049027904ee024813a824b00dc09240cd808e0332068c04701a1033e02380ce83bf012c0ef41e1809607820eec04b03b90fe601d83f8837f00e40df41e38096078a20ac04d0829105e0268416882701342094419809a10623e1c7ad0f851906307864090b7253c42d482f929e20ba468c94f11a123f64a78900900b256c40248d992b62422465c95b11b121e64ad8878906b256c41a47ed923e1fb2453c91f114d214648f8850908f247c4234815923e2052457c91f1195229648f88ae913f24dc452484f926e213a413c937104d207649b881c90ef227c43b4861913e218241fc89f107d238647e88e091af23f446b48bd91fa22f241ec8fd107920ce47e8832920724a448d48f19252249a477c93f127921d649f887491a724fc46948a9927e240a448c8911151233644888ee916b224446648b3912222ca451c8f1122921be478886e90a723c4429484991e22122230c94908c11fae4a487ea90af252445147e9928e1fa2425c94710951d3e49a874e900f24cc3a74805925a1d3a351c91d0d45118645a84608453215c1144069900e01a23ffc80500d11ff63ff80688fe31ff403440138fe2004a3f6c7ed00251fbe3f780128fd71fac009488f911e227c4b2935aa73f1eb49cf435b8f5e0d6a1b1c7af06c50d763d7835c86c31ebc1b047b98f561ee23dbc7ab0f6d4a9e3d592a68c43183431046238c1a188a261c055098551660279458a8230144a0853cb809e4f2a8c0c6132301512e369944aa7f308ac9fc4299840e0a629a1c20526854d160299344816b03d405a534180aa4d029cac05127294dae376936aa6430154990532b840a4caa989c03f26254c36105930c825300fc09441e580a607920f3c05303cd07a602981e883db014c0f6442780aa109a215c0550855109602a842488470154211442980aa10a20f5c05303d5073602081cc817700f405d40b7807a02da1efc61507bd04be01f812e825700fc09540d7809e035a06dc04f01b5197e309865e8feb00fc3fa414380a2050a0a3c051028d0516028814481b3013c06c40d3809e034a06ac04f01a902e601e80b8817b00f405e412d807e04b20a0c051028104c601f81308c67184431946378c2218da32ec6130cb9196e309865a8cb3184c32c46578c26195a0e5c0410395074e02081d2839f01040e741d180820742200c04308010ffe02183fe880b010c20244038086100a203c043080d4af63d592bc8c6b184431a46398c2218e2262c04f0989508636a9420922f014c48b54658762514aa31c6cb1a61518623584d88fd31fa4009545f8be2163a8bdc0e922f55176069809d28b7027c35c52db8b26488490e879f23f52ffe96d82c105862ffa96dccbf0576317a1edc4270c2a0f6c3b2451f9fce42240bd90d88a3b147428f8030a53347648f9832721f1230e37386408f8f1eb437684bd0f8e4a6446144c581e21314a2c44c389864b6aa2cc09f01a9515e0278053055d515636481b7048d514e375878b0f8d514622c84dd097947b683b828123d9513e0b381a0a137427481484b5213544767fc909903024662875d193208a12d48ca5047a08e43ac0c3911ca89b44948798187209d512e37b84f50e6d511e30786eb0f26511aa24c771288b08849e9c3a7288925369e9894ca88f076c32054458dde494e3d59252a8871dc4a20c6c50f671eac3d9543f845e09c24bac397073a25d2a1ec7ab0d8a1dc43d9894d129e50ee44a83c690bf24a442f5439a39e431417b922ca86f3c2c76f943582f63cdaa19c5f1033d4a7e19983c6a37f4a7c1e3488187260b7419a860d0dd61e4c0ed91bf065619844408641113e2442a18c22127b11ed63d587b4a5670884959542fa1ca41040c39116a85b093c35c542ba146400c0bd9126a68f1bcc39952538f6622169a38884a49f493c92948c192522302a14c39b07222752927c61b249d509e7fb817b223150964ab889d07894e263d593890f650e7e17382db149e1ebc110839f06b54f8e9f1941ea7a34f441e15423843a4f62a10c03d00820b241158270a83f0b7419a832aa83b1ac439b486392b6218a7acc1b71eb150560f88f76a49b505403451e385260a6c1be51e18dea1f628dfc041008646fc8f1861b23c146063798658a2f349348e5861b247545360208043229a460430d9178a7a33b0c449495992b2256c9e8490592522412400c937100201a2277c4ef27ff4ffc034541b8ee21b14306831b036618843d99419920624fc4a8541791ca208e4a38822925f253c497874e950312d42a08a809037252440d541590161ffaa09c103027950460ae814090fb24fc43e4931927e24c43a74873929e21ca474c93711d120464a38810a81f0e441cb8d26a6a31e442a293510c7d5036463880b9292202aa05c0fb011150261f08534a80f4adc43d54058b12200e034880311d5500e1838382a7ff4ffc400540191d24ffe49b88c8908b24dc4224af195de2bc404453fda53e)) (q (ReplayFast.packedGroup 6 0x54bc14652bf8b3a19d42e785d12abe390c74b92bf02721e5441c88dd0b2239e2aafc675072a066c2e785990b3646743ea87d703363d4c2d3918f06ca0d9c3b286b90ece1aec3dc894d2abd55c69ca90e8aab7258c63095471da531864aa85a72ab631842de8e7b2702386a630c19b0fc62424a7e918f18c20dfc68952bf8cea4afc65f93a5876608d49d2937caadf38d495f8cb0aadb1da43da5513aa2639e474b8ecf2ad7145ca8c55698ee651f2ab3c37706f21d7435887d8aacb1b1ca995563846a0df2ab0c7830f85555609c87952aa9557e2ee955d1ca615e474a555d8aea15b473b555b873a553aa06d40d015d556636587b6aaaf044c0a1539d87324e72aaac3352aa70b7419655518732086c144554f92c625543e287c30d1a1cf43dc4da19b4213746c8554baa963b3aaa6c7832a4d552e2bc85dcaa9301f40955547aa8219d2aa2c6fd0f36108432b5543836e1de43105541875e23eaa9fc3b10f8554f61d893baaa771dcc3da55398d2a1ee2a9bc22b056154d611586b8aa670fc43114ce983920c72670cce109ba33a2a97d37d2a5e32c2a98c33b0f4954be0ea81db0cbe3a8aa96c1db27891a8e0658459051a1fe4351552b8ee654a63659526a8ff1df4a3f55278f72549643487c2aa471e6c3b255218efa18c2a8fc093006154763ba87b8aa371bb497255198272545e2b88546aa2b15c429a55138f2a1e2474a5511827210442a5550f82ae0502a86c2e706f5542e0e48632aa130b9c1bb550787423752a82c6bb0d71540e11d8378aa03198432c54ff856e0a22a7ec7750f6953ee10e93dea9f323bc3d2428981961bc414454f78ed21dcc73b54f5900a252aa79c2e1278953c604380830b2d514606586f128a11d3e3a785468b23145c2c854ef8ed251b2a76c6b704e50d76170835ca9d705740a254e98dae07329ebc07f010606629b9c7510eae1f6435883748f9f05dc0ba837327ad1f2e3e787cb26e64c72a73c2bb078953960b28352a9c71fdc4a154e180fa144aa6fc2e70631537626d85de84cf099c35c54db82b20502a31c51728c5536640d87fc9aab072436c86388ceb19d46aa94d78b8a1f7aa6ac77329a716e43da54d18e061ae2a67c5170a6935566aa8d7ca99b1e342b692c38f864b0c2ee54cb86d20ee2a64c44d0b29355633a8d550fc54aee1d492baa98f0b9c3b24d559ac2173c2d98d551ac23524a62c7730ada530ea5187b4a98308d41de42f391a623bc498853705e61e92a5fd3ff09d552f64ae87f30f7152ee36287710f7152e604e80daa96f08bc99c54ad812e4bc2920c783248151060e0826ea7eb25544198182a7e71dcc3c6856d11e534c61ce939e8ceb19d42e18d30a7171b343d95241873a1f0a69dc5750bb934c66b086751a9217342e88d551afe35ec3b68d7d0ada1e342d588f391e617725bad38b0a8d23ce47a88f30fe64a743dc8a2d8d1a1efa46ac9050c3d233e1f886c70eee145c29a88d5119e2414465861f0a8a28a633084090cad236e3fb93f28ceb35f46bd876916ea236c69d94ad1afe1bb43c187bf12c223044af88d311ba23bc4ae87f3296e19d4a208d6a922749042a090fe8ceb35ec2e08d551a76352430c87690c7628a451685710a2e1e843d28545086a4fd4101840d0cea244c45188570ffe030ca5c8d3108b2138425e54b98c3211c41fa85b90a6952de69d94ad1afe35ec6b08d7d0dda1e0c3df89630fee4fcc6a454b590d21ecaa59c1230a761ee4a58c8d712a952be0ea84090cbd52b66bd85c51ac2173c6aa857505aa52ae0cd91b6a9530f4c21154538b5e51b426e945312a9529e3d994a5a7b60d72a51c95529431fdc2ee549f8d8e15b43bb85170b520fc429a847d11762352a34c16f28d1527606590688e9f23843a7549ba36646b425a9052a8eb082c0f2547387e6224403454638ae2151246dc8db1af935ce26e83f124e1236e46d85c31ae651cc6aa88db1a7610446a48d730b8a35fc9e6895d0fe61dcca3185b90f7249f435d86cb126634c2a39c5c111b751cc2e894751a76236c6a4549991b224e246dcd731aaa10446bd8d610aea1da43c285ab0a2e151446d87f30f69525e8db91ad0a8243d21fec6d707fa18c2a4ac09b01a5524e3f9893aa6f711649bd549182b60502a47c6cb0b761ee2a46c76b0cca1e8aa45c23506e9522688f85412245521e04d80daa90b4cec0965483a37a46dc3cf9182a90319949b8c6c726e151fe0e48316a8fb1b343dc547b840607d446154739afe35846b994731af54a561f8856d0a2e1ddc94a5479827e51de41187f0a8eb35cc6bd85cf1ac235fca39cd49279a258c3fb8579278635f2a31c5a70b7a518c3dc54718f3e15129e5c09b279551be04d80d4a8db16bca35c6cb0f7124b626e892ca8d308843dc9467a7b60d7aa32c0f101b1517607d8198a8a71fdc2ed52cd8b564b329bdc7ab04424deaa0dc2150d09504e0898140a7e715e49e1c5ab0bb94eae3b685790f414dc61f8861ea6a315d43d0534d81de036299bc0c125f14cbe1e98426a60f04d409b92f98fd21fc297bc5710f414b8e2b685dca58b1eaca0d52bf872a4eaa959c23526e14abe378934c8b1b1eac2c652a18f564b8a94dc7ab257d4a4e027945ca523183c9a8495b807a4cda4a7c041265d252601e92f690bb1a4442e49478f564aba49fc7ad254124f63c893c2926f) (q (ReplayFast.packedGroup 6 0x47cad855b3901a02ba273d19b087e46541f6c1ad232e107421695b30b2d03fe0d69197083a10b407f919b264a10fc21d919523220f4c27383fe81ff0fb407f9191014e56c6ada911c87db03fc8c88437232a03c4822808b048a01841f681012b62211440680af08e213daad8c0ff232210dc8ca80f1208a0fb40078101048a107448a82f102590fb6122808b086e465420e806100ce04c4ad882f110562094424880b037e0fb405755b1835a465c20e8065085a04ac085810d21d2446c0bf8187233204f42fc853d0b1d03fe20e80ff01160234822911b01e2465421891932b6256de086812aab63029c88e880f885a0f4c1ff81ad232e10742de859681ff03fc0d69197083a10b4201840707a614068c98431232a139e280859681ff01fc122806100ce10b430c80ff08e202bc406880f108a22d40dd81a322b6107c2eb8501232a10c4ad884e723261c1c9dbc64f0d1103fe21683ff07a6464c07f8431208a03c48ca40ff885a0ffc01680a7056e02fc07f84f7814e06b48cb841d025644742fc85be883f06b48cb841d085a165a0d6c43d086646548c9841f01e241140d684c72b7906b621e9195083e03dc7fc80f1208a03f48b3807f08724644219919307a611048cd842d1e8a11c4242849309ee109431d86470c9e1ae48ad81ad2b7e068c8a884218c5a100a0d6c23f048a454431681ad0399107e20f90e908724644219919307a6015421e91950882466c20e842d1e8a4edc1058211042e08548ad915122ee459c0d18327084211c424a848509263fe412295b7208a132c21286470d72027406a55b780c2019c140808b2b6e0772210c3d30802131c21055bd8882466c21c91910866464c1e9842d080218b48a88619087a46540338425084218ec32780f701fa456c7fc916703460a04ade441f885a10f48ca8433232610e48c883d3083d56f612281df2b7a06eaadfc06100ce0a0404581df2b6f02bc405884c883f131c2b18422883b10b420e91970866464c21e919500fa11048cd841f098e56daaddc095016d1086212867b0a19107e20e919708724644219919307a610f48ca84412336019c2168f4507fe100c27986190c5a18a4211842522a218ec3cd864f22b6068c20f909902ae058499d90e922ee0c9c0f0884d108606f4178812e883f10748cb8439232210f48ca8491233212540c08ff8883b019c216815d02d2058c87491772132107421095bb232a10c421b843f232646448cd932f083e193c31d915b064e100c30c862d22a20bdc0d181bd03c256f64258840ab7756cc20e82d48b170c9c0d181e0884310742168421232a162c03e95bb2b661442addc4ff05a9162e03e95b30a1510862168431086e464ca549190883b01f4216858b084210742859195086210dc8c991912b730f4c1ff442182c610848c895b9232a124424a911cab7310c42a791928843162c03e8083085a10ec21784372336464c8ca84212b6f56dc2884421884213d4344441d885a56ec20e95b9232910762168431086e10748c955bb885a466c992843b083b10741ff9190ab73144cadbc7292339034604580d0ab6b10bc8c98437232a10e48cb854f0bf20b52ad9c603233956c621684b1086210f48c9919707a656be2a78422ab5b18a420155ab812603ac06a47c1a53a3b0c3e055a9912a224c95b929d0f811d163a2874b2b4f4d6c95cd2b906b5569610681cea6cb4d943dc55a38ee616ac3da53b780864edaad0c62d080d567e47787a2ab3b1e343e1559b8d1a4d6aaccc7890f0e3562acbd4190c3d56563a4835aab2703848b5559182c20c1c1aa558f8122033a276c0e3207d139e273806109d95636377822124a5562e0b0831c9f773eec7b9863d1f99562642487feab0f038cac2c7ff0cf3228c33c5583810a021c1a9557d80fe55f2ac0c6cd2aff1dcc3d954b38eea52caabec07d06a5556e0428352a65f110c997554b91de257aaa3c1a30371544e12d81cca1370b9c41cc37b29820dda3a0c7410bd220e43f14e2590d253f2630c1630261312e11783788e8320e462585e70bd616f42e185c118c21d04aad88e12a2619d26fdc8690f6d1d062d38675075e1e3c6fd954712c2257c4ae8963117623743f9883d0f6a1d043b98e251bde1b2c84d5547875e4ea26fdce532a5637ea630c5a71da639ec70d8e451d32318428b86cb107a22f4470909b88b219d43ca8395027254140c9818f0a9611fc87780bf081205ec0a28157213554163ca83950272064c25a854a989720e4abe8c4b1d56556c3fb85a72a95312e0cd85a72a0a463caa3890929fa312c1bf8cfeaa0b066c2cd88390b4e4efcabf85d51ea619d41d79541233a25741de83670fe61c0ca8287b6aaff17347a98675075e55048ce895d12c60ef41b283670fe61fdc3db87b50bbe1aec3b387690d72156c15491ad20a612d4720557d9072169c7698ead18c21fdc2ee8e7b0af23b42abdc8690f69551e4a5929d2a8d552eaa58e78aaf303cc05e557782b20512abac3c903060adc0538272aae71bf435c556f8dde4d6aaafc187208955563bd952f866a0b7495fc12305f520e62e288389d070e54aaa48398fce20e271ac37d05de051a41cc5cf0ba2169c95f8eab1d0619d41ca819b1cbe467428b87730f2a04e471a83950faa1f5c1d98cb12ade032c378883b107220dc43288dd0fe6152c3dc84090d2a) (ReplayFast.packedGroup 6 0x18542b484c70849592e7ec8fd10f3e3e82b24c6130c2e07a2b23c7d10fc958e67a796391e9959167db85311fa10b361668736ac87184430a84029147228c3ff56418c2618542a78426a7c71e4c1c9944703b64f8ab1fc4912c7b112c200563b864e3c7ab1cc5d91e9558de359875f0b4a3a8e01f8ea2ac6b3d8478d82f71f3958ce03a8077034158c60b08130ac5f01a444883f8ab6318443098e6f1cf6198c73a4f938c22185422684029eaf3d5c30d8f92a10703dc2855079841e073a82bc7790c360be222dc2c90e650f9e36383e708b61202751c10d012a4db2556c6e10f064d6a54fc77d1d45157e024855f206d200e401858294171a9435582b08cab10cc1e88531082e161445288ea8c5f0f4c201455f809a41ec2b1855e8acf229c475455f80964174026907b261a421c2b390830abe02140438443028641e4085902d0a622ab43cf835320d1157e2b39083009a41ec025905d261a421c0a3855f005a042c816862f0efa100c83c8531155a2a7c3cf861b20d20c3482b462f8abe012c82e95b120d21e7c5568a0b0a620bdc83c90570c5e100a2b3c04d20f6057422385928abf414c0ac804b20ba013483d8f070abe1954ae581408abf012c82e804d20f63c1ca6d802d005604540f4855f010e109a2afc55f0ace1d92b16c20903d158ae0858157028558a60d581caac4f03d4978562585da08e41ba54758cbe51d432b56238c720844318562189ca138c644561f8db609d2b0ec1630251575e3b595d6ac3703d407e84a8ac3303cc255561781da5252393c7270e3a1ae2b0ac0f9289d53e61cb88fb067653e44af561382ca0d52b08c78f26b5583e49c87a48e7752d43df47398e761a9439c560d8da613fc398493d8c1e24f2b05c18d20851d8e3b185990b4206741be535f88124d7ab04d38b26c64dbab03d4930f4158160ad8144ac0701f40a056018fe61ecaaffc5a1252d57f633687a0a637184c98d549987c2187a435c80b10d518fe3d094990c7d57ee9ad869b06b557e643a88ef12620becafbc5270f4957d63d195f391de24929b7c6c326dd57c6336870e86b31a741ac892eabdf19ec379873088e711cc12455ed8f3e14d2af5c44f080d57a616e8804abcf0cec1c593d12845579616183c4abc70e443e155e18dc2577e3c187beabbb11b420052c1875e4b02ae7d5cf12c14ab61ce92ad26b5576e17392cf062e058409555d98d7e1eda47ec8fd1245567eacf895eabab19b431095d50f45575e336861eabab23f449d48d591aa2502ae9d29d26b557462d987b6ab9f23c4387492192421efaa85c51b0ec93a8e36c950a8f7716ac3dd4be397c63a8aab9c42708464c9cab955cd8286572e08b81150ec9572604980eb25e202dcad580d32b8f118c3819150902f22cc40b55a1ab421fc2ae2c5312b87040c09244af8d4a1abc25444a7895e1aa425355c18946123c35c55bf85da08e41bd55bd82be04aaadac63d03bd56ce36c8632ab63056c104835090ab18f40ef841911662152ad0c84b03ba09e40695535806a039c3f846258c4a124c20045558c96155421347218d561adc25547158e421c5435c41d39016215c05783f9047e18640e944e7889e1b4c27353238efa18e298cc4490c9e4c8c98c8424a82322cc41653658a620f441f94cef823e0bdc298831b19dd4c96300819a90df1ffc43782c6a6130e148c752f981fa144a64ac13b001e0772649cc950ada324a8cdc4490851464e35286af095546468c885790aea30c28c8cc3b0ada310a8a8c6db2a6924d60b38594922b3b0c407c893078d2026043807f0a211fbe08994108a031afc9b24435886a200227bc08705ad13ce968939905171afc111c7750f65087e21f870b050a0a2c10f822301c64be220fc6a90d6e09ba1f6c48909361ae21f2c1fb007201240a693b4835b054c0818541027d0166216805922ce0f9407e9195086210dc8c9919107a60ffc0d69197083e1794216805922ce0f9407e9195086e464421f919b0862464c1e983ed01ea107623384aa87db189420143e580b2459c1f29191087610bc21b919b23264654396930907ca464421b9195035a17b48cb43e580b2459c20e804307da4654218843f2326466c10a93028627132c06b40598626464c218919500b23fe42179191092a03dc1f281ad232e24d48ce44e78c4a10021f2c42d23364c9421f843b232a464424a95b880b306b48cb841d085a01648cd9325087e10ec8ca919107a60ffc2a7858f09e6108a02cc05922a201040d69197083a10b410883e523225684210802307a6140404443e5885e464c189c1ad232e107421683130b250f8e08c8764862706b42a7919683770844015933b062603fe31581ce80b708140f24059883a203c84c80592b6e446a02cc24500ce139c07f880f213256c4105915b03460f9417881b9109206ecad99191086e4654030805b00b20234057847107c61fbc08084f687cb107409841bbab664644273824501fe203c84c95b10416456c0d18067101a2024422891503760bc41f2841d00b60164096812902021fa4046911aab67139c12280ff101e4264ad8820b22b6068c20e806100ce10b40958131005a043417883ff223606e4238808d108a56caad8c03f083a10b4044801f0255203e053811f223a56c48c881ad232e107421695b5232a10c44079192ab6b17e42cb55b1814e)))) (q (q (ReplayFast.packedGroup 6 0x5bccb8381e906a64a62b83c4550c76105c29e8592ade71154099807d02d247cc94c832503d207948fe863b0cf60a9420a905f096212d42869202a6cb10bc1a191fe835b42940a58049006e018c0d6920508aa0d0c8ff83d12de65944034889126ca18641fb8533240e179416a536580564d940e75651803e005cb2856f388aa01240318101003e005c29e813f10524ed4b28c0dd2e2e02229b2c2eb214a06b4902834323fe0f4422a814b020200ac7bd81cd0caa4ca431d868b0daa1bcc453853d05aa17b42f78736914f04fca0884168cab0bac22a8025003e005c01596f3061a1a1c28e9522868700b421041ad805600b40d6831f884247fa0d6c1ad104a206c0a583432b8a186417881ce8377052c0248063004a114c227920323fe54d49b2900480c700ac0f78067063e43e4b8391f303f6080c8e2920900c6112422a844f240248148ff81bb214a229c1788337039e18641a141bbae0e47cc101920903f647140fa91d903de00ac7bd81ba80c75c1c8f98203241207ec8e281f523b207bc0158f7b00c606eeb8781ba80c75c1c8f981f523b207bc015806303d10d0e29883d1035a59441fb4063805a5c1c8f981fb238a080c904842123fe42940fa91d9063e43e4031863b0c9e4804b8a9205114e15041a18654ae2b5c6cb8391f3040648240fd91c5005607bc0e78627039607d48ec801f2e2a09cc8b2971d82ce5032b8dc02d2e0e47cc0fd91c50406482421091ff214a07d48ec831f21f2019c031810105e20bac18c93290eaa18ec327811d24020f4445392052e3214f420b88ad10360494299859d240d5c662c9971782ce4592b8ac02b04560792b80c62d0d0d229e1e8806700c65c04ae285310c32207c45383f6ae2718ec0f45711a3b25c3e32681e8ae03150403380632b8a14c440c881f104222ac45388cd2e02160ab86c16522c95c2e01292f08acf159c2c157098c9e07a2b83c1ef29ca4592b82c1e523b15c0eb4c905eae03019c0f783d10826105c1f9863b09ba1a1c2299202adff113c20156df82d21154b6f8594adfb135406a56fb82f6401407996f9893e02dab79c16908aa164a18fc31f2de647caa05c01f002e112ca0556f788e25bd607980b6863f0c7c275c15922c90c7e101920903de00ac0fa91d903d2193c900802d03f647147bd864d2b960c7c21091ff07a20bc431d810b214a019c031810109d648142988125103222ac20b853d028913ae01681fb238a080c9048f7b03de00ac0fa91d903d21934ae5842123fe18ac199810b022a253c11f864f240211548b2801f002e0224345940d01da03ec383900520be480c25a84eaade7056c0f78352ade303cc97856ef81aa417a08bc47108ee02dc80240ff822e00acae582fd01fd5bb60f491d8add714c41ff91feadd30f4c22183feadcf10c420956e5842e0222b71c88310555b862238422adbf17bc90556ddab92417ab6dc09301d602dab6cc9a513460222b6bc60724155b5604a8948ada70434b4f4435809a10d2b68c017003e0222b67c015003a0222b66d33b02550bf618682fd0ec956be22884c72b5d5b2e02683d128e54c1622985fd26095b2610b8686ad8f0c1c98956c5812e026435c56c38c5a1002210c44f084158a61029628ad8312d406756bf830e0a0406656bd830e563ab5dc3d10c7a1052b5cc08b08ee02ba166c6d505995ade07592f0a81b00f4079808889d710dc07184770116503427556b5885e0f4420983f310ae22b2b59c38d123d5ac63b487b2ad5f0e4410e87c0853f1e3c1cb833527fa4d6a149c293053e1ae29b2c42d010222849b28471016d5ab62a0813c817303dc244809901715aae12280aead5301f404285110da6142a9dbc083010a4edab53c5eb03310c7e315831ead4b214c0f056a38aba045c0a156a189a65162b4fc16302555a7626a8422a5bb020496e569b8baa11ac2d241bd83e2068c0de569989aa51bab4bc03b08724ed2b4ac09101995a4e137827501ea02dab40c5411e6559e604d936caceb59d4b408318accb1c2c7a5541582ae3c7a733c6691ccd38460a581030275341e3098d072cca0fc470b8d098cc63842683c66d0cca383c1f88e709a0b18443098d051a1219a46834f61acf250547b056918e561a02b47c0eb0126034ab46c041007a09d2b44c6b50ec2184430b875304e609bc7519688ab4b184430b95a4ad17058c2cb56898632073ab43c6110c2a59ca0abc157021604aab40d68102be4cfc139568581f2597e0af81a09a1b597c6865683864e332ab40c6012cff057c07981a0acfb184c308955b842e556c343567b893202daac5c34d2b160d4ab3cc1fd03ee3d52ac4d589037d59deaa59386aceb059430081a101f203cc1395673893e1012727ce4f1ca959c600e806d016d59be1859078acdb0584b35c21306a53d967b28f8903e63dda7b2c20103ee3d92b20c4472c8159a622385969e273c4c2a08f0886c3240c44583609f5b01fc03e83549e233c442988facaccf057c09856658c22184c73b8e739cd6198c73956639be237b43328deaacc304f4a0b8582acbf198c687565d81be4ed2b2dc10d025d5966094806f1d45333e19d8cceacaf112cb2150798c22185c83c5655804a02dab29c61b1e8d59464538828ac9f05a41aa4f2b809a01247954e51816e00940964e4f8c22184c72886651c9d59363ac875f0c26) (q (ReplayFast.packedGroup 6 0x2142a745818182105a2a7c0dd22ca14762fa8198893b3dec2a79202891711142658422882b1054222920301ce038c802905f088f1354ad54117a9ca47ca060c63b0c7a5bb2054d0f9009200449048277240a110403290a5006e018c0158117240215048b280a923fe030406e80f301da03ec21a87f1200a417c9018813115612d4068841904f218f4b8240a984ee4814008920908820194852803707a21954b2891c501525712060c011241209dc902844100ca42940318025005a0304901940b089605948f9879f054240140c092070bfe1244b7585130802161438386190cf223b2150c495016d03060128197010a030480296f90a3a481a060c011241209dc902816523e61e7c042804908820194852803700c60404015802d1ef6039c0c09535276a481c41188eb027e161406083252dd64d140f291fd0916127415086b8822f43e4012844701021114221920323fe045c2ab8277240a42942988049002248242208065006e018c01593b50ffa207c42b95c50ab30fe417886190c36073c8e245579ef6153e07380e32dba4012223d165088e14f487c851d09f6481a28ec0490022482413b920508820194852803700c60404012801f00563dec2968181200a5724a0680f320be059497880b723e61e7c2c288e511d6208c9da813f01c60304901934503ca12248a84447a1f20124008920904ee48142208065214a00dc0318025005a108c258844710022324263920322ca13ec90381810bb24014b7b84e889f717ac0cd4447805a105621184c72d3a480c071905e84ef09dc8b242fd81ee59ea13bc5f1033506ee22381670a9e517a032d0a5029643e4089912b00ca05ec80240ff88a20bf2032d0a5029643e408a815123e6054c902916500ba01940a480112412009400f802b01e65034223844d08a248048ff920307a206b4b7b80ff115a22ac42b88c507ea0fcc27486190c3614cc2eb91c5240e482c0e781cd2dea128c18682552ce903fe1e896bb082a5c4c8ec40c182b2059494c40118182471485280110242048c8b280ff200a05ec0c0912b240e044c08d811921f206ec13b92050bf60c7e0b3859684ef06ec024803700c600ac0168f7b0a625bac8ff84910806480c30c862901ce10f43b287fd108606f4b8840ff804a007c07980b701fe4814298852d23fe127c90340ff88aa5c72008d165214a03fc1a190f90182471427d90050302481c00896d104ee0c7c902427781f6480c06e814b009200dc0318101087a4ed440f812501530bc417b961323e5004685280c101fe0d0c87c84fb200a0604903814b0092471401b8063020200ac0b38165240a47cc18a82f7024a207c42380a90372551c00891d904ee5c24900427788665942054c063015202b49da9697087a47fc90184910bfe337c2c08ce284db09b4355827689f7052c8e280630202009400f802b281a03cc9788165129208fc8f9822b05ee049440f88472a8e5c121a1c01f022644ac0bd9165200a0564a0640ff810210b4224845308aa113c9009203240a47fc0a981bb01fe43e20ddc455240a113c8ff844924020f442299203085a02040128541037622acb7381ad896212d4b7740ff806e018c0128f7b022644ac0bd90052b9202dc82f847109f50306852803700c6009400f8f7b018243e4089912b035a45940ac80ff068605ec0be9005240e503407995c9016e1264b7d844920be11c490191ff240213ee07196ca86870564016842123fe14c42999205240e115418fc5fb0b2d03fe7bd815302a248148f980ff0ab25b7a189d6fd20bd06b606090f9005a10b49b29201068647fc21c8437240a480c0ae85572da2108c27d858e818300b40d69201068647fc0608439086e4814ad7920285fb059c07d96d0818306b4900834323fe1124852814b009200dc031801f005600b40608555062601f406e8801101a0bf48b2940d01f603b4802920320be5ae411f81cb039a0bac99642fd804a007c00b802b1ef65b7c28e82fd06a10c4e00b9717260503060d69201068647fc22490a50056481429880c10c3218ac0e5831f23e64ca431386190a6211240a58049006e018c0808025005a3dec98283f91142215c448882311ce1ff441095c50626095405b95730a7a04fc19c85848627401413980e701be08ac901831320bd4c160128471016e401423d8477240e480c982920aa65314c40a58049006e018c00f80dd00d2224499483f8863f1864224814b009200dc031801f2e0e01a444883f9063e4ca68b2807d281a03ec802847724050c7e00b831e8c57030431590a5035a48041a191ff0296012401b8063002e0bc417595c50632207cb7993b4818306b4900834323fe1124852814b009204cc01b8063020200ac0e782f105d6571440c881f1046212c9da80dd2e0e4ca418c863b0c9e1d548ec9299023a04ec0f180c12e055c1e00b96f381ba0c7eb869302835b42940169365035a481418f86558a82052c024803700c60404012802b07a214c4b2895c505e2073c30c83f71142215c45588230caa1ff2b28c5410092018c08080251032207c4558823276a195620996ad01ba12c406196ee835b4d940d690a50296012401b806300563dec22a834323fe0f44b2887f12de622ac0e782eb0caa4ca431d84170a7a5c62b79c61907a2052c0248133006e018c01587f100d222ac44883f508e2) (ReplayFast.packedGroup 6 0x1b8435e8aad0cda573ab79c22128864f6c9ec56ef8cca511ab76c7b312963b0c1c8878f27b21a6cb6e56eb84561b5435c56e78892108ab71c7b32dbf21a4aa053978daa11ac9cb454f8dde032c2a7935aabeb57d43875455875a5b2caa58aac90c3086c15e92bd28aa21844ab56dda96a4d6a48fc22327b6247a733c66d1ccd5b2e19c87890f451a8e37886a2a60f0124983531984164c62a5ec6bf2979533e35f94ce8acf10e42b356bf885e5b2a080c14d02015a263539688a9f31e0ca7c54c58b565312a8cc7952a310f6e02a83da911f1e3c44755ff80fa56da450c773114119e635f86788c571afc31544198f06106234fc0912d7d0d6634f8358aad71664aff47458d2e1d124a7c7952ad50816102894eaceb0b84b3a52c1829e4b02008c0e300215aae07296aaad7710ecb5d56ad829e5ab2b5cc0e32d715b5e2d98414ada317dc0cd44eb88da13aaae2c14f2b8956d60fb95b4a91b1e14a4656c3889a164a982c21126091896229862489931124264423188d208c2b60c44f2d855ade1059708aa8f07c4aa355d78d7a575a49ec6e9127957be36895ee81a3037c0685513841a544aac9c0e32b2513b607484eca8f71e2ca3d48c38f16230a48ec14b1239240601f8900ad2f024cb5b567b82be56da2afc0470abd18be221862e9aab1df46aa54a9888652a2261c44509854d0e0d59342a683110c9a0532b80824caa447c3a3111e4d3ab3ac21d07460d6ab08c2c1284a0a2aa5ed4bd2c21429617590a4a99f52d4b08468f8d1e397c35f8e62a5cf0cec3d15151a2a212341384691871a4f44b59467fa7ca255c3da43fd8cfe0ff2347d6970d1e399437a86911cc61b143658e5b1bd218442339151193e533c6a14691ad2e1a3c73286f51cc61b143658e5b1bd2119c9aa468f8d1e36a4b3a83912cf51a3e3478de90d96398a347ce612d2e08bc73186c51cb618447bd8e230d221a3c3468a9b15321da43c187bf12be25744b187f3107a1ed42d3846726aa1be464f92e7252e16941bf851519da24c416e8d42a5cf0e6c0b592e717695a5e61986cd1cc55a2e19d8d42acf759443c78d42aceb0b846a156518d1a1a54ad355af89321cdaad6c0cb0de20ec49ad896110ca2304ab9c28d0d421302a67cda91cc2517e11093d91d86224c1c6940b86760f1a9fdc21327f5501e229872d042a1a2a476c5d911d94d9621e80e90fe14cb607b80bca65311142638428a60b113cb8052c18a82042409f52a98092053c40052918dee0b5a904c0f1099e51ba900c70309b147fe36a8734a3b303d421851c581de5252895d2a909d1191e2a682d48147028c05086b88993191c2648424854303dc15050a585d200c202dc1ab00b53dee37b846319c71b4c35c494982ea00c2198c2e10662501c1ad48ed886e14ac23a85678ace0fca462c293115b03bc94948a18b6a533a42ac45908f9211e2bc85ab0f4a1d1c29a467985864e2c32ad3630e2118ae160870e8c53111421242b382be065a155c2b30d620aaa313c5a50a3617522c0d2c1107e259497243e387c612922a7c54f03211566076946e8aaf5a8caab85a48aab5504960854f907a258a088c15f025656dc08885a489d700a4016852102f2169224ec0f30863025497844198ed21cea118c0b30462029220ac5bb0b7237a21f1c6db25e2129a1a1c6f30cad0c4e0db91c484ef1044332929083774ed44758586835b1e7c17b8cfa8237035406984b104f2215208bc8132d2904061a496e3027503fe2f8918e8183046c1f140a984aa1ae2002d165000a0196041807f032d018e1f680b6800b00148b2401181225b02002c0110222043c00f802d1ef6057c0329203000a5b44a06900500c610fc21b843d086248248ff9205240256b42aa876480c70434895810b21f203b482f8187011a00d406e804900c602a490096c102fe204c9038801029e48142fd968a81530434895810b21f2061c01a804900c6040401681bb240a053c3f888111046563c09e84b10a7a108a002c0050102597c0084005800a5b5c9024005885a020403292030022057c08590f9009204348958063004a00b40a7800524021124221920923fe00ec05480c10a7a10549da88eb01fe06642eb85eb0b1214ac90340ff8f3e045a060c03b021643e40a7804900c6040409e88290aae4ed2054c18706250016008810b21f2053c216808100ca480c086912b020200940158541035a47fc22792090152001407f88ab10465ab40c3905f01820354258841881ff042c87c814f085a03fa054c01100ca480c0d691ff089e482408590f90a82053c216808102be0124031802501522394a9a90052df2481c2ec84eb0b0d06b608590f90a8210b4040802507a209dc45581ad082509de01d810b21f2053c07fc04900c6155c3f840658022057c08590f90092018c00f801701fe03eca059205011247fc0a7842d08a6111401d9209240215041e880a911421fc4032852b240e17fc0cc40a9805622ac2c04065804a0fcc23880b701564012008c025214a02a4089912b22ca09dc90280110a6247fc29696fb240d00468b2849d0152044c8958011241209dc902844100ca429401b8063020200940158f7b068605ec0be8081200a481cb7a95c92df211c482f91ff008e4ed43fe881f10ae156409244eb8f3e0d4c8f9449d81ba02a400f8017093a13ac044449d893a))) (q (ReplayFast.packedGroup 6 0x22244779236ac4700bc1fd9622a5ef1db497b575382465d4cba5c76d2e95545628b9514af231c0c23586b8af1f0b7c95f578d88ce17cc25252f78f0e4bdabc5c08501061a2abc4c85f04915e1e26f870c91fb1b8c33686bd07e2137caeb88fd0e195e16914963121855e0e301860923695e062b88e96aa03219447882850e1e0754a8053d184420b049e8835aae931bec3cb8658abf315c429b55f78eda57e291cc44d07fd48deafb8930a16f48dc85b9238a2a31aa435b827487ab08ac1ea86db045618446aa81c922a10f5630886d91aaa0f54674572b85860f22af8c91506b9545e020803d04d94c3e0ea8658a4574c8c45e8632a41b00a40168178a00f0f5c45e4f998f0e545a674cd55153e22f622783fe9137118c25548798d7a57c243bc77d19d120be3c48d848e434b9c6c241c7a9ae1f6c76a876d17ea1c8415b81c71a320d046c2834d072a1e2416e83c5112e224c43a88ef05f61e94293852d0bd23e620e3d4d70fb6071c39082b7046a3b543b682e7105e48341be482fa9ae1f6c0e387210e4a1be411a8b23163e05dc0ba936d26291c86a6b87db17ea3b543908d19068236141ca82dd2e911c86a6b87db038e08d476a876d05ce1c841be8d8507120cec3c483c7112e23bcbc04721a9ae1f6c0e386f9046a3b545918b1f02d605dc0ba936d10e238842db8721105e319c05d80ad117a403c3008ff48e4308d437c88711c4216dc199872118ce02b40c1883311365cac1e348718da64c3a390c7212e0e16dc710482f846a22f4390c6d506fe09ccb9580a7078e060c4178894838f535c3ed8ed5038e34646638d8502460d043b683930f120b7417d887110ee21e44a2941f25ce1e940ea81db0cc215c47668e9f040b1e6c8c041c7a9ae1f6c66382e7200e071cbb68c67040a1cbc9158e212f061c841be5783a9ae1f6c63382bb1daa1db4906d20d112e3614477833b0f125e063d285712e9b170474f47218476589c2f48720a457086c15d912d10be22645fa91f387320f22102d4d70fb6319c15d820523e62fd2906c389245547cea6b87db18ce086c15d83990792226442f88650512392c37b912d1c421b4c23191f30d720d9c90691670c0204428f9c5f71e7d44b605686cf04910816a6b87db23e63b520e3d4d70fb6401c66381c70e4a1c6cba68c6723b25dd41028369225948ae45e83c4a25b331c5fa91c52e7a5e0a102d4d70fb6331c80381c72e9a5dd4adb872b0e360b9c76a8315063244b410281c50ea219647608ecd1b0a199419d922aaeeb020c03e82ceae9b535cbba94b6ad135a4c0e093790f9d071ea6b87db038e0dfc1b4974c838f535c3ed8ed5038e319c15d91f3a3e622f619d8d84838f0b9c3b68b23045e1b54a3f96fb04e63b040e39689117a3dec72586f12e0e17043798e9f1d9a5dde28b857104ed22f605381b31d8238842db86c707e2188c48385c3117a392c22c8480a25b0c5418c820d0efa0732803c2e729ae1f6c6639777296e5e041be837704760c1c8038213059e589c07c8bf50732429e88d909902f63fe2803c2e706ee0c1c1be823b29ae1f6ca5b8c6705763614abe839325e2429c896817b200d48361cc91670c024832bc0d4d70fb65ddca5b8cc72f02084cabe82ceaf070e647a291851ff241141b780ad01961ae471084631c955e06a6b94b70fb65d3663382bb1b0a0e4cba6577f8ae23a7abbec6d126455dee3678902aef3084c1675777a9ae5dd63ed83bcaee706048c55237a47214b42999236ae931decba4577197da0b045a950b7a16614ac85b576f82c256dabb6c22f05ce0dfc1bd54b786fe52da669ccd31a2a0cd46c04cd38676334abb5d30b00fe5392bb4c3b32ecf08d41bc57658cda3b22bb1c33b1ab1128624684a10d71558e1d99562aec3225c1e355d58d7a5752bafd6c5016d5a4eb49809504e90f561ea86b8aebb03d405e575b877a0df2bacc6a50d5e1292babc3d508095d56372870eaea724ec43982faaea30714018574f87aa0ffaba6d1670c0259ec90648b580d222d4274520f810202140cb520da41e429c8b3852d0c0e4832672ce1f06823392ba5c7870ae21e92ba4c12305f60f1c4398894ae735ce468b83351b055d1e10481e6ae8b03dc218574389b6129aba0c2ad05561c0ca37573f8d065cf607c8196ae77085416c4f9ba2fa0f048b64f999f363e6440252478cd23ada91cd247217214c491c573986820cec66a573784e65b6ca9b573581fa0b62b99c57119f95cc601480d498ef31dc1c9839516a531de5bc839918ed334e1a08cd2ae5f0d4c18d572d81de0b62b11c6392c46072a321c90d0c855cae5fa83951b095ca63c1878d1ca95c9e04a80baae4b1b5439b572386560a14a20c86510fd08b61169440ae431984387571f846a4ce2b8ec2c12b9d5c6e3b8971b2be65c3ab8dc66d0c555c663c7929d1d864d6c34d93d8ae2f119c36987ceae2b1e0c3c78d4aae270adc39c57118d8a1dc4310570f8cda4b9ab86c7830ed2225444987f3253a566c3d948438c42187c3d187a1068a0d1c21c81b910860afe3fe82bf079118ae372862aae131b6c25652e78f124b9ab83c46726c15c160208079007e01dc1a98314ae07184c552936cae031af4336890511e2575c23a870ca7bf1ecc9ed93deadfb4adc1b156fb8daa08bc13756f78cda567c556436184421bac3d78360ab9f) (q (ReplayFast.packedGroup 6 0x1f6ca6a81712f2e1be44a9890506ae1dcc36a82c9057e19c42fe87350cc24dc49344671857e05c4a6b82c90df2071c3ed94d512a223bc2dc85c12f8615c497b86612f0647fa15fc17129ae071c59087db29aa5e5c4ab889d12a624141e382c904561b5436586f906ae1dcc1c493f92e6e5b6c1c1827107aa06ccbd94171838e535c3ed8b2129aa255c44e874b19220e340b892d7184905c659081c729ae1f6c3a58c91071a53544a58ec304420d6c17187490e9a1fb40b981711d1e339453b8a73068a0d1c1a08957113a254447788d312a624142dc83570ee608fc6748e0d0d8a210c3cf86710a6a0fa415f474b8bd2535c3ed8b21038e16e4a6a894b1d863e641ab83850ee6170c2e0874b254f15c42f7925e9f3317a47cc5269ae7233a46b84f99a9ae071c74787db164253544a58ec312a2234c4a989050b720d5c3b985c30b821d2c28b85712bda49a41c68f98a4d35f046748cb89f330d5c1dd85ef24d13a3e0e394d70fb62c84a6a894b1d863a3c648822127b234d2747c1c729ae1f6c59094d512a223bcba5894b1d8616e43b985c30b821d2e6578e33071a1d2c9bd4dbd8a2e3e62590c1c70ee6535c3ed8b210b721ed44a888ef2fae36f2590d4d72f7e1be411a8b211d1e13fc36985bd08ce5e3443884ab0c2a18449e496ff23b21cd2747c5e9038e1dcca6b87db16424a9c4a888ef11a6254c48285b91d1e0cec2e097c31a6a5ce428b857125ee57b445086611ae20f84a904e8f838e1dcca6b87db16424a9c4ab889d2f7e08d474797ab2fc30e241e34e8f9642535c3ed97bf0df208d40e385b90ee64a9c4a888ef2e963a3c2d185c10d72380462393c9015a5c9c77a4e8f838e1dcca6b87db254e2544477974b12a622ec35d86d10b823a3c7008c4707e202b424084592fbf170c71957dd8c2a5bfa590d4d72f7e0b2436a86f90fb6071c3b985b92aea53544a8887511de5ce459085fd23fe198497387a319aa1d2495f57db89fe5f6636997d58b7a1072bdfd4d70fb65efcbea97d7867634a2beac1c729ae1f6cbdf87730b721ed44a888ef1b7b5d2c2e08dbcaf7f535c3ed81c70ee65f54bdf84ff0da616f423385c12f1a12ac1f080a70b721ed44a888d32a2a311cbe98caeaf7f535c3ed97d5038e1dcc953895310be5f5c19d8c1518f25efc69a57d7838e1dcca6b87db2faa4a9c4a888ef12a6217cba585c1188e3804bdf8caeafab17a4a6b87db038e1b54aba97390b7255d4a6a895111de2c86ba585c119fa048c5905575845e1dcca5b976d06fe0e240b585b90f6a25544ab8833113a55d2be9c6cd27160aec10d97d1af12254a953d38b254e309215fc7eb057d5f3e3d0852b0c3d5e5e1c59796abdb4dc41f895ecaf9b1b4439a92cba59618ca7d7c57125ee3ebc29a54e78726539abe5c6f907795f26b4b84d8af8f029c0c157c598ca4b5c66257c39d3a0cec6ad57c198d20d0466257bf84360aec89657bdad8a02eaa90c6d12a415eeeb748630af730cec97383c50cc20adc39a52e182de060a42ec7ab07160b843ca885d25c21eca950c2e10ee64a82bdac22f070d33a6bda8ce8af6f42943b257b58bd213aabd9d5331ae15ec60b785048e971a743a5835aa543145c95057af8bd217dc8c557ad872628f2bd5c37d06f20b9c1c357a9af4a4662bd3c17b20015e961b4918aaf470fc442a57a1aa5e28f27d7c66107c218c2788cf111f5d5e7e0a88536af3b0ef4a5b579ba7b64e2abccc45912055e5e4ab889d28154dee36586f126f54a863ca92a0af2b1e8429295d6af27014c02a865eaf1f1adc1385785a18e2782af3c1dd10a3214441455e5872a0f1a91bc33b2e952d3e1a0974a966f2cdc15d8b4ea4531e249145231878e4e643da522985ba57da903c3990511190636f86690f0a19028fcd38b27325792863c6d90c6942e61e09198a15700dc01d853a9f6319a43c287a29f531b5c31a41c78b8a071c76a4b21ae720d3485c966722fd2c7603e965492b74cec09743598b863922119c237046600c2112c4df10a9071e2e28b1d1642071c6ed835904491fb61c6822106bd0ff63be83fc86b30d642e287df038e1fb46ed49158d92187a3f6cd85056e1b4c27f876d06760e2c4ad8cc70df23ea439a451986825e3a282c38b06b90d662e28b1d1642071c6ed8505044b36143b6833b0f120b841c583c5112e225443e88ef256e0cb43d2974b27b20d742bf8225044e05bc0b88359027a14643f688288a0b14140e385c51bb61f7c2fe8d850eda0cec1c589151f5319849738f87928a22741e349158eda256c66386f907160cec15b91ff18ce2454a11495b87160b843c4833b056e088415d93d918ce222443e88ef06564b9c0ed86611d9a1bcc8ff4505838e171471085051a320d044ad45058b8a388428285c50fbe071c6ed87af0eda361419d878905c20e2caf38c670b6e0f147d88897059223bc9038f8723f21e9449883070a4e42aa282c1c70b8a141468c83411c42256e1c185b702465e1246ac5c11d3114162e28e210b6e071c6ed87df1b0a0cec7d8850518ce0e140568fa924524054abe895a8a0b17143ef81c71bb638842db8fb10df2361415b83d50b8a38842db87df0eda3b041f886c70a0a235497345058df20adc33091ff0c12141420391a29f6336141c582e10f120cec3d7876d076e331c7d892512462088418393d9218e) (ReplayFast.packedGroup 6 0x572c0a346438c86237abf9d46b10d24daabf8c5b92fd9583e2dc92a099cb3394b0757e78da25f9abf7c4530a155fb637094bcaef70874ac093db06b55c4e22c977aa9031db4a4056f58c261a047ec4faf8a2e3ebaa97c0952de944b637b84f52a5e18bc2524483815a0fc436489051176217c9b88483225a198426d9712ab4f0e9c37782212b4d5fae0518178af2b19b430687830f5a1db44b0895f120a23bcbca8930afd302fc15a57e78cf61ccabf2c6f108b21feabf1c5b929f95f5e3588272af931b44318559bab361ee2935c57124d50fee1fd83deabf74a7476195faaf8b1bb43df48c38cca230abe1c6d504e55efe3329542a7a7087436693d294531e1c2b8851711ba23bc2a28a2925ed339e4a894ba99bf339c66f55518b6a51aa5e1c3b9230902be057819b0b7e5544bdf82d517865f062b891b4af7f16fc0cd85cf0fc246eabdac16f0fd95ece93092650f3e48b2807c19b230533febc1900e99cf33fc26f8ce6af0702ecb9380990b495d46996975d0e6d5cde3cc8764add70e74a9355f9a7b6246aafbc3410f0624fa917cf9b245d57b6021803f216d1d2e539874aabd7066c8ba55e990ca481aaa8c4150b6e3812a82c041007e0c72a45c6cd2dd94a9e19d95749f47173c6da4f99873655ba420c2bb2aa10b9617282e30fd221040dc4dc9abd6101c22587309a074354946853124e931c607992ee989f257c47d40afabd21e0c6e48c4f069a11fc05787e11f3e3e847d1876d245a31c41cb83872e0e1b749ad895f12ba48a43f994d31a0531c6af48c4f16de0e74a454c4fabd2313c1cb839d16dd313e05787e12bd237246388c4f1acb0dfc9df4c4f981a313c6b0c33b2a41357e91583bc98e357a43c1876d18e2357c19d87831ac21b84a908eaa9ac346fc9ad4d5f9aca54146b04c71815e1f8423395e90f0637243b686d318e20cec49f8d5f196a534cb86915512a21b7495388ef09ea3e626afd22b1f4255f49778f5298e335942dc86cd22aa1ec43778d5f18e2184c91555e9815e359c759833b0eda534c4ab889d2bca2f626e4c76d1b9257b4690833b2bee57a46da55f7872e17346ce8b85237e546aaf8c6ed26b557b66e495ed101f0cec1c89719101d57b66e48d6507221db4a69894b253a5582af4c57129f1575eb2896ec9b9302bc6e48d6706762f64abac38b02de57c2119d3c904661692a98c94b253a2ab2a97c4f52f92226aa90d70d078d54163709154a54f1bbc95354e78dc21afcb6e54d78cda575c29587a0a9171e0c3b687c312ba25943f9889d29a64ac468153a7aba6252a3a2c6f926211a761c887830f5a0d0416f869d2bee22244af95fa8d3b1a743a2537b8dc21062953c6ed192d48c6377839b2af64d6a915c6f9274d47ce93092590a6243128aac6cd2db93e1e37c96ea996f0e441c68cb69d0f081c1674dc78e024e9a6a8c89d23e533660bb817526d902be05785cf0fce0b540cd8d5117873a1c66c8bc289ef020427b4dbf8e024c42290c16f0a41089eafb8950815f02bc2e782d5044e3a1c2b894aa844f173c6df876d044d36fe05785cf05aa066c66c8d518ae246da66cc76d1aa232a62dc833b068b0e5491840af815e2f5c0cd80af0dea1db42e782d51d0e15c47a683451b8e21c411a8cb523120e641b39196868b2c846b240af815e119c36986f50eda066c2e783450b721ed44a888ef19b20d3423f91751e824c741c34519af6a0df21a2c2d503361db41ab83830b721ed48c489510ae221d428c40af8eda173c05782278b721ed44a888ef254d02be2e786f50e0e11c43b6819b0b721ed44a8894b12aa255c46988dd11de3b0c419889d015e089c173819b0dea1f44a5b8345046a558c438886b8b3a3d3a1a2c2d5195215c44a7922b232d089e16a876d1b6a145c2b892f71e9a462429a8871070a0f846aa82531b7e186c8aa40af871e05bc97083c707920d1407285210fda246c11382c710d602ba654cd51187e3e1c65452a78eda2f0c2b881c716dd33e61b786b88a33146467c467f844219fc9ec52698cf61cd2915c39918e13e66bdc83c5057631c266ccdb5169e3362291c51710b914861c7835e8467148429182330d71226e36984f511353e1e19d94e69d1f13d423184a896430cec1c58f87038d178e59085e29c1b071c672893899d30ecca454ce58f1257a2667c6fb0cad32461609754964323c447c4a7785821b943884a738086010431c4843872a0f2a3a5d751245511fe1a08cce838f1e24a984171838e1dcca6b87db02e211fc27f86d30b7a119c2e084a509563a741f080a70a2e16e43da895112aa255c4698833113a14ec0918d170e9637649708bf28e9713fc2de86d308ce12ac0538b171636210c0ce976d2f564f241c488710df25f1223fd4d702e21f6c0e3847f1bb21dcc2e08e9d0a2e21746c1447f838e1dcc0b894d70fb6387c36585b50f72252c41a895111ba254c45d874b18ca02b46c18bf30b82170c74e8e490a2e1164a82847e908705ac0c1474b8ee6387c36585b50f72254443a86d52aea345ca978d8282e3535c3ed81c7164205c427f85bd0da6119c25580a7094a0f843b994d512a2255446988330b724b84a8a85c1179d05c60e38b2129ae1f6ca6a979702e234d2338c5172bf105c62f48b2106ae071c0b8838529ae1f6ca6a97970b724a9c15fc5c11ab505c60e38b2129ae))))) (q (q (q (ReplayFast.packedGroup 6 0x575a650c1710fcd313e3be83451cd6212cad185c51d410d163be83450ece212c6a28c4f1cde2edcc4a88950fe61ed42d98cfe989f0d143be8c4f194235141c9884b0f121d9c3de880f0dde36ac8aa979d186962763f693db2d61626e37c8870989f1df442583451a8a313c7379899872e3582627c3450efa351419d8c4f19ff171472d4c4f8efa2a8454e884b0ece1d5c3aa87530ea2175c6278dab0766558c674937d256652dc2ce83090fce1b4c61a8cff1bd5313ec2e88952bca2eda46dc89d31290d161a2884b11b623cc05748db91b6535442548db8efa0d144a5929d0f061efc3e186ed0b86313a1a2c8db015e17141a258978d7e1eea1a2c77d1ae20cec4258767068a2f82b44c3732d11625619d95e4abf357e4ac048858dde08841d3888529a94dcea499550868b16e41a24e8da6e60c24919466b8da648aa320c7850c8221bc335857d0f4139b62de92c899fb25743f994d4989f0e5c69c49198b5660e41cb959a91b7212c48c88db12a9246642585ab0ece1ed2425c77d1d7a39b462780af1ade39b42bc8cfd12311906320866903ba212c9b24c4f8efa2f7c3be85c51d8235bc1d78ebd1cda313c2e08e8cb12725844af890511de36b212ecc130b820972c3ec2e11b01567e28b878d05c224baa6bc7832b3e5782738ce691cee19947384e739cce39ca961ce791cfa19b47364dcf92a623c43154dc191de4b9c6a64db78f7a05c2451c6690cc63af2121c243090119de451867697132e246e64dad8f06535a6cfc39d258523ce2d587730af21e0c4794b899b5a61f46e085ab0ee61ed4c498db712964a745c485cf0b9a367c6988dceb12761f46e094c51b5961f62e28dcf0b8236dc6d685c31b3e4dac4ae87f30ee661f2c48c09b02f1623e1a09888b11b133435c588b8ee24e843dc5889873a46fcab052ad8dc20b0c956588786820f12c42c6cb0b761edac41c77127155b9622996e4b1031e349d7587f89c61afc2ed894d0f7161f63da85b91b5961ee3f08738b0f3081c0d7828f03c961de4b08c9591821302427c827109e3252c3ac25f23b158a612c9628a52303bc456929101b14fee2268043009e03bc9fd5873a43a42b42989214a9b346948db8531214504160a9810529b161c640f8124b0df1b4c39a873309fe1f82ba9cff503024252ba6c171015d33f62d6894290e71db419d887319fa0b74ba94cfd8eda34642dc974b29261ed2439c76d10e6346467e85b90f6a254447798392453170405748738eda0cec16e8873257e0d34ba6876d06761eac7cf922912a2534a95fc1710fc121ce0579839127621cc95f54a188c613d42524943a942250a67fc471015a16c467f586d81765c9c11d837ab0d7009403e812ca8a715d4a295803b0062542c34c4f50dee4ecaa68c23529a1619eb88941929754dde2ba85db26ee1e82a4cc4ab23b25262c32cb21101e0cecaba8bc0a5971b44bf3867b259561563699854af375e6ca115863ab5609c2c30c575038d617e3b481c71276617695b87f327b21a543d957bfa926510ab7ac6c92f7d54ce30896f48eef1ddca9956238dae588ab8ec39b2e391a7e070869ea4d31b4493455f18f1a57c2ab2c7772ac955463b995509d1f1b4c74753718eee4dc2aa1c6c92a85616e3039614843f1b9410f55a180965682677c33319dd0bce3b782f2823707dc08d58598cc2199432b8ecc8d1701fc34558578cca3aea1eac6f905920f52667c797199d615627f8736b0131b34c0458538b7216dc6ff5851835e07b2c27c8d311de3ebac22d845297521561f88854b09b19ec31a50cd8a564332c25c07d0a156116332984490ab137442a55f38d7a19b4afe95f330931b8c271870cb08f1bec32c8ccf03aa102414684bf10cf4f9c4335845a9264eaabcbcbe70cd22fb2590d7971641610e2e280aeaf2f17143b698430b725e5ac21c80f067655d45fa5841a56e60fe110835aaf2f5e5c3da54a5a94a1ed2590c0af0af21db4590583d859247fac1dc661040960e63b68579038d116e36a86f908b524663c48e6d06761db448c583789c61c42c1ac6e10e1960ce3608c22ae271bb4b89583189c63862934c6f324d1526639a84a50cc25262acdc93b12721fcc94e959ab05f136c2ed5661829e5982bccc6cb2f315b2e3b796caabfb1dacafe4cdb89ca336abddc6f32f7560b60578e5eb0571c0ca9b582986760cb2c13c22b0df20b2415658258df20abac11c33b2aea2efac10c4df1c515366a6c8124b03f15e40574c9b8dde326aaebc2e10746575ac0ec22b055d606e3cd86ff0cb16066748981517cd0976622981516750936126825d0d71326e3768c9ab02f198439c53658e1e1c349b287a08cb71bcc32d5815875e313ac09c40909713ebe3b68faea8cf534c0b79466a8d316e4a3455538672554ac08c22f059d1d2e368877d0e9544b6231912cb01f168c3e755238c26548ac06c6f30f3619ec32b54d78eda535abfdc01f2ff5045608a8146b0171b543995807b00e0d6ac04d4fb300f4f6c3dc57e78de65f9ac02c6af055d313e4a788dd189d533e37094cea61f1bec3cb930eb00721d417c58018de628a2338c76d0ce15ff635297fcafff1afc3dc57fda32612b42258510aff701bc09655db85ce0c7408695daa9eb1834a7a94baaff3169c2d257bb8da219ecbdd55238a36548abddd7bb0cb55fde0158178afeb) (ReplayFast.packedGroup 6 0x330c37c88711c3a0fc42db80ad0306120445d883084970c446eb875704320dec73e8107068a1d4c20f8c630436330c37c88711c3a5c9c056824b0482401220fc3111bae1d5c10c837b06ea1ef45878b13020e1d4c36a822d26f23e1c1de43118d361a5473e8107068a1d4c110821d1986318c3a28f87059238746c0878f07460c4420f81b30eee574c47f4311874639f41a28e1d07e208846618107043a318c16486d50d421a5410c831104e2029c2db84812e3222da321c6430a95041e45c81071cee1b844ac9715068a39f436287672db9256645c8107072e352a337c3a31ac519763318be48a8f4e4c5bb45398a72375a259c0ad2039041e25981071d5e4fcc2a38e4709c616b44ac93a08a8f12cc0838eaf1172173474d878d0ada16b46cf8bf08a730e8c6c044b3868a575c45c93f30dc2252c94e87bf0f1e1f1445c839d16ed087e1d48b76820f22e49f986e1068a1af43b38107043e1cec3c79538881b170462142258b8236e210fd79d068a4dac4ae87f32bad06560b592c8820f22e49f9979d068a1d5411285a709663b242e08e9b0f1a4dac28b895f11ba16dc70e92c917e260240b58bf126d6257c46e85170f1a041c29595ad0a8d041e206840926d6258c41e895f11ba234c4b088f1118221944828767068a18343c687ad0a2e24c45888b0d0dc21af43a8861f0cc219bc32b865d032a1bfc0ea85390a8e330c083814b0762032c10f92af051912ce33193cd12c2243449e85c11d35089645c93f32f3a0d142e08e9b26d62584486822530263b22112c8b927e65e741a282251c3a170474d936b12c620f44af88dd12c223c448285170f1a1d542de92c902d62fc423386e10d7a1eb430687670ea24d7c1f098470812627c2a381950cc21c34310870f09b612cc25289030db60904631589fab5a2fc2c23c8b926d6257c46e878d30122fc29afc8b926d6258c41e895f11ba234c4b089050a2e1e341a293f30d7a1d9c3a885350c3e19849af8194b013152cad6c1391b0106563c686570cba1bfc0ea8cc32b5a0ec406585410329089637086bd07e2089445b929d28d21efabcec6e12ef625743f985c3068a575c723577b8f7e1e3c3c695398b82355a9f9d3f32ef6252c94e85c31c8254e45f5577b9d9e0d14aebc5b9297554e645c94afaa3635ea9f9c3451d9e1b1445c8ea90f76252c94e93f31c821bb4a5787bea7e73aa445c8ecf0b5617349f98e94a95f1e3c6bd535fa6be3602a4fd4af0a9551aea8d8d80a8d31e3c6c053a191724e7c1cb8d809b571b843e248b99b5622e49d095390b8a38da9d0c8b9068a527c3628dab197b174471385ab0f7625543fb92e30b9e38ba45cc345293e1b1445c8dab0ece1d4c65e8bbd17d61b8c2e28bd509c616aca5d895311e21c44160867916a236fc59c4cbd997a39dca4f8dab0b8a3aa42d58345297625543fb92e30b9e3a5265ec345293e32f427186c50b66622a65ecdab28d636aca4f8cbd28d216e416080cb0dc60d143b394bb0a02254c330866310ca230490386a10982102466785c51d4932f665e949f1b560d143a895d70bae4e843f3937d1b61575e6d587512bae4b346d855d79b561d44650937d0b8a3712a34c34519464e84bce4cbdabae51a4a4f88b91b561d9c3a9977b0cea32f42e28dbf1d5231742d59808aef7575ca34949f117236acc23979d313e0e8417087530b8a36fcbbd8c4cb13f17146b15847868a4e8636285ab09c64e843dd55d7a8d20d14a4f86c5117236ac3b387531946352c3809311187608749ef5469a93e36acc2394692bae51aaa34d49f068a1b141d2876728d1611e1d28345293e1b143b394691ced604e331893caf3b171465955d789c61b8c1a2877d0ea2032c1d282212bae1984c238e72abaf1b14c2489230fe657423a7ce9b0a2e15b46c087af05c204e43ca874ea93f39f46508ecf1b5617142e88eaf1c8e138c2e78e9b05aa15b494193ed236d22e66d58345117239f47678e1d0ba2391c26f84590b9e171474d949f1d5d4da62e88e46917336ac45c85d11be2389c2dd876726d251ae2e28e60a6d351b44aa87f725b14b369be8e6b8b8a1f9a45cc3450ece39ac45c92cd2a721b140b88e031c6e16d41f8946b26d20892a9cc5d11b554b3645c88bf8bae1f9a45cce6b1b560d143be88b90b5652ec4aa87f712a622ec48285d70d8a174428488bf1bc2138c96685cf1bf922fe1f884e526e2215493886610cc618bc6678e3a917339ac1a286c51b5654e470185d10b6a0fc471b82250dc6137c22c88b9116e22a445f93710cc2198c7529813199d54e62e28daa9cd70d143628dab1c2e16d473589531176174472088550b8a3aa2735c5b529760d126d5cdab1bb23b4473587dd17e639fc76a85b9068a52ec4ab889d0336463c1bf8c65058654e41e44e6b9cfe3b546d58dd90eaa39ac2dc8bf30b7a4b243ef926306d249bca9cc3951b0539ae73f83451c3e0fc476a85b51da21af4aa8895312a2241445d88d326e2089433086631c923b2caa28e9d114215b42e18eb09b573b445f98ed51cfe16e43b383451daa1af43dc894b1d865ec46c14c4f8b6a4dc4a0c87b890974adc3f9953906bd0d163be83451ada1df41a28e6b109636ac62789550fee171475085ab25c6173c7454dab8efa0d14735884b0ece3afc6d5894b29a536ae3be8345253a55045ee4cff8f1e)) (q (ReplayFast.packedGroup 6 0x234c42a841f1c92173474e43e78bd61692121c8bb08b2090cb8943598d42090a1a7c21b069d08962dc85bb1be105ce0c1847d02e61d9c1ac8db11b8a534c4a5929d044a4f3c5c64359830611f41a2944312964a741ac8e61177a4f3c2e08e5486b3060c1a2944312a622ec48283590b7611c40c886c5020e1d9c1f8956503660d7c20687e107ce3132206c10706b211c40c1834508fa510c4a989052aca06cc1af86c507e2252c94e88bb0b76103405684810d325dea206cb39279e10321acc18308fa1d9c1ac8e031be2534c4a5929d173a4f3c2e08dfc86b3060c1a2835912ba1fcca214359820e1b4c3a984672456060c23e83591966120e1cd93ba86b30d641cd839d16a111f60b98191068a060c36281070ece1d5473f8eb102e237642dc87b912aa20cc23e8e1f0da613fc23385bd1cda12ac0b597c688fb0d140c186c5032239fc2dc87670f72254c45d8905020e11c41f8956503660d7c63283e7890602b496f435f845e1d3a125c7c50f861a6caca4173830606441a286c50ece092c0b98eb12dda358a0b9c183068a05cc1c8944312964a741acc5c30b824ea49cf8e2e82e7041c37c81910efa1d4c3a88e7f02e205cc70f86d309fe119c2de960d30aa21c42528215051e18bc227865f0d0d05ce0c88e7f020e1be40c183450d8a1d9c2da83f1189e1ee43308953117605cc350821d08fa319426d983c82e71d9c1a281911cfe060c3628c4f0b6a1ee44a989052aca07f44a58ec312a2234c1f8835902e22c6458a810705e2601c1af874d0a762414ab288bb090605cc0bd83e705c90d660c8838b1b05092e0c8834503061b143b3824b06b20e341c88cc486b3060c0c883452886252c94e8359198a170c9cf8c9886b3060c1a2944312963b0c0c886c50f5618343b38755044256343f6816b1cda387cbf2835884973ac465b958d196506462e2824b03060d140c88521a88614164a58ec317aa5ec46b1424b84962ef41258183068a0644a2189550fee252c76181070dea1d4c282887104321482282cdf10b5e4b642e88e268497173c0c8824b03060d14a2189550fee16ac971894b02de3b0c2828d568497060c2d5819116ee0e2c95085cf179506460c8824b068a060c3628cbc849717142e88e36832317141a281830d8a041c3068767049606446e285391c0616d41f884590b521ee44a989051176559424081b30e9e02b4626474f8daa5db41bf96928b531eac10c823519665f944a587b88a731bd45ea87670ea61b4c23388712e0e48ac2dc8219189a32cc3dc82bb2bd2254a0c8c24b068a060c2d594bb12aa1fdc0c892e30a1f173c6dc4191868a060c36285ab2976254c45d885512aa1fdc4a588350a1e06442e794c5179506462d592e30732032c9ce819102d65db42e78c428a1f060c1a285ab297625543fb850f0b9e4b8c6fe450f820e1b4c0c183450b5652ec4aa87f725c61d4c2338dc70b9e32aa125c5c5020e1bd41a281830d8a1d4c7308db1177a16ccc45824b09ba328c6f8823510e1092e362939d311630ec26e97071be1060e0c18ed50b8a2fc42878cc30496060c76a8e7d1d5e14e474d8d810f2a04e42c888e3107e064c06593688a73060c2e78ed48a1f2fc42878dd703063b5473e83450c1a1d9c2e285cf0e9e3aba287c24b03063b5473e81070eae1d449be95630fb6066c75785ad0b3a5ea2125cbf1072a36020c1c24b1986060c1d68d8083070d14287824b0306041c29c8e9b17e2330c2d488ff253a54f2351c6870e7116a65f88e1d0d8e330c37787ad1cfa18349b886610b9a391c22c86a3120607544b08205124e3b2229ccbf1068a143c70e86c71cfa0fc41258cc30dde060c3d6860d0ece1e34a9f896112be240c46984591c8e14e42e18eae8a7316a420f450f8a1e375c73e81070efa1d4c3698539272e44b42e185cd0b4e3abca668e9a8a73391c5f894690496330c065850f1bae1bbc0c1953f0a9e25840b588652eda4f84631450f8496330c3d68e7d068a18343b38bf10a1e3a6c3c685172a7e257cc3e89308a1f060c1258bf1198605bc2e68e470a9e4ba43a496fd106d107e28b88068623493c8e6424b8a1e391c1258311273d092e4ae92b70496107c0838dd70ea61d1463196751b01143e3a9841f2b8e318c1258dd717e24b1c083841f09ea2fc41a287532b8e318c36484630da6092c6eb87670ea2222c44689051066143c330861f07c23a3c25280a70b4e4b82287d3e512ca222443e83a90a724e1c764441f868a060c70e8bf1083e391c1258dd7020e1d4c2358f8718c61ddc764878b0dce143a403c56d0a691dde1a28e7d030638741888bf1083e391c1258dd70f5a041c30687670ea21ddc48293710cc2551429c8d811d36567c43d4777868a39f40c18e1d17e2107c723824b1bae18343b387ad1b0217343c782e11d36145c4034539aa8a46046c08e9b03aa53ca20fc6c70f5a183420f43118a72092e0c187ad068a18341258e1d0d8e2fc418885c31c8e107e376845912062584a3543119c3a39f42db87bd0fc2066c2df91ba849708d408386f90ea621c20c1c3111bae1a8434d8695043239f408383450ea636043c7818306fe318c10d839719861be44388e1d07e216dc05684812ba622da0c1c3111bae08643de8e7d020e0d143ab875306f60dd4125818318c60b241de418382d61a8434a82190436) (q (ReplayFast.packedGroup 6 0xd0c74948b7896249d43179757080e49f42d28081096a51bc842447da94611f2450c107114237cc3a881731c421bec45c981f015e22dc2ee88f71452173c6ff48b98b8a388245bc173114238846f981070b5a610a450c8a102e622dc2e296d6916f16e46fa48a1914205cc5d08df5020e1d9c6548d3491432284083888b06892286083834511422534a5d48a18b9e17146f38d3b1bd1222e2e280af303e528ca5d467392ae2274c4a8d2c86b30ebc6364229913a5792047c8bb120a1b1430683f108b25e649b89565090206941ac8673011e06e442282288a7711c41f8853a907f0e9c5a948318ae21dde1f895512962228231fc6650c7d1d3e1cb967725cd1a66362866d28861906370878312a625444a588f111de4a7438787a307822ab229cd4192aa11036336978686bf0e5c5b542778ce607ecb88424981d2039c124425d9aee60046ac424392964a743e2421f9bba53bc71141a9b04237ca0b9c6990e9e041c0b9840d015e0d143b387510486087c0d4835f12be097437f8a291062257c477970f0b8235620d4c2430d321d3c0838173081a02bc1a281a9043f374c10f85710a7106a61218699020e0d143b3835f12be097447781a904ee5c3c76241a984f20d7c4af88ef12c223c44868699081a041c1a287670cea28e451a8d770d7a1b84336821f2f2a535c9b788c328f61c3c2bf81a9058a1902121c24306bf1a6408387830f860e741cb8b7884871ddc34c810702e6103405783450ece25844af890511a623bc121835f107e222c332948d25ee5d8a445ce131d221b4c27f85bd08ce15c428b9409094920fe1f894812a2a3a421afc10702e648a420642778cca4b9a121c2770486041c0b9840d015e17043a88107081a257cc0086991ab1090e3a88107081a257cc0086f311de05cc05786990efa1d9c12192e70cc2195c31788b70da616f4bc6960c84871d44083840d12be60044b089050eee1a640b980af0f5a0d1430684710d8e0fc4ab281b306be170c2e08c45048638c229cc5c11b75097634c810702e6103405787bd068a222c12e837f0fbe0ef45ff82d124220eb41d88b7884bb258434c810702e6103405783450ece1bbc4788905107e1af433694d70e1e0af43108333056e09740d9831504da5db411785389117257c4778cbf0cda4bdc2e08cac84ef1a643a7810702e610340578783068a1d442e185c11b4a36ec37697c50ae2145c13b895f300237323bbc40d0b6e0d14083840d11161a643a78173015e20fc3bb8b8f1a4e1704c0a8dba9117624caf047778d32041c0b9840d015e1ddc4458b9f1a66605445bc5c11bfd222e2d3810702e6103405784ff0da60d14364823f0d321e0c3b387550ea6170c2e084671cda48ac2528c9b07c21efc4b08905293224543798665303235da41fcbed0cea6054418c5c11d2d1dde34c810702e61034057877706fe09723bbc7bd020e1d5c3a99705107220c41de83730df221c45388777184520c6a5b825c8d3310342dc8767068a041c20688310f061b143a787532976549c4a9894b07120e741cd839711764a745b98b4116ca57843df86ff046a52dc33a869910e22ca49de8b6690631b143c18665279a25844af895d120a23bc3f98807af9e52ea3bbc6d52d111d3e0838783068a1d3ca21894b253a578a3a7c107101e05cc20680af068a1d443a788ef0b8235642b892f7043e199433a98011aed1d3e1c8895f2ac116a608681788a7357fcb6a440d881a14e45df440d820e0d1436281730f061d9c2068bb50e76170c3768ba2881b10344ae87f30305103692081068307510c1a24173881a16cc0c181730a7335340838783073a1f0c46d8964881b060c0b981070bae1e0c3de877d0ece10341ce87c312be258c4b288ef0fee22746a685df06764b9c26d88430cc24b0c15b987a881b041c3c183450ece1b14b75421f8f065784aa595fc8307041c3c1857902e616b46cf41738306041c3c183450ece1d4c0b9833b072e53e4b7b88fb0af22eec4af895d177e2e0447787f3291a53bc9c58bb9172a2cbc379970682e705cc5bc419192ba1fcc2d994ba8307041c4078b79020e203c0b9c10711e62daa083c345030605cc20685b32976252c94e8ec3043e060c0b9840d068a16cca5d894b253a064408387530e9e1ddc29c85d70b511f161cb88fa8eef2e343a7c18302e610341a285b32976252c94e95411a4a060c0b9840d0b660d14a5d894b253a5504a9e85d70322041c3a98c750b531be411a87e1033646ec43885be843f4fa410f824a8a732d449c78b76881b05cc0c885d70fc210346328d651bb206440c18173068a1b1473f853912a622ec2d585a91c92215470f8107081a31943a98745198a1d9c110838d28ce2fca2d4c53912963b0c0838191081a31943a986f70b52571c9c28cc51bb250c46c145a9820e1bdc0c8840d18ca1b540b981831cfe16ac2eb83450efa387c1f887e11b9214ee2df92748a7306440b981831cfe0d1423ec6c50f7510360b98183032239fc1a286c50f7611f44aa88330fee041c0c8840d1c3e05cc0c18e7f0b56119ca6e83e11c3e1b4c2d584a9014e061429885dc88fb06443b38e7f02e6060c2d58953120a0d14362861f0cc225543fb840d1c3e175c08387e117e61b4c9ce8cc50df25374398440d832239fc1a283f102e6060c2d586c50ece55444a989511176) (ReplayFast.packedGroup 6 0x23bc97b8001034e17340d241a78dc605cc69f41a582e6356a000c10712a623c414383450d8a0004c2480af000e1e244a888ef25ee05cc15f4001820e001c3c48747050e254447792f711a6254c4788905129605cc1a282f10ece06940d38a3f0d8a1c3c38680e92e2207e430f83ef00720a3c40088c909d215e400087a8834f15fcbcf87a8834b05cc08385ab015e1704bef40018d8a1c3c38680e92e2207e430f83e907de00e414787ab0c1a1ffc3fe884926de06e400081a508c21fea003c3450d8a0a1c3b38953120a187c1f483ef2e2200e4083895111de4bdc478894b051e1eac0b9860d05e25f3c3d087a32756607c2bf852504ee53d40d385390a6e140438680e9000e090427485db11922b1c40042418f4215fcc0f92f70f5609042e08ac6800f5c440d382770072001c3ff884926de06e22edc5c70bb5090638680e900724d943ff87e91092117c0dc82410ff5176e2748a9127fd14de4a888ef050e041c3b392e70a6d14e6083895111de1d9c14387a1303e4bdc1b1817311a914de1b182870ece041c4a888ef0f42607c97b81730a6a1b8c69f85c71ab514d60b98d7e86c70a1c1a28535051e0d1429a86c506c60a1c0b981070ece228470a87850a7202bc29b88ff1272252c40345398f0a16acc22453791b205cc1b188a11c2a0a1c29b85c11c0114de49e85c31bc914d60b981070ece0d1414383631c424dc448289410e410d8e083836307c2219c05787770a6a16b40b98107015e136cc0f82870bb623dc477882f275514d60b98777020e0d8c1f08867303e02bc45b86b70da60a1c1a28767094a12a42d3853512861e8229ac0af0b4e607c3a385dd11f223dc48288d311de14dc3d4811f066614d418a81b304aa18843648c668a6b1f8429c4363850e041c1a28767115202bc1b186c52b2e1eea1b1c1071152607c05788b7050e05cc1a2876706c6319c48a8907120a235c4a093ab0e8e16b429a436397ea0864117822b1bb6331c1d285ad02de0d8c47a85dc86c74adc46883630e9a14d2454c8b70d6e1ac4369828702e6041c1a2876709fe17042de84ab115205c474f985525ee09444a08c67120a2452454c287068a1d9c45441958b4e0652454c6c50c3e22a44a895d6916f1d4c7bd8173020e0d143bb8e4b10e21b7437986f91d9a331c45b8eb30b825ddc74f48b782e6041c3c28287068a4eac4a0890d2dde3612433c6d310cd1dde3bb8767068a0a1c36986c52886254c482861f07c2219e27f885588ce16f42524777868a195ea2189550fee041c057981f278514eec1784a88a731ac43698097016a56ba186c2512c4d0a3e29c9370850f041c1a2866d02e60c34143828f1c3619947638e7b0cc220c474c9545116e3912186c28f068a0a1c36281070cca05cc1868e151cea16d429d8ea7303e1eec3bb89531d2622ec42a85cd1c7d14ee1a281070cca05cc186853b0b8638fa29dc287068a041c3328173051e0c3470a88b71ce90c36186853b050e0a3c45085c3068a05cc08388b710621704719453b851e22841438173020e1d9c2dd853b0f69194eb4494b68a77255c44e8d4f312a2f02186c53b0fc2041c143828f114205cc73294ef12aa1fdc2d7877d0ea21bcc33086570c5e46041a285bf24ea186c8ea830d2656492c36a879f305e1cc229dc77d0ea21bcc33086570c5e0a3c4508345050e16d43f0853a8a8b1adc25244b3a42a186c8e3428f820e0d140b98665051e39d414386c50a8a12cc7534545820e0d1433681730cca0a3c76386d31cea119c14387670b8213fc2de8e93094a15c428b83e10b7214d44698ce6851f0d1414386c5020e19b433081730eaa1d4414786570dfa1bfc3798e45198239ec2a286530b8216f45f794871d32032c2b885b9209e17c484046539d5a12cec0f85ab096515169648e6d0b4e3ab4c0f84b3a9461eea147c107068a19b40b9828f1afe102408383450cda05cc73d82870b721b143b387b912a2237447784b330723ab2259c5c11d32106e3c39462851f198437987512302119c369865330f261ba143c10702e63a0425980af0b5a12cc3f0810702e63a04259981f068a19b476986651d9a1bcc3308751050e392caa298691d3e233c7104287820e05cc74084b3303e02bc3be8751068a22e431784090cda3b4c33086651d9a4604379854508360a1c39886d31ae63882143c4b1020e05cc740981f068a1df43a982871d021ccc36a86d32d52319c9958e212106165c1f8901b242609148e9428789b612c40ea82b701fa142c4388219051e331c5fa86f1019612fc43382868a8b10243a886f302e63a0408383450ece3a7c3c385170a8a23f446e88cb114223dc49c86d326ed12ce0b98107068a19b476986651d9a1bcc3308e8102e258347108751118616dc4ac8e4b0efa22e431784b292b3551474f88fd8ae2233e3c388ce91c703bc14b8e8691870d140b981070cda3b4c27f8e210efa1d4445c862f1d0216dc1a281731d0213fc71083f10bce49d2259c345020e1994336866107e211c40b988b71da63b3439c86f30e621b54633975d096522e6332866d1da63b343799858916f16d41a283f108e21b140b981070efa1d5495f94bb11fa20c44a9890511764dc4a4097a310aa198405788b7118618bc45c48c3868a041c9b88173257e0fc492c830924761e7c93985fb234922e63a885c11d32)))) (q (q (ReplayFast.packedGroup 6 0xd340cd83350cae0e548bb83b31965195e13c80cb01b64102329c5e31d4218449cb8e371ac62f541f48d01075e1bb4a8d896112ba21943f9863f1c065c1c3a286f319663a9406581db051a1a54a8e85b91cc118fe2dd86cb2a3918861ca92d08bc70fa45ea8eaf1a02178ca218957113a4b446b145e3872a358a29cceaf1d62510c4a5929d279e34c474285cd1c6d14d61c9961088fb0dfcbb682e710ee5dbca3f43e987d21f9c6b2440d812a00c21f4c37f0daa11f41f48ad915ae103223ec6f51d621bcc752878b0dee38dc37c8cb3296e0e24bb6816b0a9e2f521f4d4b72eda2b6456b9716820f0dfc08343458f1e358a184c3a926b50976c0f8eb10ada3a720d2c001008200fc18d4195800201e4020803f00ee5cba0b9cb8316422db2083c00105ce5414206400785862c92000c25d020e001c0b980010ea21714057847d020e001c00085c5015e05cc2b88345032a05cc08380070002171405783450ba238f433281a484bb0d14083800702e609741848535015d0c262b8819484bb041c00381730ae20d143b3875107d20c2429a825d17ce600429c45db96422de22bfd0c10a66495212ec173020e001c3b383450ae20fa43a8825d0a7323dc29c425d8a2e14f446e951904b914e60838007015e0fbc0b94537a09a12d48d44309820e001c00098430ece0d14083800702e615c4258878700021d44af9830908fb1bec51488f707df16b497143099d8a0fa4721417387de05ca120c22f06fe4bd210fc6f1019655ca0b9c173068a001c2dc80011116041a0b9c00702e6087c650821f020e001c6ac80010fb602bcc1c833b128a2274af28bcc843f041c003821f2b3235645618ac5048209e400083450efa1d9c3a8833b07260c247468e970dea11f433086651d22333c8c0862f00b614dc25982070a725dd4167966b01f2460a29cc0010dea1b54c07976c8a6f0adc15d87330daa311223ec001020e001c10f8d59067609041c98767068a56641848e970dea1d4c9738941128a241444e93711bfe0f2c15d970718890f2e19d83ca86131af43368536848300042e7800106121d4400381070ece09042e280af303e16aca614309800e05cc0b883450612195c003430986120fbc6564309800e00040b9810702e20c242e7821e87df173c000421f843e3562184c107000e607c000875719d2066c18485cf05aa356419d917c848332b46ac937d043f2c846dd41958b5611f20c1c6f52765001e1a283ef0306001c10f85e31a6e15fc6954007800e087c5b54007832a001c29a80010b9e0b543e894aa832b087c0c18001020e15d42e78d40800f087c0038d490002173c10f8107030606542ba8d40832b09041c7875300021bd443885db0e8a090410f83ef03060d143b387551812530c0ca85388bb714d400085cf05aa090410f81830bc60d141f786c5020e52e41c785db0aea41cc69b80cb18dd176e64e816f3139090610f82411a3915fe36285af09ba622a10fc10707de09041a2821f17020e5423042bf8fa2444210fc10707de1d9c1c5985d067650ea0c1c53507de090408383451b522ed4a218957113a060c6a141a78cca24f20c1c38f2815001e1a283ef0d8a090400081070ece19b400381830bb661242bf41838306001c1f78107068a19b436280010ece510c4a9895111e223bcc2481a71746174c5d941838c42178c0038001057e1c041f78107068a19b43628753043e4c44613818326c6612210fc5e3000e0fbc08383450cda14d43628767043e510c4a988f130925c3c69b421f928224ec47887f33092087a310c00707de041c1a2866d0d8a00043b3821d28864f7c4a9895111e223bcc2481a71a6e174c6a04007800e090429a8da9057e0fbc1a286c500021d9c3a98dbf176a30cc10e93df1a85001e29a83ef020e0d146f480070bc6388c371970112a6510a003c5351bd20fbc08383450d8a52ec4a988f1000e178c71142bf87de0afc083418383060fba2f1c5d10001176e336892511de069c2e78da68aff17446cc453992364f6ca21453785821b94afa45358b8a00021f7c241020e3534c118db287d31e1c20886e90c7d090600081070ea609041f48ab1156639e42e2819b177e398c2e782d51cae15d48db87d1232e0e64652918925660c243928f9a87d300042e28107068a0fa46a1944306c62ed21f4c107048200041a2875307d20fbc1c98461867650f2206c6532ed90fbe50e8d49143e16cc37a8b6b273a302436a976d06fe5c1c32943e98002041c3ab83e918de16cc2e7956303360b546a0859d0aea46d21f4c10700020d143ab87530ea20cec1f483b30b9e33a4ab1937d259a066c16a83090b46510c91589570e4a227491795e50aea2eca1f4d443168e0d8e46d895684831d440008707259a041c1a2866d0d7a1d9c1b1824119490d8e083875100021c1c96682bf868a1d9ca21866d12a6254447888ef0c565c3c6374287a7164e6496b4277a3321f448dd42419922370449241b9a96e3072000c00102e63a041438107068a1d9ca21895111de4b9c6a741a78f0e4d42003c6e3081900060838007303e02bc1b1834502e6000476986bd050e16b40d28e9f0b9a392cc2484e30bc506962d692f729c64b8a003c17300022fd414381070b823a7c28b92f71272232ca8c8d8480030d14aeb8363020e001c3c48535020e001c3c4828712a2) (q (ReplayFast.packedGroup 6 0x53947a848fd94822bfc0ed89f09187230c3f193d49187313447e9079061656c44618fb716023c7429985e51fad3136b3e87df1fb123f63ef88fc988b0c1cb184c23924a3d4247ed67d0c223f647db8f630c3623f475d4907920e3e125f5cc79072a2d525ead6cf25e122e610b88b8963308544174b158c22185c46c469186821a42581c08109fa02da580d6451e391b263648cc719763314b58949329192b6676f8f3f048a3cea56ad4351e152b1e22a882e958701e403a82ce9523020403f882e947f05c47404a398d5a1a9c39986090e6928d67aa861b1ed928a635386ad0e66184495f8e6e92b3198435386ad0e66184c3f08171128b39d43328e7e92875094a214925aca63cea48dc4d52681241e78785311efd240e7b18fa105ee3c72342c6110c26020403f868491ff184c47e866d0cc63b2a47ec6110c26491c75f48db8e163e2a12cc6110c2e096446cc20d0399235e076819691ab3d44b328f3e91a31acc30886a70c2a112c2558404919f1994a9948cb822659e2461c1712b6122a645482469173114c41748b79a32048c74048a9815e3992450d12702fe400a446c88d214522668ac9003048a45ca449c0af048d22360c0900291171b34b5845198a320dda43bc0af1531216615d82c313c9212ec0f87a4906f1bdc02a804f08c64ee23f6c6ed2bbd1ebe37d87972f251dde8d584b52361190635f87690c825ac21a7c6cd069d1c863c78397283d0a1e1cd82868ca71dcc9184651a70a16fa307c2932525153e1d8854e8a0b02dc05e86d52d8905d60ba85d70336141432887e50c1e46ea328c50502ea175c0cd85cf1d2a194416a955d236919460ba860f8b5a39da282c60f0a0a3742311d44d2d461692307cecf0c1e3b440ba92bb17d50a369e294410519183e5f5816f17d6173c74a8d7b06bb04e41d0818f106e4adc1ae452189ba16bc94345058e822faa22fc1d52fd10c2692b90c30a62497a0bac175048d0706377877c82eb3b3c73b85b929ee171476885c31c821bb42e08e950f1a2fac5818b010612374422f84670a0a00042908c5d0db65db41bf847d296e52bcc0785a102ee05d4aed8eb912c21ab40d981c10d8a2414a63862300620f841ef88550ca24ca2290d4f70d9a1cea282cd0f0b8a3b442e18e4117d63894a57445f8b8a3b442e085c31c8253dc3768e950f1a385c365873a86133a54376878d17d60c244ae83a929ee05bc425445d81a65254a814247848e3aba1a2c445084d0b8e3c6935a84930adc1554247848e37141718c4d049232cc5ea816f074a57e4730424985c6091c1248385277d0cc63a187b284930d142e78e85048e37145ea816f05c63134366821d0ca623849f38ad50f92174471b833108ba3a941248e6088bb0d142e78bd50e020b8c62686cd048e371432c865f0892108c27585a70f6e252c76194fb1ac50cc61238dc503aa358c1d0879502720cc21f4c7910e410b8e1238dc505c60fa470185bb0a0a1eda1f4c2471b8a117c659845d07d1117e1a282471b8a36fc30885211d410b8e3658e0308ce1b1475086110d7e3aa47c38cb3048e371417185a710b21ed422ec94b1d861dda171c6cb1c06119c3628ea10c221afc7548f8719660d1437a86bb048e371456c8ad727e205ac73087ed27b65352124c21d08221ba43c8860f0f5e1dcc28b934b0a9615bcac095f912a625440c6885f121a240c49884bf127a4d4c22f845d05c609240fb930690c70004359846f2f6d21663b98e60905f184c30886868cdf5544a0c9564868b3ac41238dc50cde3ac41238dc5068a1a6c6b1934f27ca255c4b292b4900f1dc4b7643459d620fa44a5929d068a4d6a3fec3910efb494c3be874325711df69ad873d24a51ddea188d628ca7358c44682471b8a5ec45ea45398d7e1eca1f4d4d51cc10f6e1c8824a85db0bb411c837c85135b1405a42478efa14e432997690ffa201c1998d63066a3404000831700b606cca6f837b0d6e1ad435886ab06ee0fa46268cb30576086cadf8bd50eee20bc16888ad041a0b3c0e6808101fa3abc366824710b2218c1448e3709b21f543e885d32bde0f6a417c0052a1e4a62403c6530efa0fa462685392ed232cc15d819b100e55f4bbc9164900f194caf547fd8ca6066c6b182e71a021fee1a6833522e9194e32983e9070d194e29c819b17aa1df43bb83e9189a0b9cab18eaf19660aec329911b222a3cdc1b382d10dea21c43be83e9189a380cbae80ad1fd9194e1f48c4d0eee0aec10d86cd273a4b5c0bf9789113114e60cd8d6317aa1ddc1f48c4d1d621e3c3fd8eaf0fc24ab414386531ea63aa465983670df214e44388e032ea202b480147fb9ac61df441c82e71a020d3419a95ea850f1bbc96b828711261cf4ae945398da214e4750477d9ac60fa46268bd503361fec56b8ad90eee1df475883bd0f1e1674bd492ad1d521be4b8b8e030b763aba3bec3e903361fec1b4817507661df23fdc7fb1d621ddc0cd86528ff72f543bb85cf1d0a358c9ca81390fd3066c87447bb80020c7418c820f29c91df66268cb30576358c5ea91652eea47140a0904321ce032c09c8e370ba63a123bbcd63072a2f52390c6e926a50fa61f48eae8ca71ef43f0919c8bc70b046a8895687d30fa46808d6317aa178c75484f3872a13ca2f1cd6317aa178c750861107d234049cb8e370ca63ac437a935508de) (ReplayFast.packedGroup 6 0x4e8c23885692d4e175c2fb8fc11f92038c25a84e9119223a47e8814f0a823f5c2c185b91c612a0647f8f93017e23fc35686b30c222a0431784d895033d2c7a68a8111fe1d643af86110c264d047a484b51a02103408985691e3e15047158e2d1a1e3d443328e2e9a1f1844bee4d019a0221ae7858edf030221aa333c6110c2638ec71c86630cce52fa680c8ff021a3402540cf4b1e9a02fc35686b300a2015466a8f1f09b22a047a44d01ac86339e042812a99ab1d643af805100aa15a2660c04f2a3d32ee24c85be995b11442ca4ca382164db264ec2f10fe931e6394868098eb12649964c6982be51725f5c04f18d10d1630986150689103630b8615007a103258ac207052e245a21ac201086928a614d9494934703cc985495982ca5cf247fcfb72da23d1a461c7610ea6096418c95a48f9f024c05a41dd83ea0c9c0ee4779856a32f415846df8ef21dd462b426f8cca198c0ba41858dbe061464c8cbd145106160c283890d5a1ad43e78beb056a23fc36f826f11861d841ca86c913462d8c1be833511963c941948f6691ff1ab435a8833809e014c15a47cf84de0e4c0c246df84de06141c986df17d6061236fc18507121ab435a86130dbe4bb41568b1505921f7c47f46df918609bc0c283890d5a1ad441994b707161b7c1568c9912b21f3a36fc6111b96376c3b886c50c262e2415b82c91baa198c36f870f26c614e2419c8c30ec21d4c18d8317030a0e2435686b51066014c65e82b118d20df41c2483391861d843a9831b062e06141c486ad0d6a0ab415a804f19391b261ca838b172109be419818507121ab435a86c9197a09bc63c82b51482230c3ef82c9182a2c5463a86111ae2230c3b08753198131d658a87610ea631d43b08c9d98d2478c1c248cf82e2353a419c18507121ab435a86c9197a09bc63c82b5148218446b888c30ec21d4c47f82c9182a2c547b18fab036e33541c2831b18d20df2364c6131af218446b8818511861b2468787cf9f3a0f047c446c9830a0e2435686b519320ab463c826f830a0e645bd418591861b240c2826f1ea618446b886ad0ec21a9c3a98d85194619847d0944312a62414b8881b3119e5ce439b831b0d0b03ec159426f8d92361430886c91ae20adc65d41858c261b246bc86111ae234043308d850d8a510c4a988f1030a0adc3958c9d1afd061613786110d9235c46c28d010cc2510c4a989052e2206cc4aa883314821acc3af86b50d4e09c40538685023e3a8cbfc81848d0b1b2435a86a70c2235c46c28d010cc2510c4a989052e2206cc1378271014e255c44e89551066230c3b08753258a33541e382f719ce0612137c6c9148218446b88d851a021984137944312a62414b8881b311861d843a98c152a86335418d86b50d5a1a1464c87cf057631e41578c69195a2dea3e7c6110d9235c465d8d848d0b1cac342426f9a021b243e7826f1b09330618b8cc084df19843098d790c2235c43b89867036609bc15b872b1afe1b7c28047cf8d921a9c2d38a3d14821ab43598fa527921f3c1dc4d018c261b246bc86111ae23404687c6651b0534063648d851a02175c3f04d018d92339c7e985e91acd339e2dc8d4e84df18446b888c30d6a1d84353875304de0c5c60a8cc19eb23352467c6131af218446b888cf1b0531d618d8386928b1acc353961b09525b3c05a46c9928a1b2465e8c7504b2230c3b087531f423de4b9c83270636055c79a48ff8c22184c34088fe928b1b243f08cc10fbe230c0b8872b128a3e72660c6110d920adc19d83c9112a1fcc76a94431d7d32f63098617040e07a265dd39b288530063b8979a8d931b244ac8c01077231d4364895918020da465b86b30ebe4f241f38cb98bd23d4a65bc7e127a925663308ca312b21f7a656c30f02ae32b4b4b8ad9196703b41594cad8d5a1ad43098617055e07a403f8083032e32a679b8f1f030e3bea514cca311865ce43ef8f9d12b325645144ca38d5a1a9c39988fe98d300fc30b8615013604340184c5d86d20e0a600c6ad0d6a0ab464c8fb28d93317463486c906763312364cc010c2232e430986c898d3328c62e8c7511860dfc6348335077a3e42651cc5d198e184465c86c50ee2321c17094a702de2d52342c6852e7532663098617041607a263acfa511863e3c1dc8335118631d43b086b506f63e3c64c86ad0d661a9c50887ce98eb1d847c786130ea631d264cc05100a6326264ec6df0e1d326e7a0963b1e7931d618b831925da055c64c4c5d8c26185c13c81ed18ba0edc7b581db1d9a184c30b827903da31741db8f6b0c22076c75b96f318e93176309861704f207b462e8c9b04f2230c1de8f91064e3d1479481592e79326e13c8c9b193a0ef47a28f7d2c2e0a0477f4c9d84f21ad43b0975a9937184c30b827903da317264ccf27064e3da263acb8903b6321a47fc8ff1fb131b66368f489187230cac1964291ff23fc308861302ea615c7634c6f8c221854b1f4c6d9e7a18f47a84c67810a590a62ec3bd1ed5313e7da861b1eb5313630d8b019ebe14c47864a399dda3bcc2988ed8918728e446192bf1289230e6268a39118659f435686a70e6659ac0b08b01128b184430989451cdd3136461967d0d5a1a9c6268c4f0bda1cc2627c1690d5a1a9c301966b0e6931360b48353010e165a51ccc4d118659f403f82131ea228e49774c4dacfa))) (q (ReplayFast.packedGroup 6 0x22ac09c8bb6946b01343088b010a62607c78d8f130c363a2a48dcf97064e3dca47fc04d0c22184c48d8b01146a3eec47f8fcc92371d843a9831b0c22184c6a28d471996246cb1a4a35809a14c4c0f8f131aad28a62b3842b0342039406f80e701ba01343b087531e963cb47818f831f862c547b892ef1f2a0c9c0cf815f1e2a230c18d85311eba0bdc66545678342039c2b38fc901ce3d2c072985b1f0523fe30d8d688acf0374215944f0acd22ae02683e10c3628d47ab83271e41159e228842b0342039406f80dd1df63cfc26785110e5e3d4a215c1a1085617b40738f4b0c0e3f22215c1a101ce1d643af842b0ad2171c47f8d0f1e9510ae0d0842b0ace28a451c88ab0bea3c7a51cc5f51e9928a602683e10d661a9c25685ff0bfa3d4a455c5d701ca037c02e8061009a184430985f51df63cfc7a4872d162a0f442a08c6d082e37e474488ab07e223942c1456788560684073804d07c21acc35384a91e963cb47dc8fc30a8217ac7e1804d1f8a11ec2958de68857068406f80e70c2618541a2842b09aa3c0a0d0cedb03423bbc5148edf01ba01341f086b30d4e59042f585f51de612b477a8ef108ea14ac0718ed72d322e542b38edc888b1114b264a2983423bbc309861514720d14514842a9473068477796411dbe184c30a93a3084a5934514c4d51de2038c76b456781ba06240c38eeb1dae28a426a8ef101b203a414d8ee483432b8402683d11db63b7c02e83e103423b5c62d8ef101d23b9458a8ee318ce313c2eb85eb0be23bd451c8ef308ea15042b34c679db23b6c02683e10ec21d4c0b2816711863ba451c8ee106360bdcb414c4f989e3b7a62dcedf035b17d40cd41a195c23b6c76f80dd01c603847788ee50bea316c0d0872d1dee3b643b08753010a05940b3964d11863ba418d8ef3035a3b8262dc0e31de203847728edf0bea1504b0a8ef295c33b6c76f8ae10a823bcc2f88edf02be313e06e819e95c301341e88ae11de23b7c0af805d01ba01346278ef511da50cc7794c4f82be5a9a570cedf01ba14760af851c95b3131c47f4a29899623fa48dc04d07c2313c31e8a34922f0bf42d248ff8c261854314472d88a61cb2475c3d10825235eaf3813a91ab18443098c789197184430b8f652a263d82422c6110c2619b43348ae0901b01446514667887a13a4a0085828c5f150440144439a3a3ef208dc1ef122e3d82085ce5d0cca396a075cfcd2d023efa049c72f0fcd02363098d051a1a09bc3368d0a809b23fc46b804d012602342fb8d3e81271804680408d8c2218540408c66809b199c47f86110c2a3becb7f96571ea2352479d81fd0072013c02186130c2e3d2c21f804d1f263d340758f3f11aa353c074808d108a4aa478f810b26da024c56c962d1e7a3274aa3408d81d22fac79b880d1192023408d8f4e811b184430a9673080a3b7c238808d2d55046e7c98f4d0bb213c423884792db63b7a075c04d1f263d347a58f51009e010c30986170c2a2c5479e80eb01ce3b7c049803102163c7c08d8f410f3e0c9c6ba891b18d9046e026804f0c2a185c0218f4b01d6039c76f80930062042c78f8f931e9a352479d8b151e7a068c0778f51087e084c99884431e92150408d40eb9a923cec58a8f3d034603bc0268f931e9a3d447a5843f03fa00e402780430c2e18540758edf012600c40858f1f029e5684193966d1e8103ae79e804b1ea23d2c21f8f3b03fa00e407587ff10a6232c7a08f3d1ea207f4308862f02ae31b42c58f1e91973d4421f8f3b03fa3cf4025803901d61ffc42980a703461ad4109933108863d24ada8c6f04f25644b0f82ce81d73e4c7a6814f282901367a88f4b087e3c2c0268edf01ce03ac465815102a63d049fd8f4c9197352479d8b151e7a068c7a881fd0072010ca1a8b151e7a03bc027809b11963c7cad0832914523d12075c04d1ea2352435686b50c221a9c30988d50e6a2b641388c5304de316a026cf0b009e010c0758093009a052c4758f1e809b013c30a86170086024c01880eb1e163d2c02680e91e7e0474475c8cb1e6e05f4b7c8f4e823b1d7c3b0811d100361d47a1404dadb63d446a48f3b03fa00e47a5843f009a4ed44758801119211c424f8f931e9e3c2c21f86110c263d342ec852d09e2399c2c4404d8c2201343178f489a9f3d047a8879f1a9d35267a88d491e82595c7c98f4d0f3e353c12c8f429a9f1ab435388d50e6a05d26a4d079060a3d0a46bc6671ea6235c47f4c679a92100246bcf0718ce235a6a4c6b30d4e03ecb0c4d0d8c2634346824b198d5a184435386130d022c6439b4d419f8e12d47df4d3f98ce0662396c6110c261cb4a0d4d358b92066268ecfcb0a823cc2637c6110c2a1012468c0f30565199e47f86b30ebe234469a86672d0e1692333cf37008e02fc35686b30c22185476f803515aa05fc06f8f931e9e3d0c7a68c6f1a3a31149998f4b09b23d2420296ff1e8212d42388f5102aa1e7c3334d3591a234d246dcfd911b63f2269bc06f034134d627d93c89a3b18443174d198bee3f5a687c5f71f912a060ac9556881b0144089840c91a323fcb2b88d091d33c2c7a781811dbd234647f8613150223449a0932f0b8e066a468c8e911a234069d1964291a317dc2f5964300e6234420681131e6923a635986ad017e13643ac875f0c2218540999643080a3e4c0408085085a) (q (ReplayFast.packedGroup 6 0x1b6453385fd07e20d4c515833b24750bd6a10869d03be1ef421587df04561a5c29487690f061eb401e804104e20adc17a85fd2886255c44e83cb14550bd603b803f0082010c03c86351aaa19841aa8a05068242ec3d18f9f2476472c17a851c8d3b08ac0ef842b0a521da43c1803d0082010c37086bf0d3a09c415b85392dba254c478870f0cc219b431a839714491a760ef842b0a521da436d86d90d321a5c0ef842b14c255444a5929d2726289234bc5290856077c02080431376508455386410cc219b48638a9c8bfb1fac4df452983be10ac55587730d3a271c9c58957113a254443a86cd0f5a01dc03c8a3106a61e3cb768397149a4554426869714121dec16e82fb078a24c415b85290bf91a762158aab0ee650840ba86bf0f6650840ba81df12964a749c98a3088571a7421581df007a01040218b0f14de272411594212c3e1b6c1388b05056e22ac5068d5506fe2bac52783912b9d22ae0ef869d1392508401e822b085629bc36d804104e22c1437082b7053e28da34ec1df161e2ac411f88ab149e1a744008a0c915722ac4268a0c91572c3c558823f00ee01e41788355070e0d043b681df0f5a00fc0218f8d244a42bc51b85310a523832301c7ed143117f601e804100864724806824523e910ae5588b0f0eda077c3c184710f5a01dc01f803d008601e451b83e7109a28341a8842b0c0617f48068fe11dce14a42988ce48c0701dc03d85970b7e57b22fecab1161e0f9c426842b00f201dc1a88a0d007e010c2fe88ab007e010c85b847b08ee490c301924a8bfb2ac458783e7109a10ac03c807706a228344588477007e048c85a85fd217522c601f80431157048c85948a7809251e2439c03d0086409c93b8477251121361738194900b2a24a1089b887970e5c1e54801870a5c123f5d42115c51f3e84f8fff02f6448a3bdc75314120cd4518475386760d044f94601a236557c87445238ee6148a2c7c58f22d9159e85097a7224913ce55a8b1f0b722844a9d895110ea1decbd04345a1aa05ec81242b1871247e20efc1df068a077c1588017002a05e2158c1df0562159c2e28a9900ee01ec2cb84f30b9e2a52279ca1d155615d427945678ace1804396c5c5048d18062b3807700f602bc2e485930e5a2c84300472d80ee005c0a1803f007a284c52389790ae204e48458fe902f6436a300c03f007a28842b8914521a605ec811456780ee01d401f804300f6175c2cb856689e701dc03c84f28acf067ca6c44f386a60cec92442b183be0ac42798a4d02e21f9ca1089c7161e1dccbcd8a308a7710449a544f383be0ac4020804309e650843ed8877303e0f9c2d58567135e24244a8895511de1fdc29d8a1525b228642e68a210f0e20c49518a252efa27ca29dc6d30a75159e2d58b21136660e4a4989088a7716ac01e8043135e24244aa87f708ce14ea279c1df056222fcba643e7946e2c8452742b18fa2291450e8aab00ee00fc01e807906760e2c1a9900b216205ec89841df83be0f9c1d98a1d056208d41be82e713f22ac4bd59421154e13cc4c242b1943a2aac19d8ab10ed20ac4553853912ae2274af2898487cf077c1d982350c02159c65082b1846a0ecc2b3870100f20f9c15a82b12c921c942d18dc68c030ecc9d282352f56508465045678e0201dc03a807900f64fac97583e70569147649c8529100910ae51b8a0d06722c3a1f3c075002a174406a41df956a28f458b81df10e50d1651e8ab5162e2c8452941df962e28f40ca986505ce294a0d0d4930f5104769b992f6818b21a4a9d40ab80a6013c35b86af0569024601a80472cb901869a2953703c9017e1ce838f190d017663080012d99004e12894ac801f004c007819b1e3d003e0098f1f001e01341f086b30d4e17d479680e31df25b6c25286011e69004e009805f0bea017202fc00f00be037402683e10d661d7c35384a52b76169202fc013001e0374359875f00be56ec1f385be80bf01341f086a710aa01760cd801280af1e0c3b9959b0f45004e0078061023a3cdc084800f0d661d7c0558f37001e184430b805d1df603840488f3f2a261cb479d8cbd15b201347a483d11ea2015c02f803b1e7a31b40d180130fd622cc42696bb018a077a08ec00f023a3bec07088011e7d047608e92091e95047600780e301d23bec79f805d17d60472055c025122d01867a580e301d23bec79f87cf1e85017601e86170c2a3302007c1a101ca10ac2b38a29088a0d140078f811e4603947c285411e7e0374b2f80e501be3bf406e804d07c23c3c483817b01563ce4b5a84b128dd003e5148567088a0d1421581a101be037402683e10c22184c396851d001e32f49778f1f1df63d347a88f3d18da3d2419485411e8a3a2414d8925292a59bc56a400f8a3a10ac0d080df01ba003c58a92ef1df5003e28e8a290e5a159c222834508560174030805f01ba01343a992ef1e9a3cf46368f4907a2150420b88a71162003cb5247538a3a10ac06e92ef1e3d1476514872d0ace11141a2842b01ba32f43a9851d11563d0228eccbd0e5a11141a2851d18d223fa455c6131e9a3d44636879f1ae9147628e88c28ea732f464d8753267d11163ac875f088a15a23a9ccbd0e5a02140af964d11860d1447f891b009a1d8430887531e5e3ccc7848f211e4a22ac677491b923628d451c8f77064e3e7251cc6111c9e) (ReplayFast.packedGroup 6 0x1d4e43b8ad68e97023c42c82c1134d1c86047801900f21a760f297488d2f023c110821d134d1a460ed83e88cdf1bec3cb85c9084651d2301c5e70e6d17f62e585c90845015e02b866f160a17f4160869700ae2c3c348860313921e0c02b866f160a17f4377971d2bee3e645758a0d12c2000447886988c07015c587807700f2545c3018a4f06fe28341aa834123f51a4602b866f160a17f434e8aeb0d22573a34ec0750cde023c03c82d300ae2c142fe804100861b646aa86390c6a28343b3866128aa28da34cc041008629cc31b86bb2e411a5e33787bd0fbd1a461d68a368cdf17f4337839b0d223e644b2889d25ad1a4602b878f146d19be2fe80570cde272458795170daa0adcb469705045e28343488a4e8cdf015c4e48b0f0daa17f402b803d00821e0c3018a4f045e0dfc1388a0d07363e6415b834127f9180e3c185fd0dde015c1d382212b4e56a416d82df141a4a7c0d245fd80ae023c4f644af8082010c7d442058db61afc01e8041008609b48a882b7095a12a42d384db0caa5ffa02bc4af040a19bc02b808f0bfa276c4ea89d307465fc22fec4af00ae1afc2fe806b142517f6102866f0c06015a257c2050cde015c38385250bfa12bc4d786038582180a337c7670ee61dc417a8a9c895f015c2fe82bd0436081435f86e1007a010c301839b271619e48aa938912a6136c3c08a27095e5402301c20500ae1afc370803d00864e3c1d689612fda23c42d397430e2117f602b8707040a1494370808f13b6274c4d387730f1e0e5c8aa4525811e01d401e804100f21b6c11782d704e10816102839b00ae17f42928a15146254c4aa845258a4a5fc402b45fd8a4a015c3708a59143a16eca5e45258ed21dcc555420580ae023c4eb89db2aa2252c94e939313a50706091867080d70e9c0e040578bfa08143658057011e01ac3018aab13b61e0c37796dd075a2872035c525040a11c4047806b0cde1a5c34c89a68d2f1494102847100d619bc36586ef0d2e26fc524821b0d391a5e292820508e201ac33786cb0ee21a5ca2289b28d2f1dc49e9944312964a749c78a1280d701ac00b801500361d2a337c057011e276c17381a50666081433789bf127e02b439e97d28cdf0e6c17381a50666015c4a182bb1375149601f80410a4a0004337837f259d19be29280431aaa0814365808f0cde275452486ef07361dc4b6e878f142519be0218d55040a1b2c04794290382278440389d28a4b015c30185250dde25d410286cb2dba1e3c50e46038eea27e2292c057011e276a102c0570c0619bc2fe8a5913760814047839b13b50816292808f0082010c10286c513b62a7431a86970cc22a8c9c38961121a511c50e470f8b661ed2102c9f90eea1c3ca5a82048e1f023c3c589db1546247c30986f32e0e2912337c60300ae17f402080430a4a4c8c4dd970506fe19bc34a868d0d8a29244478a248cdf023c4ed8a9d289229120e0c2210381180e02b866f0c051a761d3877c8d3327844ea89d30ee2522a337c00114b20bd454e8771011e276c15d839b27a6250c522833305ce0692301c057011e276c4fc86ef05760a7c50e45fd80ae2a9a294c6d10d2d0816047803d008655bc9ad89d70dda3a3c4ec405780ae1dcc04789d3073628c43c185fd2add015e04780570a52279202bc079011e00640f2878f0ee60104021852913d2180c1cb833b1232224c43389d70b6a1b2c02b87b12b3619844f1974b0c6a08143378aba8d2f0104021984c8cdf023c418828f30762772301c08f0da61b444eb89e110620a3c4ee86610cca08144f145fd92ba1fcca69452999fa4e3a293c1db0e41149636986d5136914069d788692ffd10ae1cb82c327fa4e4a17ac04100861b5c31c4227a42a11dc80441df8d9e4ef2047c1df085614a43b4808f05ea089c50e880f148a21344fc92bd036e0ce416e9802844f0bd4215808f03be14a43b48783044e1494509821d2b02254c4a8894b120a23bc94e85fd142a149c51586e10cda36b455687a3078214022fec9050c1a1eb4418828f29025c4c5108661144e551450c4527807a010c74786028a4b089c17a808f085614a411a884d13e64af40db89530cde241450a96f52a86289c33686130dfe21c451542278a520cec29482f50856077ca21895111de1eb43c1808f0c1a089c30c8769291a1e94ba5852512620b6c29381a50efe2804a9189fc8a4f01dc03c83528a4b01dc01f804300f2149c29283532165089e95e833905ba089a28eca9d144a2c8452443cb8da218d217ac1df085614a404787692716255c44e895111de1e0c17a83cb06760e5c1e343cb8082010c5128a2b0da218d499186610ea61e8a17ac07900ee0d4c0ef842b0a52023c3b4938b12964a7411f87bd00ea1c1c37082c327261f7c16c96af23f6284c4268752811f10ac294876903be0104021869705ea023c34c8641137e198431a86d7136a26bc2da83972fd9023e17a81df085614a43b480410086270c04783cb137e18d4330867b13821d3c4d743cb88561b1430682f50d2e077c29487690f061eb44d78b21067626cc42689ab05ba089c3d9408f85ea270c34b81df085614a43d682790da21b4c2fe89b50b6a5544418828f12a625444de86610cca21f44e09545303626bc40281d516421bb4390808e85eb1a5c0ef85290f7a01dc021807928421f7c34e82f50db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x640f289ed00ae2c7cba48af90cc6076c8ed40d3811e006403c8143079a0684102866101a62c1453784af15d6198c34e8af881a70814330808f00ea01e40a182d703420f341e580d300ae01dc03d81b713ae299c52a82c105161afc4a988f114ee138c52f8a59194217241aa92db14d506de1028661028612bc0db8227138626fc33689c6844f081433084af011e050c11389e513c219b44f44227840a198425780d3044e0af410d83cb0516254c4308865150a481c4c74227836e081433084af011e01d403c814305ae034c0208ae310b20e1c1894205811e01d403c814305ae0684069805700ee081453381b7138621641aa8175068209ec5534205840a023c03a807902860b5c069805700ee0b041138355161e2ac41a0827b994247ea0dbc08f00ea01e40a182d70a4a06da113cdcf05150816047814303420f2c06989ed13ca27644eb87750dc658244d38525070608120d0c1a10796023c13d89d902862a243728a8d0d96034c02b828b0582254c478871109ca2a0c0b88a7a8343050c0478075007a010c03c827d03420b5c11341a1879609ec0a18a8904fa1394541807500f611c428683cd00f21c2c43981a10d1109f61e5827b02862a2404789d9058201d40a1808f00f20b5c1e5814300ea01ec238850d243109ee13d808f0286279437180d313da1dd426f827d0cf2269a13ec08f028609ec4f284df0dc627b4365845900ea01ec1e584710a1a0f340698019008201e413e863f12a6230447884b90e1a1024330834b199e079c4f1863d238109f6069803f0082010c8e890cb05ee09f491a434b811e010402186610c365e1213dc3cd028609ec1a584dd0b8a2b421a5c14304f6034c03a807b079611c42868015011e035c03b803f00f213cc25d902b05ee0d2c83344bb84f6050c25d44f3828601d403d83cb08e2143400a808f01ae010482a84bb8196265213dc07500f6050c1e584710a1a005404780d70082137c13d84bb20aa1346065899e8977050c25d808f00ea00fc03c82d7058242a225dc0d30286023c03a807905ee09f416b82c123ed09f603b807906a909ee36080d30f561dd43d984df0d821bc422c807500f6050c1e584710a1a0f3400a808f01ae006403c89531296230447887110e1a198413e84bb1e021024bf28ccf04f6079c82d427d89be1b04047801900f209f414097e503ca3dba259c6b709510f3602b84f28797174402b814316122c7c04789ef01a60a2c4a988f10c561afc53b83cb0b862b721e5c66100ae2c2404789ef058201d403c82d70082010c2eb84e50fc629d425984af15dd0f0e0c690e281a7050c502808f139e0b0403a807905ae015c508801501a625bc1e183cb13ee032c3e890648797015c50885cb00ae28441e1808f00ea050c50289cf058201e416b8077033e4bfa1e1c08f139e25bc1cc801500ea034c0a18a05058201e416b8057142201dc83080cb13ee459c2e5819e8343023c00c801b00f619ba0a1c143034228220dbc3832a2d06860a18a0d0ed206841e1895111de06da1e1c143141a1ed42dc89f885f71b5498e41b7a5ce27ca0d0c1431412050c33081a113fe015c508808f003201e4332869d1401050e02b808f00ee01d403c807b06aa050c4f78b1f162e0d041e1866103422bc40db94431396252c36a8ec32d66294c17d82b72f5a250a1e1c057163e2c5c1a0877507962bbc29483c28797015c58f87752886254447792e714790f0e02b8b17163e00fc0218afd0f0a2ad43d192bf127648ec85d87f30a661ed217dc03d008250fa0d0c04100860f2a0a1c041008606841e5807900ee0d5426881430342195c57a8019011e079c4f48ae7110228c20d0c07900ee0d5426881430cc20bec573877b03410bee04789e90a522bd49f18a308343023c0a189e900f201ec30c81b70d0e271ca2186d5011e27a401e80411296255c761889d2d6629341178271056e1cac1e1838927d5050e3ba870700f201ec1a081430c321b14a21895312a2255c482887511de22740d086610d0e1e8caa197110c3e1ea43a48787036a10e417d81530ea61df439483c7079a023c03b807500660054069819f208245ec023828310dd1df6a218957113a5f849f54753811e01d400a87db0b92172c4ee80d714fe52744c441a182860d04020804303421f6c8bc41a18682050c03b8075033e45320a1c0410086050c1e58143068206843a9808f13c201dc03a819f131e0e643d84753811e278403a80150efa174c3a9477d959601dc03d85950efa2aea0d0c3410dea00f402187db2c1a48ec8088a6108ee11ec92285e72495050e1a0808f00ea00540d087db0b92050c4f085cb0ea7035c542949d131d050e01f90bb008648ec03b8017003601ec2948593084e4924298814312262a520d0c753068219843ba808f0342276c3ba83410cc2068454e8529143a4f8c55147b18fa245da0d0d81f0342568a268c08f0082010c4f684d115d61b44294863515f219849f18a3689a32c3c1a0876f00f201dc1aa808f13da134452796b3111223bca468af90cae19849738a368caf1e5c047801900f207948c044d1811e27b40db89c90daa1bd403b8075002a006403c807b03ca28dc4408af90c261e5ca3a931d09a24c845468d350cae267a0dbc08f008208fc15d81b71586470a3bec57524911d9e02b808f13de1984332974913c5) (ReplayFast.packedGroup 6 0x2c2c38189f100de01b4038819f05ae0b048b540c78322089c37e8aff0dee2c2c38189f112d2269456f84e50b9a2b242d8805500a601140278051221a47bc93c907d026a04dc0ec81d70816103c0639336844f013c02a94610321079e35286a909b106460c88a9315be01bc027807316362c8c55b85970b56607c12090808323079c0c8846704f9078602a804f00a240bc25a90ec8323089c0f0819100de01b4027819914b616b4120904e85b70634877427d80da0074011807308060f8a113c1e10322079c011807308e2100426e822708e201bc036967104fa11ec0cf919e84fb01bc036819f1ff909ee3a887550ad1089e027827a8323079c0f08983150e0644547421ba00246c423b91a28323064411341e783c2079c10d8983044e25743f995a314f9089eaa08a1a8437079c0f085b304fa089c0f0821b03ce013c2ea827b0a36184402a84e305b627d450392c9301a27ec0b58a030ee61e2c9e6895d0fe651f44d6874505cb153c4e842db89c601541728a69301a0b6c53242e58a361b5c20e92c9014e05ac9fa94fc84fb078410d81e700de015400f8971025a261c2d585d504fa138c4cb980d13260b6e71293cc84fb25c409190ce84f741f4120c06f00da015413e421b848209ec10d427d833e1dda13dc1e10482079c2d9806f00da007c00e804f00a206640bc944c848307840f3806f00da0154027824104fa295c0cc85b304f646ac25a904e84fb0b9c0f081e70c2216bc365822713061754000950b14361e041d795270ed22a2a13dc06f00da06648d8422783ce07843f0852083cf07840f38a8f044e090453884dd00de01b40cc85b123610906036801d0dae107423e92f0844f268452883a9151e01bc0368055009e067c1dc90ea843726744bd880f12ed079e5898a8f03ce25c43b787ed12be23bc3c1821b0f4a0ce44bb421bb03e261a102c80f12f5079e0f087ed12be23bc43e878300de01540288071141e1dbc2ea851b03ce15a43cd8a3b06a22bec1d783392d960b743d2832b0c7a48f42ec923e83cf1dbc2b587a5067228ea0f0c8931535030e22c84e1018612f20dbc015047225220d2d8692896085427a86d30dee118c44d84a501ea0f84026938524560b3a0d0c4d709a61ae20cac385070e0db40adc0010635050e2a994ea827b04f4c0f82470ada2f2a09ecbb5176615d45de40d782b605040a285652b95034e9a684d71159033e33e9346813b131406c80d50a22142c04e86f919c5032600a96e4811f205445280cf001a104a03dc6bd0d7e35ba03cc1a3037a19940f04077806a037c3f840758996035202ed32d016e098cb624057810201fc34440438ed21dd49c1404182c6017201fc8ef10fa1e2419c96cb06561984987403d80020dfc18b4033a33a0f048c1401b88720fca00cc14f0279005e27284df1b3900560478033002a278400d89e8802b00cc04789e9002a1dc4047803313a601e400c81e5002e27543b3985d12764b9a00dc015007e005c047803313aa034c02080432646355435d86d100361a5c01e96b0807f005c047803313aa0e2c4e94033802e015c01f8057002e010c0698033136635545248015149a11845094057802e00540698043071a015c6aa8075032a0b6cc1f93e512ae510c28e407580ae010c0698d5515ce0054b798a3080af005c40080d28067005c019838d007f0e4c509403380660aec00a8017007e29244a18a130676293201fc03304360aec00a86cd007a5ac4a218ae6807b034c4a589571d8622741ad83c505b60ccc0d24033807a0e34019403d8082010c06980010c6e198499186d105ea086c15d80150d9a005c3d58a4b14861b9434c960912461cfc3f9885b069e11cc3db40338082010c06993230da20054019803d2f3628aa01ec0410086034c99186d129ee0052019c0410086034c00086370cc20aec00a86e50d32582449187433081006e04788590e96270a00bc84d01a5005600a8a6f01a6006c000803f00824b3c1bf89c9015a023c4f682bb002e01dc03a803d032e3fca00bc0d3002e5c141bf801b961e0f9c5584017811e2b0a00ac057163e034c000808f00ee010c03c807b05ea050c58286f5002a5c1400b872f1586093c4a28870802f034c00082f502862c1402b8b1f002a1f6c00b8aeb0082010c00d9633229645a430d91708037034c00082f502862c1400a86d3007a010c394846709510056069800105ea050c5828017007a010c7478a8d002a01d404780d713da006c26890648037015c58f80d300020bd40a18b0500f601e400d9705105e1bd40478ac3049e21c200dc0d300020bd45758057163e050c58286d3161e1c8457c8665007a010c747807b0036109400c8079011e079c37a8733151a005403a80d70c1a259c4f682f1007e00cc0209705158649dc8eb908724fe409c86b91f106fe08fc30e80c907a212dc0eb8a4f05ca05ec1b04017807a010c069800105ea050c5828e8f00820adc04789ed0576272412086d304e21adc25484ff2c66293c1c686b5002a01d406b8aeb00ae2c7c00c8079161e005c32b81e715f21994828828122c1005e37a803f007a005c00a8729233a400c851817b262e449a0a1c08f13da0b04383808f00ea01e416b8aeb0d7a050c3308a37011e27b4648892312564adc44e81a10666210c4cf41a1811e27b4069839f0349050e51b8079011e)) (q (ReplayFast.packedGroup 6 0x4194897818721f5104e209919c83bb0774847485b81ce400a0a8c151029643920eed089030e40a20d1c1a303b921665998bd7170a2f446008b6e89cb13942718b9285b70b6c825484fa24e414c0c390f485b70b6c8ca44edab2613b4831484d841a084c0ad484ba1fe44cc0c39068908f08dca2d82ae8ecf1c1cb1087671919210e070904a892b1254b604833848a060a40bc103027d12ee02484ba901b054c0a590f0900f0b0c16089a8900b158c0a348018da652823fec03b28e51fae3e887e0802312d40088817073d0c0e00083030ec91f2e8f281f323f506ae0d5933c88c3157423047b7840e079230ec78d0c390d661d883588f6305d427284e31bc11e963cd85688f47410c88c818721cd1e56a1390968f1718040c58189205d002614080088eff0a8ca5c477d8efa1dfc812847520391dfe23b847924e91df6938902108f64a1a378d065096a485a215c33b08550a360ed8411051913563b4987e86b746ec0be90a286630874366833106b503260b280fb01910a3606586f1278a0a3443f86a11929113e35986ad09b10a66076969d09aa5cc2126c1ab0532014c227862d2656093426895dc8ef7145c3ca9510836306c40f44777a33e11ec7fe4589887a1622105c053041602223b3ccb109be325a00bc0171b42370a00bc0171b1a138c6c34763a25e450c38591488e971aac35288328e7f186c21d95848e1f0a8c26286b88dbf0ba40e64183981e060c62c839718aa0cec62b970d2bca2cd20c1c1830b8a31220c1c1830fa21b7c5fd873f18322cd41cc8c570e96175c0cd8f45230a0e1c61a800105ce1dcc38788f525c631043a9c51b2e6d1d2e2d98c568dbf1cfc60c8b350b9e31041d985d7181e0e5436f813918060b9cab1819b2ae11b7e62b86df0c421c3c44a473f98aa30d45908c0e8307173c6078c410b8a17446248b35185a04e40c18c5309c6315419d859127da43d4b0291828b23443cabb91b283072cd439f8bfb181e060c628879726fa30649538c54830731046078b350ba230b42e28c490f2a060c330893d121e23842c84183988231542e88c2d0822303c59a81390b8a31243ca85750a92237c46e88c111ee24b460f818309b6178239fcc55181e0cec2e88c2d04f22cd4065873f20d2036407691828e7f2cd4607834d2afa000406c8f0701ae40dc09c8c410b924bbc829470f8fe61c3a2c8c59118691c8616f835a8b2b11b42ca470d8bbe25343db46c9a74e5352363c76d10951b0619c87890f490906120965112961eda35ec21d0ff91a7604294e0842f084410b815a8d335e4c57b420f8426083c1364063ad8a018a34bc049258210cca3b458781da5a62066c14f0b0e505c00c400b872e46fc3e2400983e6213c40980cd0012002c46b45918272164233ec235055d19e63a185388cdf193497646678d7e0b049cd87b6857b0af4baa43df88ca0f7a331c0bb017a0094aa446578dae1ae49b0823b2c4600c231fc6bf1bf6620231bcfeb2046150480f462f812a05e2315c39126b6257495b87f30f6a1d0c94d4623871a4f4230fc93d12164daa30ec13916ea4b9200ac0151019165600a886284670054119458f802a5c5a2a9c0152e0514a600a90a48a4b00543b14521802a55aa28ec0150f950f7600a83dc833b00540ce450d802a4fc2279c015252d138600a937889a300549ba44cb802a4c0a018c0150061022600a80888977053c31744b78b8a0ee2257c6f52f9511ce1f4890b2be111863af875b0eaa5fd2209d053031a43d209dc14d0275103e0a78541096a199a205cc4d0099100636397a287df1e24c1441b7814206da1f3c3970d910f360ac96a687971db4a8a42f58ed60bd203ac0f100e90e7e21788ea807b0b9c01e43618002537a1a8c001298d0c5e0008316863b000418e431980020c621a7c0010efd0d2e35797fc86671db4423432b8ed6575218dd0b922dd0bd63c196f684fb1dacb874241872e5c62113c03b2d7d088e683804c83b316e4a5941d7861e58a20cfc25b23b106463f992b705be088c34a835a826f005466c93c8818f013c02a819103ce031c09b846b09b2480437b86fd033e075c56989e715822f8c1d8892712be2574469887d0fe62c1c1d885b303b21d0ca96867483b351b453484a507c2107c55441d78322031c09b8055009e067c23584d90dfa48040eb81d913be2b3c494895d0fe62b6cbff85b9153507660eb80c7026e089c9e6895d12c61fcc3fb81d9158a0fbc5594227818e075c0c8813700aa013c23584d90dfa2afcc40895d0fe62bec0ecc5b32ffd075e0c880c700aa013c23584d90dfa1cf40eb8acf275e25743f98afb312e2a920ebc7430322031c09b8055009e067c235920103ae2ae44ef89290762257c43e952d1445075e0eb873d018e4ebc4ae87f3026e2b14c4b8a9683af1cf40c880c7275e258c3fb8137033e11ac037806d0332075c0b5805500a215540ec85b3147507668d590f30a8217720ebc06f009e0fbc31185b31565067e02a804f08d6136437b898d1316265cc40895d0fe62684c4b8986826f17340c84135a226061c84240c78322173402a804f0322089c35781e7018e29e425286fd0dee04d45648aff16162b7c037807100e62c6c95585950cd215d4945413595be04d42ec8191044e1bdc585870313e201bc036807100e6067c16b82c10b1d04d611381910dee) (q (ReplayFast.packedGroup 6 0xa42454a75943e04e454b4a738d561ac439a4a718aea15b46f84a6fa24e414c0c5919c9237461448d917494d71c9c2844a69864a04ea2bfc10d00610c262bf8308925324a48cc4a678ed25b8a249c4933119105620a8e050b6e398a2bfc57f0a5614b485f4a618a66434a52ac0fd14a9296e0a78a5a94bf02a424dc0f709364cb2122c2451fed296e0aa90e494b300ec01c9152948f291c8b6904d22fa43c4483915c94ab017445f849a949729245254a5388ce11ac2844a518b6616b46524a4f8b6616b473c4a4d81ee56ea345c0810d15292e33a950717dd292633a83a3075e2e2a523d16d01c241320b9cbb302e62f2a522c14d21e128f61a780c084671be411949e18d9a278241fc83f147a2e3a521c7692a9928f61d88c84907f0ea441f4a398b420d4251bd0f3235615048da4a1d943a462a122c245229d28d6b2d866c84bb097472c85750ada39fa518c7e3231d17662ec91ba94571b1439d46bd8d9a1af2514c6ed0ee61cea198d2b70fe60cc2513c05f2309140e365841889fb140c27e8088944b44640bf8ff694470214c25473f83fa1cfa510c10d2fd517668db85d9236528768c485d9230d286e3f0918e8e471c643914a19901e2c8473d4a15968e2d045908b4294271aa435787369423013406882271eb5283e35a86a70c26185c0f692ed30c61de226cc6f709ea1364a254a0d8676002a504c1751baa61946bf4a0787da1cda502c31b22fd1a8e21d86a288f7013423d84751de1280e35686a716321cc204ec0f1013902e605c87238e461ae2500c18b031a4372072d16f01ca40024ffc163089a165a21dc45508a21ce2217c04d087610bc7df49fd86760d0466449fb8b3a50da4fcc19b1e9d136646284d893ef0dac3b249f58fe616cca7e49f38d9616bc26e870c93df16e432949ed873a16ac2ee87f72a9d27a63ba8cec93cb0e34c1f49e3866a002a4f0c6c50305277e01397f693bb2e6c26e8baa93b71f9c7a949d9864e34ba149d45905251956148829d0d710a0e35f86552bb109fe8f6827f050641724ebc9d713b206240c5903693b340f40c690de93af41dc88581872279105e1e8842f082d00468d280112359275682490ed030e447a151c2a30341274e2ce942a93a30d9c1df491daf2e2fc2047c91d011e20a24d7c497135d273e810818121a1272e36b86809393055c44649b98a364b22361d26f2226063484245a9848e02bc5da41df8b6e077a14ac20705290af636182bc8b17026c2d441f183e2162a40bc14b2b850db607989b8823304641b647798d5a1de2232c14b102d0fee23283fa8a3b1d6c020437186e21472082c037020901e60fb80788787459c1e1903e938f0e4c1c68b6480bf0e6402f498fad8a263a4e1d1ad2d6a46924e0c0fb0a2126fe38387e493773f9c0c09088935b3f6c0c09028935745cc82980e10011263e4c792f092cf43240be913c929326b45cf85b7177d1c2e4a4896703021c2a43bd26f24960f0490f477790ee16ec33441cd84ca4bec03f81cc8cd319a44dd421b8eee086a4cac6a50d560ab23bbc9ab0eed263684b89952315248635f937a83cf118c0f384a48937126c4c645678ace24847f68181211d24860bf817d1fbd1c4649087108dbf05f436f49bd914246ea4ddcd091c1526e6b2a95bc8ec72524385817f0ec526d61c2838304ca056a4d9c0e301d241924d7c70f252526b62dd85b917290d161a29146935711e423a8ffa93531f4c3b24009a2e6414c4cf90f50012458a4d3cbb517ae16d45cc428d87560a321b6c09506da05e24d2c59d0cd9267e8c190f5064e458a4cac17d2231263e36d82570d712636b6292f0806700cc8b9435b86b6449a36fc1811fdd08c636f82310a5126260bd901684e71b6c1394985a50e43440be914292f301c416b4975a0fe450c0c3910e826b04d48a3429b85364d324b7d12721ea06248ce470ba012409c385902092cf259c856460f89a6183a4b4c5c505a9259e86b870b21a125269438945a43e1c2c9474943a43e42b42999214927f097cbae488d911a46ea49cd0ef2096061c8904931af560e12495d30122e524a6879818d209d249e59894c5165d24969ed95d092471b5c20e4907829a241a259c6ab0965029623480a483634bb40d8815a923f1a9c35984a492370f048b249198d4e1acc25646df8dbe0c5248bc36907091de635a8778922714a418c490badb61802439c4e510e6137c5d34907864e002247ac08711e923fe040807d0b2523d60418592915b5b1445648eb84c250b2470c59b0d71237e87991990312449246bc30f04e1230e0948519070522fe12882630d710f8e1f180b691671aa4a7648b18d4a5f5a336cff72ee6425a334c66d0cd2381a456c467016d099e06097ea84a7094c13348ab866a34f2451c22b29711ea636d84aa8f4f1e9c39e87a891270854b96488f87ce2d941c88b7a86531c041574269a1fa488c19491de815309a405448898d525e3a3d8c7b1048d220635f86c3306521de45197651d6905460a89089029a4252439c4e51731218e3838cdf09c6336a23fc47f048d197632e8bdd0cd22f6a421d08921320634814465d8cda19722a2c6ab0a891e2e0c491188097012402540078582001a300c6010f1640e40c690d890230c8c87044ed89da03a442140d18072186c21d962e80ef01dc40880d08097012c023903090c3) (ReplayFast.packedGroup 6 0x141b4836f272e168ca37922b19f2104c4dd85038e4e17648c985029377066c01949adacb623a203bc1fb00ed269e4d385b10b662e7a490c247082622f65e98bd712422f62281c24707022e645eb8bd90dde140a030c061223a06344dd89288703323465a8b4b0b7624a2030c9ad209d00160cd806107023d0c0308381033602a403088bd070200140cd8b19131a286c5d385bf0dea21c400994ad06463eb43f5891a917b01841c0819b000a1e5463091890fea463c3f587e10b9e04f43c5d1850f16439a456c32722b501861c1819b1e8622f4097802b026201f4041963118c21fd41c1800503362c0c45695c9277e1f9c3f587e10dea18042e788bf027a01845824b03800a0e0c0cd8a250b3622f463091890fea463c3f387eb0fc23e1c2e885cf181e28f6300813c917b0e0c0cd8f43188222f40028383033626946208a3d2b922c043e8819b208646248c2813d03164462580c7e1188128f616a88bd8b9e1f82166c6d50dea5d7c07b82cc90c71f5401947b18b3623aa31cc0570d0202dc31c802911791ca643187b08543066ca15400585421f842e7965b000a0e042ce819b134a10c4ba28fad25ba0c2650e847f22e90a860028381277d0016b2d819b07060014054c7e7231d001662086d503360e0c4d2862f022602542d1859d241a1fac3f085cf0ba21f243e695ab27f20b545848b010542024c526872916060c240028471231a108c10080a9009a003c1138fa6815302a451e4c4183360e0c8c74c358e361c94bf544938a22144c2499708934b26943ca4c2d827a46da272d79109c9306607b8c19099a5d7a580d185143a2c042d44c1fab765b6c96e84131709306624c85089603091c0578b01074a36a2607c0db30d60362601c17517762fbc4798bec938313344e04c01a0d644040c391348397009c0e546df8dbe3f8c0bf909097f71b4c20e4be38e6e1ce4379868697b7193434047dd8fba22325e8c7dd2855270ea6c949b138528f631a8a3c974f1e5465d898c948b296c522917c970b17642d44b7580fe020c7284b2b821a18ba26cce8f08c64cbc26c480f96562cf4594880f1671109698f84249687098c07a975f08ce22fa11ec23d2b812c56266849a8cbb19740ba867517de203c5c54995932a48aa431c34110c5296689390f523662c540848a58966b492c85d818120212cce85e913502fa4942481c90324c52be611794ac9207405c0c090c484d344e4862817d24c507f60fe826922020c9c8f3408daa66240c0464a87950e400a4fed18321ea449c8ce8b15236646948019163021200ec07381f513f9296687a905314b2267c57c49fd829a27f258fcc7506b50046893801120a5033e06781e486471aaca0e40cf819e07b2004c4ed02a200220fec269064a0c8c87b40d183fa034258cc131025e01f4b854b1784120182031c0f700c52be607188a6948f296c5234af58d6622b253bc25704d61ae20bdd01502f644da21fca77087e4a2a578caf115f233ca512ca2523152a2e88d817d213127f619288a691572bd44fe88aa901b2034545814f2111082e105864f00ad2c5658a91af0872467a58ac43d086e468214ec0f5053a5d7a587c05b26864d5a582cb0524092c2684b815323112c16913910320da241c8f44b01848e02bc64f4afd887a200a431c86319bd2be619d8cca95ef333419d8cfa90c7175c4318ce095eb27f4675401381ea004cae0417b82f6430a578c3350682352a577c3350682355a3c9c39325a10f6e76183da85bb1e4c16e4aeb80da34da16ec6eb05b914ee3c8853a95cf16c42d68de695c71374c18476f8b662ad2360c76f0d8114063c187690a011636377858c95c30adc5028ad70782446c0bf8ff888d352a42528469264e02049784adda22a45bc0bf8ff295af45fc56b911695b7445c8bf817d21292b66ba9917e95af05fc7fa4ad5869a00ca568c33b15a12b4e36a97b8852b1e3414a4ad187260f120ecc51703b10b760ed839305ba0cd4b9144ab89fe1b4c255445f8822230448684c108be0fa2565c2c90df26152561c9092ada556461042818dda1044239828109812aee446961d13790a563c1878f1aad085614a82152e912ae680c926f0302432229fc38b0a7d1e863b487a08a7f1da429f4ab78bee461220dc41108352ad63f6886990d255b229fc2e130be2174c2e853f10f60fba559c2c927f2609c7c396db25da2222311c2e10676188a01fc2dd007d14d619a85348ccf0e343334ab181c644acac74183a8861ecc366818293d31dcc4f44aad817a4bc424d95c109421b4c04c84a495571fcc4454aa78ed2581cab64aa3846a60420b1c1632cd12a760b494c895331be416497248ca716e43294a958fe65762329c78d0ca52a361db80328b2b59c42ca490781c2241a357c6a90d5e1cc246bc8ad0b49230e46188d7126122b635486af11592a2e406909e951307d40ff91dc950f037c8294a85abb254ec5dd444980025fd2105c449276e082a538c9c714e12a0e1a0833516ed29c65a1838b168128561cc838f072a31aa500c5250b4920ce538883293bb021403e85109067379c2bc8dfc8313062483a9109030e44ea0c4ca012076062481a445daece1172272c4e513b90d5650a8b50841f083c136830b06a90c4618891cd1066404a53fc44b2e9d29ee02f888e94ef110421e9284891719541dd407580ea)))) (q (q (ReplayFast.packedGroup 6 0x4c544da80d30772248407e95230b9a1c14abe8b172e8103f62ea84cd0bb2307c54e84a481a73e1c37983bb2e8e104c13f8354808b066c06980fd008a001400081eb060216643b287d30f61034e0cd80fd008a00141bf800103d6500c180859901a507ae4e980fd833603f41308045000a0dfc000888d060226f40868143afd616844d440a9821a02a207ec19b137a0014022888d06020c1c00085a101a7218c3b240a98dea1b54bf540458336034c022824f04c202a4002837f01fa500c180814302ae07ac2df81572306166c24584a912de27fc09491b721ea04f4601919d23660c942e684e316d107ae002800103d6121c248848b0d7235544b784cd280e17548de95230cb907ae97c85092f2213da0a1c59d01a503f606980a90b3a2f42069c19b008a093c13080a9000a0dfc4de87dd0b1626f43ee810d02d627242d197eb0916104c49080d30f5246cc272814281a703f4266834b14d501160cd8005015201141ba837f17a2500c18785bf0db609c41158a8c808b167400280a903361f74187888901a61ea41bf858b02d601144e483b91242282c0a140d3815200140cd87dd021a011436d869d025502a605480d305425a14002837f01520b2406983750542500c8c18301049e0b2c36a8001077616642cd81570eca27f4475896f0aa21e6c38b91b703d646f43cf82fb16ed0dd60cd89bc81a71674002819b0152093c16486d506fe22342c5830101a5050e44685d913fe1df48dd85b31b2a38849698c8e81a7066c446810d000a00041dd89fd1392168cbf584130a9a140a054c0a9000a0dfc0cd89bd2856500c2cd8f87151902a600286d5033601161bf859d111a0c3c08682710d625faa002c0a90d6a1d84002804506ea1fac9ea408d809a0f84b939745123d01161c380a90ec2034c0028265196e02343e885190b3a02a406980050ec21464206800f2cb2066c308834d02a227e409b85cf00e601c4022805300aa59c416a882f08e23d444658a11081616b4566408d81a602a4002825f04ca32dc0cd87590d5a1f649be8369069a5a3c04687f519521a247d0408d81a602a41a693c9011a1ab43538cbb0e6d02a6069814301521f2c1a6819b2b9245d482186892232062c456d18f0fa246123e5c19b0286286a394ca890f950c26389871f2d89050e069838704be066c0a183090b3629dc3e687d715a9050e069819b070e1f8412f8ad5069a1f84054819b01a6572445687e103360c24069872909461264247849f08e202a400295c9069a0ef48c194d10d12050c2ea456385aa30b20a1c53d109e050c2b189c28e531f8405480d32b92066c394834d2306066c53786888e530d340cd80050612034c1c3826b117a30648d9822f23061ca4bc883bc917b034c0cd893f15aa00141c380d304d60c242cd8d5e9167213c004430981520014184819b131a5fec2794309800a0e1c117830911661f9c3f087cd10e122ce069819b015257241a6835b115b1fd4427895a90231bd4503430981a60e1c1358005015259c418487eb0fc21f341768519263a5b14177846d00610c26ae4819b06b61fd45ba884f2b22269c344924a85131bd4369849b05121cda136c9b90ba902a62ce819b04da02a4136819b01a6001440887e10dea15a44508431115a3eb418448ad8b9e4b72450c6d50b464c72408c26d277d194639b97250da65c9a2b4d745149a08bc1f6426d84da1f9c0699875000a0da44d6426d800a09b4069987506d20e1c0cd8ad50fc21bd4b83426d81a661d40028369033656ec7d6826d0fce00ca136c0d32b763eb41c3826b30ea00141b489bb160a1f82094c8bd048d034e09480d30ec2001435a837d0fd64f54069c0d304da0d3434487e7201d117652389aa85f70bec192881085f722b4874426d81a61f9c094826d0fea066c4b7819b01a6591c8c7819b04da1fd40948005070e26f442782fb07661f5c3288c0e85f704a40cd80d3137a00143a088a107120d348c197391b5625743f995d919a509b6069812903361f9ca1541cf916209b44599355039d034e09480050ad21bd40cd834d01a61a2456b8abb22e9034e09480050ad2034c3e885190eae1f240cd86f516061fd4a42860100fa1174b5082fb070d2c0e00281290ad2066c37a87950ace2aee1c393910b364c72069c19b069a034c4add1830d132a0c5ab833b16bd034e0cd80d30daa0e1c8c740d38d1200140948569274a256c60780d3099e0c8c0d0495b8d121fd4094819b109d1a260cd868890732ddc2ba8b6c8ad304a4002856903361e5441c87570eba256a2b4c7e10ad128d60a6815521e127f69c685d48e071c0c3c4878f17e51c0e5bb878316f516365a08b7b16f216345944569825200140cd8703146a26f455d85d50b32166c1a6942b0fea318429e939105da0e1c28c822f263a0b2c3ae87270de64d142b4934113f92aee0029397070d28d638189ad83362b52381c19b025226f49c8800506ce166c25786b88d1304a4a154683899e5192094c19b025216744d641298b3a066c0948a3489271a0c0194129960600141b4836f03360e1c3f389c9111a2aec0949313010a020c03e85a309261c0c2ec93eb048e1a24a41470380fa02143f383870336124c2ec8921292a51bc38188eb00652c0e00283870daa2c0c582c6f50b4633e2581c19b0fc22234094807d2626272455d83870daa) (q (ReplayFast.packedGroup 6 0x11400987eb000a0c1c18280330d6a1a9c1c2827119761ad43538271047e004c46a87070d66184c30a93c9241229349fc847109ea109408d842f1e56003c026803b07c2173c16a8f511e7e2034508886f1e220e644e340138d5a1a9c0098732808b002435a8761000a01143f5808d04b2056c031837f06fa2fac3bc80fc80c700240468259008a32f43958093009a0f8435986a7070a097c25485bf00c502360048005008a1fac35686b50ec21a9c0468735193204a41be859d026e058e0398071105d04a635a86ad055a0e1409481632d1e1ad435682ad0b3a06920b1c59d02d904a61c2804d07c21acc3b086a7094a04a4b3896371369023602287eb00121ad43b08005011a058c2ce837c82c70e142ce8163304e05b4b4781a5995229c47c88f291ed63df44838efe82db1ad43538271061e50da046c009008a001401987eb009a0f8435986b50ec21a9c0b6837f06fa023425688e90ba2288cadb416d8ec20e1409489b516564f220b1c6130c2e283c0f684cf305504a635a86a704e20c3c47440fdaeea56da031c6a70d6601341f084a50c223d0478f8c230436276479e40459ea60022019c0090fc23d4a009c8b90e6d00260cd80130012011400280330fd61f843e483510b325eac17387e12ac6018c57c806d0339018e0008567060e5b34bba8062806701141c240138012011400283850fc200463e48a38801300442e7800902ae00440028045070a00cc07e9697137a004c2cc896f0faa0d4207ec00902ae00141838011006601141c282e72ac603f4427801305120b44094859910c60d42094c045002200141c282e70066558c14482d10012055c42783071376011400880090faa1f5c020849b170903f60048157000a00440198045070a0b9c42789a7002602ec11d837d237601de3ea859906a1004e0048157000a0c1c0088033008a0e141739563000226f48c185990c8e0d4497e87d5126203f4c2882fa801300442e78011006601141c2800505ce558c000800900ee004c06b8145028e056c03e802525f650aa03bd6972855004ea15884f05120b448b98007166d002601980450012051403e80bd285500260088033008a0e1400282e700020d6ca1585992d2e31d449f80bd25fa213c03f957d03620022008c033008a0014000838505ce04a412e853d0a9a156c0d2826700220c1c18785990f4a05b403b969718ea127c8c18a3502c624c4358823530a2004c3948a5882c7460c51a84a3091e0d9c1de95c10caa0a9c4d54077808a00cc094800500020e14173825d0a9a156c0d2826700220c1c187859902da1d943c087a50b4e460c2cd85cd02c60d9c1de807723c60aa4c4d81e70d72272c1924163870a24c411a985105f6163203bc55f236e296c8c18367077a09e4c4d81632006414c8ac949b266601da0b1c49710125cd435c82a702c505b6427896f236e5a5c1de8a5b2006460c8ac91ad05520a9401a81fb0866079c4cf816c8023156c29e942b2d2e31d424f884f002246ca133c5650aba0d4212ec129000a01141c282e7006600042cc87650f02099c0ab8647034a30b42ea8045109e25bc26b836710e20a848db874123224ab412e42a1848e02bc2d48c331cca4ab4c16416da24e46cc0b690f5292e216c45342678252166c2ea8045070a00cca159697034a128ca688563077a29ba0d2c5bf025301141c2803306b626f40d2812904d90696150835a82530694094403386ea173c1a58157000a000418083750a9a0c1c0228385122e0dbcadb859d00fa0e94218946f082616a42ec89dd1446099c0194375881601141a595b702ae001418389170b3a0dd4249440b8baa16741d2c34b2b6e00141838045070a245c1d281a509250e96022838506de245c1a585a32b6e5b4c0028307074a176434e872700650e9612380af115216a4731868f082a0e745214375808a245c002834b060e0e142d186f519f21b4c2e880332796104c4d391ba869716741a58045111a61d4218957d00650d2e0228916864b24aca41817483cf03c44d74163909e1172094c1572d2e09b458a884f025217644ff816303cd0a8633189bc84cf168c3938bfa83d70eac1d28d20828700a436886d309ce58f439c40fd96de20e48db40d38d621aac5104045833601143f087e70dea034c07e859b14ed03f606980450fc21f9c37a86d511c2034c00280450fc21f9c37a86d500020dfc3e482670fd608ac1bf80010b32173c2e887650892228c180860114e2429a069c005008a1f843f386f50f92034c12b8a7710e2167c2ca40d3800a01143f087e70dea1b54000837f0f92099c2b383010eca034c2cf86b881a7001402287e100021f243f386f50daa0dfc1338567060e1fac127806395c22b72022c19b008a09ac12b80d300c600141bf95c90b3a166c35c87d70e0246745378a7080c70014022825f04d6095c06980fd06fe050c59595c902ae213c00280010b9e174415085a90bb2018c4ee87d32d99050e002800106b604640a180c10fa64c5207ec8110599034e0cd80d3000a01141bf95c907724674537888e81a716740cd8005008a095c135825f06fe034c18380fd03d50a8628e92dd11ad07ae0f589b902ae57241dc884f134e21da0f5c5d52f222a3207ec00501a601141bf8b2a81a70114002835b012a097c8b9825704d60dfc00089df02f2572408c81130b46) (ReplayFast.packedGroup 6 0x18e30986110d02003c303860508aa280a007c10b0c26018c007805300aa058c7a78c6d159e16cc57d400f821601341f080a9123258dc02680b11ea2026c08583e10152247c22884710362018c35986a70c26185478585970a6605240b4815d02363d0400788010406089c2128f488163042c02683e101ae02a603181b101d6026c03194f1158e3d4204dc10b009a0f840b089190362026cb1b80b08137018c08586130c2202a404d81b102da58e402683e102c224649e4840d088a393c2ba8f4c82db16cc73e416180c602a40d880eb8c26184404d85ad0b620612054cf51021601341f080a901af035c48f40a98152035e46a8f528153042c0319639082a06c2031c063034a17b4019c16300aa01442eb804d0c22335401980d709fe07b405480eb02c216d41f88aec82c3007c00e86110aa62abc3328aa081af00cc085816300aa014c028804d07c21d64356816d02c2246446580d7023621142958fbb0d31035e217800f009a00ec7e68f3301ae3efa019ccd502c6015402980510216184c7e98f751f7a110c01941a580c6175c085804d07c2247c10781e7034a084cb38847a842718443098a6d14ca1994531420f821601341f0891f02c601542178051001e014c01d8cd50152110c0f6847b08ea232c7e18fb901ae3cb20f6c05500a2058c66a80a901d6014c3098a6d14ca06142b88fba834b013c02a844f021601341f0891f02c63f1c78284751a82295a031c1a50bda018a0f5d5330c2618443348e0904de383a0d2c063021601341f0891f2792170447f96d30349079e08585ef1fad018e7a985f300c5061630886132cc5018e085804d07c2247c0d88f5303ce1f6c0c286ad0d6a18443538613279204dc0f5847b00c656dc5f5808501061a1c39a83b9197a252415a83591e8907ae08593c9009a0f8448f86ad0ebe5e0cadd80f5152247fa0f3cf530be6042c02683e1123e07ac0f386130c221a049e48137165611ec7a88777044638220f5cf530216184c30886811fa6046c6db87de83cf184c308868103ce02c408d8f5083cf184c3088681021601347e58fd31e3214c408d41b182163d3a0d2d5bb11d105b6028805502c6335405480eb0c220584422822315d1058666a816300aa0144308861315822b94579826f01d5042e085819b1e86042c004411b8c22184c739811a821717ac65c408d8ec20e141c1808d01f20964985815a811b1ad4353808d021504a6b358316823718443098e7082171ab430886a70c261cdc34088db2c9605d207ec4751f91035e29584ba816302c402640b380e601b428540b18a5614cc78b40a9809a184452e8a9707e22af2046c30504e1018e4fd88e8807b01cc0368512802700140048013002200040ab80d706321d742e784488027004400480050002004c0ab80d706c1004e004801100260014000815701ae0c5418c82eb028201f403180bd04b600f2031c009000a000400880d702ae0c641758141010620141748461062a004c00a898d2b92014424f83df046200c48c781c92f92025cc4d808c807b00240088013000a000406b815706320bac0a0807d0a0a1be41df891a802b044c31740138026055c3ca40138b3a055c33640118026018c37a801101ea141436996c51686589a008c0630026572400880050002002437a8015007a1b4c39b87d10b9e0b5451e9188807b1bd42df8505131a01f433196cd0f920b3200ac0630026004400486f501ee005424d8505131a1b5424480450a19004600280090dea02a42b4801105ce1bd4000865123b2067c165958b007902a604a86f5000205e459585a305d6030418e87c9033e297c328409b848e02bc08540938df23e1cbde408d8e260c2411e4045803e01bc095401581ee126428240138012018c37a8015002628942df859b0b9e1b4c46282d52312011451e4077848e02bcb4540638012286a00ac00900262894002801505ce0ddc03b80150026002484d8004802b00240098a250f2a00140008599002a018c17f87650f92463a031c0150012246c0048044802b00240098795077200540958161123500561dc8005002600248b28795024e018c185820f0029018e004891a8027167400980050012286c336810d0b42463c3e483511869004e0049165000a286c37a866d021a018c2d1808d0b421744049809b00261f241a8830301a65fac9fb87230da21c7c50e89ff06222854538409b800a0024031866d021a286c2e880930b42023437a918f0f920d4406997eb10e24fdc368838110b207ac8c24093a90e026cb8f8178811b1bd445080a880c7002450d80458fa2463a019c63d157d00563c58245101d004e8c78009833600244ed801300121d84002801504b2011405a80252922055c0ad40158026002435686b50d4e00cc022840d00c600544988c750fd61cda00ac015016202cc04680930fc2173cb1540938d5a1a9c39997ef0e6d02362e6962a80c7004c0048045000a00cc35687610d4e32ec39a8737042e1f8441785cf010a0512022c013001201140ab9436808b0024009859d006700cc20693c88067055c47440138012276c0028045060e00cc00486b50026084c03189fb04be61d407a8385059e0ecc498406391d261d49e44013808a002435686110d4e184c009955b0e69004e004804500261fac00283070d6a1d84031837f06fa5d1443540638012))) (q (ReplayFast.packedGroup 6 0x3649a6830100fa230a113c385054d02f62f4821300ae17042ce82272eda04bc05e4227844e1d5c0008387025e61b44d242278b3616642ce8289044e0af42028029017650aa15ec00f0da257bcba886b90f3a27dc4d24227801e04bc1a8879d2bde1014203802d19cd04be0978131005a089a109c2130bd217042ce80bc8427055c2f4859d0426170c2e0810f0e810a7690695b7044f02141ff421b844e19d2087c5e9021e086a02bc5c500ad018e3a68062852755b4a9d95591be1042e36a829280af170402b85e902150a4ea5b84af020d03165f88bbd018a08c212ed2bf1cfd042e00785a70b3a170c2cd810b026e06940ef86d51f0e079e0f3816907760ba45e6883f24d62efa0b4c00f2eda4c7436e87bf02d2257c5e68bbf16c223bc5a741e797e22ef44f78b5083bf4c240d281df03ce07b65e68bbf0eda15c4a7c8b7883cf2ad43b482cd24620e245a282352f55077e5f88b39175a2ef43668a28826f0bac8db410b801e042c9848f870776017c8ce410b801e077c36a8f872eda4c7436e86f3021604dc0b4988904ba0d04a6c8cf482d3106455a86cb053904de09b8cc31c3a3a6c7238ec9073a116417180cb082261da09bc043073a55ec0b4410b826e042c0f341379c9604dc66388b70196427c607904c821755b44ab91b704ba22740f6810b07124ac20f3ccc51cfe392476a8e1f1d3a3b2c9c080cb08b2104464a895283bf003c17f922b046a1aec36897ab0712079c14a81df1486283415e91b683bf0a4c6318e1d1d36391c73e81df1d790a4ea928ac283cf0c0c0f382928607388409b8e811d820fc48d041e7ad6202f48c791b3234a255c0ab8663070e22740f39003061e625423b889918090a4e6328e7f1c923b5470f8ebf052655a217fc3bd2f5652e4300815701790bae1658bf285d32ad45d18b45110a2dfa166cab514862cb43678b9285972f042b88bce857b35342b88d58856b046c30042adadb652e49a697c2854f0ee43c541dfabe211640ef896085430eec513429d9bba32243298dde852711644a981df9176077a144c6b1095e5eaa137c787067604e4a4f832e84c70e541f7425d82ae303c427425ba69a003c0778292842f0da420941eba6fe2db20d8d4cb08250586aec81eb12964a749d798810f1e2db202bc1b100ae05842e28bef0e8228220b0c11f0b4e17a42e085c3048a1d0410b8e7902c246da10bc7bd02ea53dc10b424582ea2fb45dd8b9b17920914aa840578362015c10d424592964a744a888d30ce24dac5d1423197964dac5d6421b82ae17a42ce85c50b82170c118824517422fcc5e78bb104362f02118c157046209145f88bbf179a06142b8928284631b840ab85a7048a08c212cca9512b909160f3892a847b1b84118c1a527ba5762113c2272dbe5354aac8dee844f1e3c5dd8b9b072e54aa111cb7b17222f3c5e0852317e9086e2b884df2505085e3c1867514962864a948d90836306c42f481750b4e16742e285c10b8602f45f78bed156a2eaa10ac33b02e9070600785a70b3a17142e0859b231e50ac1c1838714ee1d0436e8bef034a07043df41b180ae17a42ce81b083d757644a5929d02d90506007814083cf213c14d896e836324ac8c7893f285504ae48590a680af015c2f481e70b36170c2e085c50b3216742d3812a82c35e040ba412b801e19840b08001231e0c043b2800f060e0e146aa86810d165e2c5ed8645025623ac0128a8d01aa60720b0c157026204bc03e802501aa213c0b081b1034a07049d741e78b8617042e2810e82c3213c0f3410f801e16642ce81570cc2169c087835105ce5db48c791b7060e08540b081e7026e46cc3a0884f03d62b0c44982a512a645cc3ce88f10e12192c9b7899f292e302a10ac96f06fa06c411a800705a245ca0b0c7810b4e0e243e1895d0fe62b0c3ce864d02c21d044cf821482c305845cf410f82ae04c4097807d004a043c06a8519109e0e240e081b11b56079a10ad2ad1825084e1dc896e841f2f2433a8bed1776583c5c540578b82015a0f5cac312a6254447888ef03d60af46128c65187a047462341c192be257446987f3150a2d845e68bf103822efa0f5c1eb194d07b667b97331a2d07ae66292f7195d079e5f98ba117ea2f3c08e8bc0836305d45e48bed177604745cd41a58f061e345e54141aeba098c14e41379daa5dfc740410ba8564674b6d810a817b50acb6d813680af17a42e2800f0b3616642ce918f285624fcb6d917300ae0e141c1826b04ca29dc6aa80010c725e2c32286490dfe57341dc827f0c020d5202bc00f28565b6c0d2835105ce5db410b80bd017601f402b8025028219341a988b2834b50acb6d834d2306046c4278688830b2ebc26f8b9e82db0e746d54169a73e4e1c1718e2c82c705c45e0416192c2257445d87f32ab22fb45d79367167504de427811b828a2c740a3410b871229ba07ecaef15ed033e3db80ce81d701fc10a40d78bea2702058c4db087d00ce37280328153121453f409b80721cfa046c14f0d2d018e3c88642809b038c2074033871a4d22007c04d00662bac0074033801e17c42eb804d0066083a026c04d0336003a026c063001e042c02683e10135018e054800f009a1ab4353808d0c0e1814031873101fa07aa046c10b001e1accb6893c9022204dca9785f5011a240a054c00f0216346204dc5f5123d) (q (ReplayFast.packedGroup 6 0xee01d856b0bd61182026c11329b5003600691728077179490e400d8bd6175c2fa800d243e17c490e804d215a00ec0429215243244bc2e080d109ca01a4246811081a311c423c836d2011021690c843d029e44bc08481330a5623b4b3083d110c2485c223806880774864897803b00d305fc804403b8a82485c897813301e6111c83289b310c200ec23884752dd2485201dc541242e150c29e843d029e057c0248ab1096252a490a852b010a132c91080d1238e00ec10191fb0616599a01dc049029e034401d843d255201a4a0288c911221e7c278832b07f1021e01483d907c5021604381ef08460f3c3fe404d801a44bc0be921e801b02142f5921f001a0cf4856400d8b8617ac90f808520ca06d400692150bea48642eb96d3243a23448048479009a485c2e094a8810b03b40f390090566021485641b5acf642b42f5921f0a5a17c490e400d87c259ec00698730bf6250a006d67b215a00340f39009010b06042f5921e801b17d490c967b215a052c263820b086e00ec02485d7136613a445a88c9118e07bc40e889f102e0fe41f982f1036a00348e381d30109131e25885590bd6487c19ec181010b402404292f2841711c423b952f2011072e00082128293131ca54408f82ae42b2042c0850bea4862042c0850106175c0ac90fb02ce48740af90ad02ca05240799065136610f40e592170de2150404788610bd654bc90f84710a31072e90e90ad039614b4c39921f093e56e20e5c43d136600dc8fd90fb0abe0f948e381cb1032207c410820b10464ed446684710b1256ec19e88611c21072e40b82f124164bec13281ca841710f48fd881f115e4ed4278872904061c1c105922087cb040c1f282f730e11466296804c8a0b5e94a2642af877a12bc15744f5873a1b22270c051109d015e02b860a841f1cbc16b40af848e02bc01f4077841e051a01fcbb50a32255c44e82470a3a30cc03b8da9007e52dc67683410a0a327c1cc83c6807f147461984f51cca141464f8523056e0b0472f86f5007e1f44c05403f9cc601dc6d484f51cca2a6c282851d18662ed429182b7193e0b0472f84e119da350c347866127c63974123803f12a25ac2270c6f5045e1b540b4837f2eda08b427045198a3a30cc73180771b52146423e94431cb5148e731868f048e1da43d982471a86141464f8957113a2b4228ece630a0a327c15d82471116255c44e8ad11a85146634789e90f6514360cd80128a170bc40024505800a01dc6d482e709ea3994281c00919d113d673182470d1e5ac44a5929d176a0e7427a40779a862ed403b957489eb4e7c71185cd2b3a393217fc2e705fd139e1de837889cb0f146ff44d98b8a136201fc395007d137e3b4878329cd0f165cb8d2d078a255c44e98951bf90f16a6a8de684530ebc3c78775066a5b7c3d9868d26b608a44b2429f866a1dd414f83c50d1a580444a44d99bfa136426f85a7172e37fc3b486730f69137e6fb82d51066066c8da44d995ce37da25dc03f112d036e95b87f30cf2279204fd4b9013e036a254c5b3121112961cb8b288947169c964894889430e2c950449b8bca11820c2c6d5030904a6bba88d90251125e12284c527f1124e3c49552813f027c0b4448f9be2122ec328d2a890f52240c744859b12364c2b88d8a88f72e3c5f885db177d11862f3805688bb27bc5a2444fa8ca0c96154832485470fc45e0400f801e0a8a133c00f04cd11260078994888b003c38a4443801e1362069c00f01a5004600780108027003c009443f801e33e2217c00f14ed10960078aac881f003c559440d801e1122205c00f3135101e0078a5487db003c45f43a5801e126a1d0c00f275902e600780b88703003c4c74375801e5d7a1b8c00f0c1d0d6600797bc84a7003c1294351801e4c521a5c00f108d0c96007870e863b003c3a9424d801e093218ac00f0cad0c4600784a080bb003c02e41a1801e0682184c00f0cd50276007809c860b003c28e4041801e0102181c00f0a090c0600788c485ff003ca8542e9801e4a42166c00f24550af600787448147003c05142b5801e371a156c00f1b7d0a9e00795c68543003cbc84289801e21c2122c00f1f0d08f60079396844f003cb834223801e3dea10dc00f06a1085600796c48183003c0604213801e5b32107c00f2b95079e00795c883bf003c98c41d9801e0fb20e0c00f06e10696007933a830b003c98e4169801e1ae20b0c00f0ec9015e2de80568287178caec4137842a19d2097d56d2bb205d2095cb7f175a2e8c5908b68823f11f461c411b90d24902087c39d2e1a0f22062c74117d902f61d0960e81271aac358873080af171402b405fadb60ad202bc05f0b4e17a42ce80bd00ae024c36a8a990b82170c2cd8137034a079a049c5e90b4e17042e183b90446024c087940f030a499a049ca49041d015e05e859d0bd2017c02b83e10b4e5db404986d5153217042e1859b023e06940b480c481275db42f483e10b4e024c2e085c32366047c08d823d0381047e5d08bf5179e2f045b186cb03b1046e0c28bec821f058410d40bd8b3a17a402f85a70b82170c0ef81368127170c2e085a7023e043c1228bee80bf084c02b85e9017a16742e085c30b3604bc0498a990776017c853811b0255024e0078385134a0a8405d975d0286024a097c157025e089c36a8a9907761804b6d82ad2972) (ReplayFast.packedGroup 6 0x1c43f18023296e0b64155801e8047004403680730a2201143f1803d00420e1c4cb82a7004501160088aeb1461007e006827f100e279a00ec0210022265c028806f00e201b40398511008a1744b6c801f003a05e41b9803d071213346d5835106ba257436b896b0fe62684c41899080a312ec022801f003a05e41b485f3231d011602285f515d6011602285e7003a011417e808f004200440368053003e013c028807100e6144401e81e12856463cb4f8385280646dc1538a5b05ae26aa022c045003a159c04e80b5011e0e1412b80210022014c02783b90652265c4bd89a1130e044c4b6409d8f2a263424c9670811f023c1c4802100de01b403880732db2008400889970dc2136c6d5896112ba23c43f9935912d65db44b8828b1341023e010801101561f444cb8023811e25b2010c01100da01cc011809d004217442884021842e0274055806f00da008c0cc8011009e0144038802105a6031c15d83c2818f01b400e802125e2027410b806f0046066400f87d5018e16841b4821b025a2692063c09d0fa20772010c09d00de01b40118199009e014406382050fa2213c04e87d50fae085c036801d004201c42d08369044e086c05b81ce840b085c117809d00de01b40118199003e007402780510c0252dc2d1859d025a08141f1967106221f3420940c7842e0274055806d002225e204ec21700de01b401181990022013c028807100e60ad42ce80c7013a1444266822705b20b941e2880707860da48b243c580a6013c33e42e5804601b40398011056a167406385110b9a05ac5858ac10aaa28ba15ac02300de01b40cc8011009e01443f2884e842f01bc03680230332007c00e804f00a205e4427801f003a05e4037806d0046066402780510c02008c0f0c0112c8d008e25d801f003a013c02880230bde07840bc884e83c3008c2f784bb231e008c2f784bb009e014410b80230bde077625d84c68047127c2f982b50b8a12ec0ee85c31526008c0f041dd893e0ad42f484bb00aa01440ee8a36840b007c00e8567078a05e20eec2b50f1a0b9437087bf12c620f425d8055009e014402282050c0207741c4817d090d08160b58581040a287a172c49f0bd20ad425d805500a20b9451b449f856a12ec02a8051292d0ad625d804f00a2127c278801f003a05e425d849f009e01442ce82b4893f170456285b9152d0f16027805100c3159c336836900c10b960088aa90b722c1a102c5b91475004625d8010804704e452040118022167427485c3040a008c28982e513062ad44ce42e5803e004400e8179009e014415ac5051251081627485c30a2616e453e84e90b82144c2dc8a970a2616e44c3801f00220074274817900da16742d185a10b86170410284ab15f2219c18886f30a3a0ad43ce821a856b008c3c6801f0022007427481790b46170c2e08205061205ac15a854f13d50ad600f8011003a13a40bc806d0b3a168c2e185c1040a12ac57c886706221b74184802302d61efc4b2889d073a4ac417242058a2616ec011897d078a295c37685130b76008c008816b0b02285a059c5b9007d008e008851d0a2601b400f801d00462b7c2d98205016e29e40bc859d0166400411e80ad1399081628e88371526144c0118adf0b660044037806d003e0074027807100e605e4b6c8467061227c4065859d209d008e008851d00de01b402a8053003e0074027807100e6008c41b86d309fe2a4c0bc96d90b8216f42338ac9083a0c245ea89f1044e032c3798aff082223f482c40238a3a013c008806f00e201b403996d90a2629e42dd80510046167449440238a3a004400f801d02f2144c53c85bb06d216748c54011809e0144037807100da01cc28e80112db2290458d8353067650ba008c51d0a26013c02882050c020e240088a332ac225743f983bd0996222c4d8401180a20044102849f00a2013c289802300e6170c28f944d0b7214c4433852308060ad455245318a26013c02882050a3e51342dd86010a8626dc3668a6714d9147e028804f0b8201b400e802300e617942de804507fe02dc0ee90470f9e14c453a851e89e313c4a2645438a3a132c1de42058a2625dc10285338b72261a102c513040a25ac1218908840b144c265896d271e25743f994fd12e25db4102899c8a47170454b841114f914762e2851c8a27144c28ecaeb09d1144e037806d032e144c0b589a10b862a3c2e085c5158a2c8c37685811475144e4d0804f00a2213c3ed8b131646283451d44f18bd2213a274c0510021138637a8168899f1b8438842bb900e271415d89e6899708ac16486f928ad02ae1d980aa898f013c27042b580aa014c33d865a810b053404240ab81561d2c15a41e180a2078487744bb80de01b40cb449f80aa013c02889d4811f1c1c036807104f20b04047448d8dda1af2231c6e3306d0fe633d974887e712ec568435d88c60d72075c0eb05ad0d7636d816886971c74458432b8bae0012105cd150616345c105894b06550cf62f5849a86575354679430b8b8a0012105d29d19a1074e24f836c836b0e74694409f813e0d2c06a40b38166031a0aac16f06b904ce168800c822716e433340d1887a54d204ec06d00e6144c063408f85ae0032042c1f5064e229a034c43d02aa1ffa006c00d22e500ee267809c801b066c00690fb011e00ec90f817d225e45cc006804d21f5))))) (q (q (q (ReplayFast.packedGroup 6 0x4962106c605063d0816210802d049907862f88934839f5ab4a0881ce83bb17fc63441cf8a82105a0d7c3d309921894b5b864f035e130c0b441c582ae59fc30041c3aeda168410d41c184360ee2031c28d0272104403141b9867e0f1a0dbc20303ee0cba0b3c1670be2165a0cec5ff08c104a6630966700ad005e2e785d10252369400b81291bae1f24055870109ba36ec2ba8b8f0bc223e447b88c110fa2374496819d171104a62e281b702523e8a0dbc5d10b9e04a44f98d9a825302ac4f985c50ba204a46d1419d9a4e0e5409c82630e9a09ba00bc01702f3171428640178b8a066c0ce81790a7a11c405785750ba2005c28482d5235d06766eb85c5033a05e42e88da31a4a14f4238824709ba2e3409c8591144651740a290f4833b06742e281b683331da40cc41b782f204a62e881291b3906760bc80ab0ed2514a0ccc363291d05e62e78dbb02f217246dc8769291e05e42e48d1f17060d8c6dc41798a1e173c68f8db529de255c44e9895170504a6a7789550fee16bc69d4127990a049c6418c7f18fa53544a888ef246e31aa093c129024e31f464185c119021fb44af88ef307231aa094c5cf190d049e2e68c7a819f1c1c161813280ef2a2c8cc40119a562e5400880771bea4e4c4b2889d312a37c203bc0110b9e379c6f88df3019e3374695853f024e36241d98c8b0dca01da067cb95019e37ca093cb951be237cc3b485cf1bce004419d83950a7e47e40dc8d8882170ecc03640cf8022173c6f3828b019e254203bc39300220b043b486bf06761e2429a971b23f257d40858cdc80e7032c3758411127a12fc260866109b61a84a7f8738802301cc6f68d2b00ee322c00881271bba04a4096c5cf09b104a61c981db0d221044487891127ce1fe410f8b94824f1744008c077191637d41cd80731bda4e1c4af887d002233742938d2a802301dc6458df5073601cc6f6938712ca22740948d891bde4b5c0088c1c80ef01dc6f940cf90fa3a0c6954077819e337403b8de71a56049c60e8b951d0637c4555887a824f37bc37c80771bce033c66e8d2b024e36240398ded04560e841228ddd08ae1ba45ca8e83045221fc6fa83b308bd049e19a81271729033e5ca80cf1b1201dc69581551bcd033e6f980cf1bea01dc6f38b95073a01cc6f686e705c6257c4778d2b025a37c2067cb95076637cca5b8df1183a222c4ab889d312a34aa03bc0cf1b1204a403b412d8ed21b9c3c2839706761d3c8aa948d0217198460e8a9f1bd5033e6f88def019e042c6fa80731bda1b9c695833b26fe257c4ae88ef0fe652346f583d502f23072085c2e70b92140a067c12d00ed01ce6f78073019e04b46fa40cf8b9e33746f88de7025a37d40cc86d5021637ac33d8df3199e5ba431a80cf0fb600fc95289f51275033e0e183f90cf61b5422d80ce821704b46fa8cdd1be234ac19c8de702160d342e2803f05aa20cc924410b8fb637cc085803e833330746f38cdd1a562e546f88e8310f61fcc0bcc88b1be504b666e8df1311e2e52039cdef00e637ca03bc5cf1be901ce6f880771b12122c2e7807280ef0004039879b05fd01ce6f886f31bce01dc6fa81291b122e549e7895d0fe6222c60e86d500e501de00087970b8a00fc41982d5172a379c695807702720e5415f910682531ef42474127871e0f1c0c8889481b70e3416080db112a0f22089c6f50309042ebdf92a4820f17ec24d40c980420042063c2c1001902ae2e280ae8023004408540a580220322051c011140102760088232811f0044489408980220c52039c011020d01c6008852880df0044a06406d80221492035c0110381015600883dc80a700440ce4051802213ca022c01109a100c60088030804700440444021802200843e887c90a4a086a010c023004213fc004402185ce011401186d30dea1cdc1bf86d308ce0c240b4843f06020082022c0010639008e1738001008a0c74011404585ce000418e80110dea512c36987330e6e114c02891e127d6559c9d8875b2336482402296c907f606da028c2e7000200f4027c7d502c10116008845305ce1b4c18c831704224c1427e86871aaa0f7c09381c500620e94051823b014900f60088520804700441738ce90dea1b4c01195bf2eda0dec067977502521adcb3583f9062e083416784fd2c364c1439840238022008c37a858e80471bd49d8956723c21d6c9f582e719d20284a5b96272c4a0b9c3698443002204a4bba83fd2cd610a418c83fb0afd00861b3823b2eea02d4b9e81450c02008427f8cad18590086b9e84b32d86015c616401f89c61c3200ec5b32375004601089a1003a007c0108023015e16cc4c58011132e01bc036807100e618fcb6c401d803e008401180af0022265c037806d0332262c00e80550f5e264c2e8898309c610448d34023803e0084008806f00da01c4039899713161714b6c89a1310225743f994d5130d007e2e085cf003e00443f2401f80122bac8c7401d803e171400f85c1004200f44b685f3003a014c027827f004500f600e8053009e0aac15b801f0b8a1704011c02100de01c403680732db2262c3c6802313421afc26d84ce803f007c011c0210022265a00fc01100da01cc288801f0ba2007426d802100de014c027807113425b644bd85330d7e1b840358283049225b200fc01100da01cc28885d100da004400e8053009e) (q (ReplayFast.packedGroup 6 0xee5bc85b916d500e6a568424805f0ddc17794da80471b7c0bd400383ce000a007c3d3010d000e0118cb3224a008c01d8a25188a000c01d80091449000e01d8ad7144a00bc011800f0d52170c14d8add000646c401c83050b4900e602081ff053603940ab90f3009246d40339157007201a4429805d0779019e35486a5061e094c1c34003807600bc14d8add03fe0394011815721e6053408480f128ca035413c82a50052457c19385ed236a000c8d580750c5214f431d813f10a2078a001c08d2582000caf3405d84f20a940d1915e801f003c01d802f0046113c02e80418fa21f54020860a80bb00bc02e83250d05017601d8ad7001e00bc0118157236201748da843d21e6042414d80e50efe0ef415282a922be027c0b4808100f20214033853d264101e601a900080cf042451b808480bb00ec02e400f8076289401785cb001e27440d0405d8bde26f2017c02302ae019c02e8023007601e48da807f005e400203fc2092b2101e602e8067004601e418382092c9d01e602e806700762814103829711c60984174402f80460174033802f00762b5c03c90f30212237c8cc8a691046053402480d1236203c403f8207052e083a03fc03b140901e60fd81ff22ae075c56e4067804632cc512405d804632cc011805d144a0c1c56b830f22ae07ec8af82f1005e055c46f90f305f6042409d810110560c6c429884903e206f403c863b0c325a448dc405d804600ec3fa834d11be1a2456b403b9966008a017c023196626f2011c567033617dc1a2401b9f5a065a00cd18f0032037400d906f01c6037c070925d202e482c2fa8023005e4e8c06b402f874a017412881d880471c741818489080d006e0f38019202e039c0d6925c803300642eb93be8033006c9308203220a008c2a0925b007600bc8c78019218a111c2c382048077006c9308203220a150492d853d087a10e401d402f804614f400d8203231e41bc93091050a82496c0178019218a052c01b804900ce48b41f291cf00fe061c89c84fb120654bc24e819f08e21b6c12a800d12664c6c0ff94a9280a4964bd987fd079e5b9a03fc019218a080c882814b004600bc837853d0036463c033922d07ca473c930854124b600dc02480af067a17d4134890301e654bc24e819f0db609540068933263607fc48394a9280a47ac043975903be5eca033c019134613ec481402380364984101910500324314081814b00ce01fc01181ef0122160c473881b024a0bc4b09918e812301fc8c7801b24c20064862852d24c617ac638859d0409008e033801b24c2080c8828019218a052c01b8049004501fe033801b24c2080c8828019218a052c01b804900fe008e40181bb0a5a008cc0f407fa45a006c9308203220a0064862814b03ea49648f9858311ca239c411881b08ca0cdcae2406780364984101910500324314081814b00ce10f421c84410866084492e925924ca496c8c780a5245a01fc09f882b104a220c40d80912872205c2be834881235b0424a8491120501fe1019105064e06bc8f5403b82924972017c01b24c215c4123801b24c20064862852d00470cf4931401b81fe4efa00cd18f00321a1492e40198046463c1019105007644e406680dd01f203b4079800d20de405c0c38035039649840a7843d039e12c425a925b2952496400c88251052202c40a80912d720ae4b4a4019804600ec89c80cd01ba463c07c800d01da41bc0799017006a072c930843d039e12c404084b524b6108c0178203220a061c03f81090032006cb4a869f04f207948f5401ba31e03340799017004600ec89c80dd01f20034076906f006a072c930843d039e12c425a925b2952496423b808108460f3c409889f003608cc2b680ae839f080c882818702125af4409882725525ab410081f324b6499498691ea8397463c066808100460782066c2b3231d00eeb3d918e8047463cb3d9139231e008c1148233202d008e011925b0ac2463c0af81cb0261008e1019105227204240119259043e498421c853d231e057c20483d104f600ec295852f303e498c1268213003203340e787810f3220944148857114a0e7c37481d307ea18645ce967f28ba5a145f88bf3096609cc4f0873a83a7463c26e81dd24b900ee011925907a2080c8828109043e498421c814f0a7a463c12680192cc2073c4128829105a215c45288cd00360fdc1cf858508e2199425884dd24ca497407d97ee8047463c01185f1231e008c226815f0b2d008e101910524c2053c29e918f0092074c80b8035004600ec2eb85f524ba039c57e81f512b2003411981f9227224048e7403b8046074c80b918f007e1a14930925d087a095a011c1d3202e00d4101910524c2053c29e918f02be0124b3d9139021209242eb857704ae03ec2258023042e07bc3f888230032061c01d42578bae080c882918f2cf644e4084803524c2053c29e815f00924974073824d003220a49da81ef06a607d2126d18f040644140c3965f01da41ba124d18f2cf644e40e99017015e08ce2f5817f24c5074e8c781d32cf626e41b64229a31e03cc2e0965e8293052492c421f8aa20102102c9892271080e101804d231d080e8c78157218a44e4134898901e60f32067c23f019d07d691681fb239e48b40fa81ff040647ac905820524c9085e07380df24ba00ee01d906e842310cc21c925b07a6) (ReplayFast.packedGroup 6 0x171409087d8824b04940ba413f827e05d2031c0631d2d06961b4918e80c719d45f68cbf1c86018c762417b8b8a04820b3d23320d2063487f415394de55dc4eb414580f62dda090c0090f920062082c1a5290e0df2070c14b178502de3c1895112be28b4b5840699a3602dc6cb8d9500d2363c121944280d3364c6ca8105182e1b340348001016e365c3b480e10f1e0e5c9c5842b271245544a98d9117121a6c36e885f0cf65f3496584f90fc104160348d950ed202dc6cb8a9f0cc219043a78d910cf62e22034c0b71b2e36543b4878f00d2364435f86e12dba02dc1cb8d9680d3048460b81051b1a335c6ca876901c202dc6cb86f709f201a415b91ff24d219840a24121820a363466b8d9501c24af44a888ef0d82171c242410599ae0ce405b8d971b2a1e3c2eb8105182e4af44a888ef0d8e0042082cd950ed204146c88d95016e365c1cb94ce820b335c19c80110bae02dc6cb8d950ed203843c785ab0d8e566c23583ad048a049a070c0b71b2e361c0828d8d0b8213949b5895f11ba21f405b8d970f1e361c0708b89020a36342e084e50822187c5be83af0272152c2a4874d065a1e7c6c94105816e365c6ca876f1b2503866c380b71b2e36540708d91020a36349c985b304b104166ca86bf020a25743f9957f0021041605b8d9700f34dac03c40e1816e365c6c386ed0f1e3654070867b1b1e1dc451540e1816e365c6c38d950dda364c3b78d8d0b8213949b58b7d0832257c1d781390d8a1b3443e84931b1e305c54f8cd680c7076c3758062816f36546c985cf09ca171403d8d8c814b0e0c00c40818fc2006200dc0dd06b603cc05b8099005209a4abc82650036169404080e10b5a02942f8841481c303741ad957904d2099407980b70052026400d85a501020094a6d809f2db600442d88415177e17d44ba817b08ea44fa040c755080a401cad9401b81ba0d6c07980b700525b6c2af82692af2099411f893f001a451c86a908523aa00dc07081f9003606b4040928d02a604143ff8d031092101430c81be81030d6c86a826901ba55e413291d5003624fc00681f92db64214070803701e602dc014855f04d608fc91c927502ce114421d8455130a251494786350c3639a470481210101059e0b3835a835b10b41ff9275087210dc0d6401b85e20bdc00d924a835b4a1c106928c81bb03741a2413397fe04ca0d2c2352971068e4ae87f32fc506861dc8309077902d62d6801081471bcc0c2405380a60bb4051837d08da11bc1778030812f02d412f8097126102e605280b8833f0c8c04b830c833b1dcc5de411daaa2254447788d30b6a047441883cb246e19841f097c900e5065e001944c830f48242ac860a825304a4ade8001034904d6001813483033fac0c38ff082f705f44688165a11a061c81640dd81ba424c0c08ff0829b170c5b441179826045c2dc8c08822f045c603814d0b86303208bcc1302ca305459481171a6105960a685c5181905360b285cf0299059660a8c13181223cc608414d9822302c03d8c12822f25743f989092a763022076c4e3097a12e4076811682970f9c447838f036901ae00094b700d65db20a4d0e5208206348bb40f781ee23fc305413f827e19d2052c0a51a06298493940c785a2031a0a3c33b072e0bd20a2c74f171104de1ce84a4801704dc005413f97162c845dd413b9cd61f7a098c12f024a1da435f81310f722544477870316f60cec0e382cb1782170436341318b722f02097c12f024a16e41af84de825f1404092cbf1024a091c383813b17e616cc098812e82772fc409282470b66049412385d1175a138c5f886bf0e1904962e28bf317e20494aec813192964a742a341258b722ef2042c94b253a170c2e082308107521c8228369208500b60a28147010600b401581e50109042605781038b5a16cc5df41018ba22da200bc017024d03fe380935681f70b9c3dd40f18006413a013d6f12af2009ca74821481df05c400840ed88c610d4c24407b8b6634ec4a6956c80e701cc03d8d6b0bae1432039cd5d16e201ec6b580730b8a35c203dc07b1ae203bc6b680ed1aa601ec6b889690e0e175c2ba87e7295503b603d80ec81df17146ae407b9ade01ec3b98d4480f701ec077894a80f75ffc2d98d5d0b82354c6b7807b310225743f9957f1a8903be94e816d16e103b62e78d7080e735b46b780731a5e16ec08d40739ada1da43de97db0b82219c0f38d530b8634e4a5487ed12c2257443288c1121a4adc3f98183057a31cc1d880cb2f6a348c113822f0de635a4239841100e60754838871b055d013e173800106ee166402740e781ce463c07d930b0d0a0d82073c0e70be6004a073c2e70c1203ec63492ef063103961c2801881bf079c42740d782ae0d6a00dc1650035034609896d1241e0194037801b2e7a066c068833d1669034606b800d03360cf44818c5d01a1035e0cd80d7067a0d1406ec17f02fa3f9206bc19b21263fc40c0833d068903461e08ab8819b0cf400940a5814a340a05cc77d0021029629690cc813f16ec2dc801080db01b410d409180465bc44c6408d874a12b2044c38500420e1a043c3a305c21e3c12040858cbe5b9c32c408187e20facac4407f877601da03cc5c109c901d638c80b88093135c0244069872e0a7a033c5f9033901761c08374809303bc1b84041808a0222017c04d005d))) (q (ReplayFast.packedGroup 6 0x64051825f30ea013c04e97d316a9028e5e7878709fe615439c86f30cc22fa449e890d12820bac3d0408580f217145d040798b86021402380a312964a7403c40a3810a2524ab64085808e1bb43c187bf12ba1fcc04294d528862eda042c0470dda1e0c27f86d32faa17043df895d0fe61da4af78019271602145978bb31772097cc0b861e810b16e4ab6405b8e0e2fc44cd899900b62e7436985c509fe1704bea88550b862fcc00f95ab2952011c118896112be257448688dd0fe6510c5ee95ef17ca2ef430f83e90a7610440fb84410ae641ecac3927a80b72fc42e28bf3010a6212019c179016e5dc407488f117da2d4c3728bf1006621e45ef4033816e05e4bb8813b001a13dc09980e910ca2fb45a986e50db2028c330891d2e92333c37d93eb01d607541c480f500660a145c7821926aa016c1ec82750bfa0022051c17917da02dc5a980e911e2324434a813b02662fc4bb8810308fa2de463b80a307e62d82081c179016e2fb45a98bf1171e188c5bc40e9815605e45f680e909c6024a074c8f90206177a05bc1790e0211ec1d985d10249024e2e88047975e011c0438092808f011c0578baf174616ac5d280b712a223bc5d6923716d102c6380812a8127173c5d8404797462da45d7804717561dcc29c894b253a4e4c049404797462eb45d7804709fe2e4c0588ba50f0e20c407486d1175102c65d785c9010e2ec2023c047012717145d8404781622e8c5d78bad0ed2021c3c18ba501261c6c39280e917260a2423382192fb20adc05383ed008e1b34be8938a81d315c45d785b5106255445d4895111de613c95180e881272eb45d18783175e021c5d281170cc215c428b87ab01260cf408d8b930b6a20c4aa88fd51752254436882f3309e03a60008b5a81632e8c5d68baf0b8a2ec40438783174a045c33087390b8a2ec45d18baf175a021c5d285d70bde17a43c18baf022e198453985710e0e26044bf811b172616d4aa8921b2502254410080b101d223bc27783472e95046e5d7840b08b9045e2b88baf0b722a9a043c5c1010e17340578109016e25543fb894b253a4f343e284830bbe2dcc5a08b6909c6137411a86ff0cea0a245b340b7ab4655b45de4087815e02dc4ae92b70fe6568c5c08391128e05ac28d84a3010e2daa05bc7bd111e4e7c05b87730b9a2dfc67f8b68816f17345d140a396a62d845f382dd16f101ee05b88ef00f62f245dd92370ce901ee051807b174a170c28640a38dda2ad420c85b9013e1b345dc84670146013a03dc07b015e045c4a5929d0f8a053208bc88b29aa013c11e8ba2821f1ef4004808080a317a43f0404f809e01440878137008e146c618810f007e01ec61d410f81e205b402885c1021e048400c81b502d6170cbd7839d110e04ec2dd8117185e310c6108c1b0f1a119c36982cd0a9e2ff208bc0f102da0e7408b410f81e205b42e0839d008e14546188c3b2e524f3c3b484df2a42043c05b811b12ba30e415b88dd013e1fcc27f818324d2170c61b8c270c3e1044a384051809e06ec0288080836b17a473697830bee2892028c0f1009e06ec00c85e902da17041ce81b502d601441dc8ab683771e043ad80f102da0e7400481bb1cda1f0c4ae87f3013e2b0a08bcd61022d06ee00485c102d606d6078816d008e045c2aa8c3082db011c0278c3c826f04840404047a9aa255c44e804701e2013c09b8116808f252c94e80f1073a4e7c9e7804702da17042e18c2882db06ec61f4047873a255c44e89550fee252c41a929d12a2234c3b985ab13da05b4a9e81b5078e0f242bd85770f8603a40ff8747058e42ac436804710dd06ee2e68c2a836b16ac2ef4047a552011c0c94137b12a3192090c38504360e1a078c04f167a04dc08b8d611671013e02780ab0bae066c0728385126e173c2e887cd0fa21f242ce832b081a1e2c090404f8156175c0cd804f05e20e1c3fd8116809f02ac0278b2700020b9c18e8926809f02ac2eb85d1000a02ac2eb819b02f6086c085804f298a2fdc2d983990b3209da027c17b0436042c1738001063a02ac2eb819b18522fe406585b30732020c0788009009d06be1c38018816b16c405a41438dde050c315894b0e7a1ed20d6c19b231506760c8895d04964f6c95a4145a57a082a0a1c221074e1bbc3e0401f82863a7400f81451c5d007e00f81ae828b2f2c74d8d3112ba1fcc0a241438e5a007e74d85d70b66050c65581ad1c5e14340ba86bf003d050e5e58e9b036a13940ce894b1d865ed46dc8957113a4a742d9953d1d3a06ec01081428377082c3108d56836b3a6c5e586cb037636e40da8e2f09ba514446088f927dd06ee49297b4836b06b46558bcb1d36170c12385b3036a4e7462141b59796170c1238e9b0b6606b4655822f0742050e0a18174835b06b40da85c300125c7c00241ad836a0e241d98d571d3a170c47d8247035a25720dacbcb1b7206d42e88e9c836b3a6c95d81af8b86091a0d6c7f31d36568c72a419d9d360516a6a8e54825717142868124824304843e485c5025601b4002412b88f604940a285c5015e04fc09281450b8a04ac0ce8b7710ba145c5de412b828a04ac0574145979a2db45e58b8328be0e2c3b48b492f36617459888951276125c569413f80f62e32095c53f028904962e785c5021204840578125000a04f43e4806d027e04ac26a847a8243) (q (ReplayFast.packedGroup 6 0x2a0d3cbe3001502f605e800a81cf039c00540898112002a0c6c4e100150336066800a830b5f6c00541838e0e5cfa064c0c9001505ee0c2800a8043008400541798696002a0baca99001505c6255800a82df1124005416d888a002a0b4cbfb0015004e009800a82c70c8c0054155af86002a0a6cacb00150516357800a807300e4005409d813a002a09dc40b001504de509800a82674fdc005407580ea002a092c6a30015048e257800a82430c24005411fb0de002a08ed2690015046ebdd800a822f0b3400541159136002a085c2450015041e11e800a82075bec00540ff8446002a07ad1ff001503c699a800a81d719ec00540e98e0e04ea063c6f90015031637a800a81831bcc00540b58daa002a059c6d300150286368800a811b0b24005404f89fe002a020c507001500f639c800a8063222c0a240078b8a001c2e88041018a0ecc003800b0a121d9c3e8819b2365001e00380c5009e00c4055800b0d7e17442e795d912aa1c343fb84e319261772018c0c50062171465a40318bae00f411387d7006100f60cd82d117fe459401e8386809f031400385c514a202cc65a400782f60ecc156810b0242001a026c0b5082901062e280c5001617440cd850900821c043b387cd236501060bd813b0fb1001e0038031a96e0c2a017c18d21cd001e003813b01d1001e16880c7000e00c48fe9165005e585c87c818d20bd00c60058bff0586013a003d625018a002c0268031011a5da4625837906ee0b44358875705de01040e88b3f000e2c941898b4c811b16742e28109035900c6b12817b0002086c99c9509296e030402a86ab0d62028401883d70b3a02342a2404d82f601b402640c78276559a026c34d0b8a031400585d10a12031c026976918960b443b380f124050136284800b009a21cc8c340c78ba203ac2e281fd018e081c9eb891a81e35da4625800681d70314058c0b11681031eb1293450255031609d80c4807b05ec10d800900790316185800b018a05ec0e140c584f2031a05ec5e90c0502de2e288ce812f61d404b40ad8b8a28fa01fc0f1167500b61d980fe801700b40ba80ad0cea0cec0058bbb072a5794b8680bc801702b45dd80ad0016394c33a803f02aa36ba01fc0ad0016394c01f8175005a02dc4aa85b30fee34ea05ec5c51cf5002e0058674816f02b401685b329fa52ec4848cf1023e39a2005c5cf015a002c73d40ad805a02b42d587730f6a25543fb85dd0af205d2056c0ab015a031401640ad815e02f40568171016e032e1bf8018816f00b4065804f2b02254446e80b71d3219d44a78174815b344c091802d0b72032c0578171067a02b4b3390d4817b032c05b8e99005a375405e8674819702bc2e2802d17de0316a6a894b253a1f1433a40b78b8202ba056d0a12cb61fd40cb402d815a00b405b859d0b823aac3f18a4f278102de01685cd1c86170475580ad1da62fb405b80c500a6189c4dc838908ae294c57186750f1e1f1c05f87e313c625d41338d10816f02b4769802d17da374c1d485c1016e0ee43f1913c816f2fb40b78dd2815b173c0164063867a2232016cd7d17da3a5c05680eb1da6171474b8139005a0ecc03183950fd1018e08a93952ac500b601680f500c500b665f83ab01d63b4c05b8e970272174437d8cbf02f6390c01680cb0fa21d04819948700a502de74b80eb1da617147558139016e03a465f83ab01ea390c03180cb0df6064c41d886511822104a288c5f044e386207ac0eb0ba23b4a075c1751d2e605473c40e982f64df205bcbed1d2e19d4056c1551ba501e603c8bf0815334cc710861d09c9011602283088093012412d40a388261fbc53740859c4216dc740403380662fd203dc6b7300901e62e08bf3177a53544a5929d0b8608c202dc05b0b8a01e495f8bc080f317040f685c3008e1bb42e0878300b61c1c03c807b0d261b3436586c50c7603c404282bd0022103c1c486c8810b1e0c042895d0fe653544b2889d12c2230403d8bb3176e2d1c23e839b16ba0a04c434085a6d63e645a44079808e1da42e287b312964a740b180870dda4dac0f5405b8b82021403c805b0b86011c05180a90b86011c2e08079010a016caa8894b253a02b42e287ed179d02b6aa8895111de234c2da86d10ed21eac3c385710a2e5fcc7d78001015a0bcc2e28b62815b3f540838fce815302a42e0805b010a01e41a78bc5023a2eda054c0790b86011c22c85c1010a1b2c02d80a90b6a5544418828f07e2254c330866511762f1c20084810de6136c39886d5015a2cc2054c5c3008e170403c808500b6028e5d9876908e22524bf985c51781021603c805b0b8617045e6803317ea011c9b5895f12ba237447780850da22f7c306876b16f22efc3c187ad015102160428bcd00662fd4023936b12c2230422c80a317be00cc5fa87ad0c1a4dac4ae876b12be23bc46e878316f22efc054c5171b7a5d2c190892e81471bcc0198bf50dda57bcbf3867b09b612e420483430cb61d44c3c8631015205a2042cbcd00662fd4023936b12be2374051407980b601e40198bf5173e1b4c27f84670b825f5442a85c3179a0f84023936b12be23740428bdf2bde028e5df841b17cd02160198bf526d6258448689050ed6069c5f386f32c1a61541f68661122a2cea03cc05b0ed201e404286d30b8a13fc2de84670b825f542e180a7008e) (ReplayFast.packedGroup 6 0x7601080310706007401780332626246a017c03107060074003803b0ba24f2c019918520861fd4017403b87060382019c007134a461400a81e72c16439a00ec383003a0ee2018c3830032008400380310f161fd43ca91852232062c0f3904280631f441dc402da64a008a010c383033617dc00c401d8fa2006200bc09f0109001e019801d000e0084018802d041600fc057803b16c61dbc00b403f800e0074016820b00b60082016c03b005a00741a68a830042001c02d803e805b00741a68a83005a1ef403c803f8fc2403a016cb7700620084003803317e603140168b51007e1b2c1138b9c807f007401980430f66255c44e8792805b001c01080310226031404683b3005a134c0954031803a00cc01f803112a221d4023820b16ee55545de4047808e0084003805b0a15011e01d8033003a00fc018894b253a2d8c3e28b568077007418540218076011c5c8801d16b22e340198021015e01a401f888b00e62542034c021015e00ec0348b8080e723bc95285cf170501a600e803b16b22e341a080330086568c2bc895111a621d447792a306661e9c3a483e10cc20be482b81b3218e2e1a010c03b0042011e01d80471706170400e87bd1601011e01d8b8d00d22e0200bc107008d001e019801d002e001c0398b630516254443a8b7b2aaa2f02039c12f0065005e00e8073002e26fc0524017802e021c01f40178076020400b4087807601cc0578033003a2d64145895311e21afc0434081807600cc00e8b590516254c4788073015e0b0435f808080e700cc00e803b16b20a2c4a5929d16ca4e4c010c5c51721007601d801d171a00ec00e8073172200cc01086bf0ed25ac4074895111de2d9419d92e704fa3ec43308b8717122a7c9f582b1007d01ce3de8021003a00ec0198b650296533c3b98b8080d300ec01985710ed253e45b24021804200cc01d801d171a2e44c4c8b648043007401d8b8d0042031401996b112ae2274034801d00762d940a3833b2fc101a601080332d62254447787690b8a02bc01d801d170661845b24021803a000401d80330d761b143668b87007e2a7c5c68b810cc203ac2dc94d5171225443c288ef309e1e845c185c9303d0076034803300e6008404980af03361f8400e409380e60084055407380d200cc04985c500f2016c074809f00320dfc01f8073237502ae01980790262016a049c06905ce00044d3819b01260c7416a813d2369024e03489a70fc24f02034c09300d2029e07481ac812701a4004801880d3170419e8068810f0b0c040c463012501a601d8081170602bc09f8032802f005c09382ad00d10206053808706fe0202053c0210b7d021e01985a7007e24244ab889d010e26fcb9580cf071208d42ce97aa810f00cc01f80af010e2f3ca628bc0810f00cc2d38909050e25543fb894b253a02bc2d385dd0f8a16fc2338b6b024215b45a440738586060c0064021800e008201dc3570076021c039838b0b8a0e0c0cd88ac810f01cc1c58033021e617444a8cff00764b445b1407380760d5c0198b5700e6052c0ce8b7a80e700ec5ab803300e62db404380c5028e0e240c8889501fa0f1a043c07316da1724057803b16ae0b7c4b9810f00661afc14585d101b6254c4a58957008e02c446088f11d862274371838908c6529c39082c50d4206e4076407380762d5c0198087051625444778072810f00ec5ab8033018a17440958389032224ec039c0ab254a2dda01dc0a7010e00ec2e78b6c807704240578033021e040401f80a7010e00ec3da895111a62dac1ab853d0ada107c1f08d5500e64a545b382ad033629c41da82d5232d04262e28087814e043c080803f06ae00cc0a58b7b010e2db43c694e7016a00ec01981430c562d04376822b0345029e019810f19fe029cc328bf2814f040401f810f014e00cc1ab82ad0b8a042433f8354814f00cc67f809f014e00445d084a10259029e019809f0f6a254c482838b05c252940b58cff037605cc0da8bc1037e559425081b3179e029c2e085cd0d5216fc31341738b9e06f41ab80330a7e05ca0dfc2a3036906f60198bbd0942007a0ddc6d91aaa07241f080a6836b00cc0398cff17c1043e01987730ed22ef2053c94b1d864f6434a85bb12ae22744a58ec312a622ec1c593d904321a8424080a7278e09c2080c033043a043c0578101036a2dec9ec93e512ae12a20dac033021e02bc1c881b50e7a1d0cafd894b095106d60198391066225749c583db1295051e2e9812a8203040408781ac820300cc08780af028e169c484894b1d86508c36682c312a623c42318100828f043c057823f06ae00cc1c2819b126d043e2e2803300f261942e18047091a2dea019c10f08f600cc02d8bf0821f06b4019c03316f2043c5ef814717e1043e5bc81b5021e2cec019878f072e4d744b2889d2e5506d65f8847b00b606b20d1c2a1008d043e23d8b7908fa2d8419a810f10ea55545df410f80660e5cbb040fd99a6043c57885c508fe53142e780fc821f2bc466980432e72043c3c1868903461a3437687b31156252c2e6929d279e03f20d1c4f519a5043eb9c8af119a61a241ce810f1156068c9cf824712ba1fccad1410fae72170c08741a38416334c2e080fd03464daa005d8250015001e383800680b7016c0054045808a002a0d0c1a10015044e089800a835b1434005419f833e)))) (q (q (ReplayFast.packedGroup 6 0x16c53d402b801a016c01d801f0fc201a40158035231e03ec072403b801a016c01a94c1001a016c01586b10d56007c1db8237052202f404840358d6e0034002805480570d9c1db822b0709006600f8019005617a42fb80768057029c00cc01900121ac4355801f001a0cf403b8b3300ca03c407c824f15460e1200fc02b067a007a015c01f001a066c066401f8056234400f402b803e0034015805b000e055c01a803b2d2e18040208123077a08d43318031816600c2020c157000e007c01d96970c02003402d83b880770034003805b000a0ee40f38600806b1704003800d00b6013c020932d00be2bd400280b5013a0efa015c035003e0084015962b001a001cb4d81c5032e167c0d0804c806b079c00f402b800e055c0cb89b900990086006805a803f003400f8115004200340c24021801a016c136401f803e013400f8157000e066c0cb401f803e0036074800c801f170ca37400d80de019c19e8007001e171400680570056463c44681e7004100ae0378067001a015cb69800e801b0034b3d800e801b003c00680f3093a4c2c0028027812a00749068071136a023a006c06f001e0cf4033800d01ca168c3d4802a801b01bc19e890300ce00340c1826100f50036037833d001e240c1b48ab9001a5dac1e08b34801f01bc003833d0b82019c2eb806b0be255dc907800f19660a64049400f867a001c035920f00ca1704abb81350be2175c0a9855f12ea00ec86f9145207a053c21e803504d2037404980f32642003c21384230bfa4c2c37e83b9085e009c1b2815b035d00d6071815f11a25cf40688ff1001a00d4045847900320c3c89481f900f100ee003803b02fe23440394093800e04d400d898501ba11c40f3803b21be424c8a291410a3240f2043c4a70806248c1ff407b883a00aa033c0670bea01ba033c00700de019c00a806a80f34934b55406f801203a400c406382e2007a001c003031100be03780b502c64b54017405582160eda024c0090336029c8c7403fa72a38d2008c13b0021005600a803f0091014e1b980d2809317cc00c4047911a011c0034015800e17cc90485f5002a011e0ab8412802b48242fa8047149a5d14027800700aa001400a40478be617d4031403f86d212da019d6d30c1500a60b48010803f021400880290abe007c00385c10936007403585a3006600fc543918f111a5b1cb69829d061e034c522805702da45648de94830136469201fc0f72b7500ce00a89c88053021424d8029010a126c00885c32b56061c4de4029810a170cad580110b8223fca3789bc803f004400385c1067a00ac00f85ed11ea23fc0028029014600cc03d884e806705742c9855708aa0512014c5ed0b82170c024803328de03542d280c7022e014c014875b01420a6c15296e10cbe049200fc02b067a00442e1860b003e56ac90489bc803f004419e802b0c16007c2e08011067a00ac9ca80d6803f0044003884f082600fc03d4017817e011c16d4011803e021c0088e1d0b6e39f2008c0170b820a5400385c3010e0e743e18963107a257c46e887d003e17bc2fb85f3012600447148e57013e029403c854b0e9a0fbc6a640a58a82063c0c9816b02fa02fc25a909d02ae24e204fd1af08f211d47ff91a12b5652a429b40938b82007cc2980170b82001c2e18087003e016c04985b71bc5024e2b885170dda16dc0544087813e007e00b85c1052a001c1ce87c312ba1fcc14980170b820a5400385c3073a1f0c4b2889d12be237443e8961118224142f785e90bee17cc00f8087312a3532043c007073a1f0c4b2889d2f82001c2e098951ab1007e1ce82951c3a007c73e8e471622360458685170dda04e430e877b1d06030c2b9856f1d92082c0008087036e19da043ce7d1c3a4dc475e80a1023a03ac08d8633035649b200bc05b000e005c12e80ad01de066405b4017810a0cf402d8017237501ee48b918e806717042e188ff01b100ae00385c10b8a170c2fb85f50be217ac042802b0ab259ec540952f00f602e4a548005030622043858661010e00cc3614087802e021c4e7809f0351021e37098530c6e1e343df896112be23c4477983525ee11e41128e1c80f7483c2fb85f50be217ac015952f2cf602e427583fe805702142f585f50bee001c2e085c500ca55dc00d815f06da56f4094811119665cf401589d7077a01ec0f4864d0ec5021604085f50bd617dc00d815f02225cf409b40818bd617dc040952f2cf6240a040c5c30b8a17042fb85f50bd654bc540967b0ab2001c04086c315720e7400b406980d20072040c91706d205d41dd407982723532039c1811fb901ae06b80df1379016e2e281ac80931aa4024805a80d300140d7405b898a04da02ac0e90825011e26d90ea808704640b0403186222152002c005006203440ac815f03360d3407e8007067a17dc02380431095011e0f38b34808700c41a680fd000e006462e8166800b00c41a680fd000e001419e85c10086011c8bf805502920da48ba405583ce596cba94047800e50bc0f38ad680871fd49ca8ada807f02d4117836906a229340bc403b82fa0592019c369120500c6117976d06fe4ce406580e9016a039c0198155020608b403581e7007605ec07a805500620704337800a807708bc1bf8123267100ce06580e9011a00c6117837f267203241de402f816a069a010c7ef0361) (q (ReplayFast.packedGroup 4 0xcf400540038012008cbb6800d0092016c00f85c1067a17d42fb80072aee05d41df8a7b12ce000a011c009000a0072005c01f14f601fa004c0230032002c49880350016007c00485f7004900260048022804b0cf406e400b803e0084005804d0acd002e0108019003e00340058075163d002e016801f00161f841ad400bad2e008c1c3838505ce0064498801f001a048c1de803900620504005957d06b2056c050932a8047007c0118019001a00ecabc80b32de202640c6802529b65a5c003802b2a1a06840a58c008077007c4c6802d89360122015c019003a0de4015802d231e00d600680f3024600e2016c01f00471e540cd833d004500ae00f802b005a1e52015c00d003a00641bd82ef2b7e0de43e884e7008a048c00396972af200e4b0187a280331adc006802b003200d401d86b10d560034024804101f203c2020c01f00820e1c1c2836b046a013c01d86b10d560034078404f909a0b3a020c03b0082007c01184fb0075010607994ac8077007c006803b019a263201dc03b00561ac400f800d070a0e1c1b58239047601040ad804f01760e9404b81cd0112047c0cf862d00a21512027c01f001a03342b3404d80a250aa020c03b070a08d435b86b10d56007c006957d2ef201742b380bd009100ee01580190d6e003401ac0050216) (ReplayFast.packedGroup 3 0xd841b78917000e1704001801505ce00342d185c300da00a49e581050f3a00f4326816e800f001c0308267007d002e000800500120d840018195122e002c1b7800d30ea5a5cb9384312e8a2c3c276813308e202cc07f807d000e504c0a883c305b6210c02585c1078207fc01b808300b211a400b94be8017000c56c9697086201f4001800728260522004c34d01fa0e1c8ba4001803a0004001800d0772052c2e09185223a16842d18385008610bc060879c8007003400c80090092016c011976d0006006c2f480110015006e0248009001a02d400f8025018e02340a680bd00350096011804900120034001976d00b6))) (q (ReplayFast.packedGroup 2 0x202000c00d0042004c24d800300020434006800700122cacc4880150052011a004c0030002002400a8032801300040018015001a00140bb80292bfe4bc2003c3b90002000c029800d000e00441de4007834a000a000c00100060014004800b2afa10c4336891706de003c003400b8002002c00180050012) (q (ReplayFast.packedGroup 1 0x3400380090b3a168c4688062801300040af801d001a4e8c9eb87e118d24cfc01780e4800f0004001800d0b3a066c032920f241a17d4a728027010e) (ReplayFast.packedGroup 0 0x10336001c0018005001a12740c28084800f003402d80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37378 : (runProg 6 (evenMask 217) (s37378,get4 s37378 0) p37378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s37378 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,(R Z6789 u16 16),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),Z4294,(R Z7645 u30 30),(R u4 Z989 4)⟩,⟨Z1761,Z5072,Z1761,Z1761⟩,⟨Z2496,Z5679,Z2496,Z2496⟩⟩,⟨⟨(R u68 Z170 68),Z3579,Z7027,(R u68 Z170 68)⟩,⟨Z1135,Z4520,Z7833,Z1135⟩,⟨Z1949,Z5228,Z1949,Z1949⟩,⟨(R Z2713 u124 124),(R (R Z5788 u106 106) u126 126),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z387,Z3776,(R Z7248 u30 30),Z387⟩,⟨Z1320,(R Z4710 u124 124),Z1320,Z1320⟩,⟨Z2071,(R Z5400 u124 124),Z2071,Z2071⟩,⟨(R u117 Z2847 117),Z6077,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4079 u79 79),(R Z7442 u16 16),(R u14 Z670 14)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4969 u79 79) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2259,(R (R (R Z5506 u91 91) u124 124) u126 126),Z2259,Z2259⟩,⟨Z2999,Z6466,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R Z6873 u64 64),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z4334 u91 91),(R Z7687 u64 64),(R u53 Z1038 53)⟩,⟨Z1808,(R Z5135 u124 124),Z1808,Z1808⟩,⟨Z2582,(R Z5707 u126 126),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z218 65),Z3632,(R Z7078 u16 16),(R u65 Z218 65)⟩,⟨Z1166,(R Z4568 u106 106),Z1166,Z1166⟩,⟨Z1969,(R Z5271 u106 106),Z1969,Z1969⟩,⟨(R u53 Z2735 53),(R Z5840 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3826,(R Z7301 u16 16),(R u14 Z453 14)⟩,⟨Z1344,(R Z4731 u126 126),Z1344,Z1344⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5424 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2897,Z6178,Z2897,Z2897⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4116 u79 79) u126 126),(R Z7463 u16 16),(R (R Z810 u78 78) u96 96)⟩,⟨Z1565,(R Z5001 u79 79),Z1565,Z1565⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5538,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3073 u64 64),(R Z6530 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,(R Z6935 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1077,(R Z4368 u91 91),(R Z7717 u64 64),Z1077⟩,⟨(R u4 Z1838 4),Z5159,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2635,(R Z5747 u124 124),Z2635,Z2635⟩⟩,⟨⟨Z289,Z3684,(R Z7132 u30 30),Z289⟩,⟨(R u32 Z1191 32),Z4608,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2003 u47 47),Z5309,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2756 53),(R Z5862 u126 126),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3862,(R Z7382 u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨(R u32 Z1407 32),(R (R Z4922 u79 79) u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2198,(R (R Z5464 u91 91) u106 106),Z2198,Z2198⟩,⟨(R u57 Z2917 57),(R Z6306 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z895,Z4170,Z7495,Z895⟩,⟨(R u32 Z1611 32),(R (R Z5020 u79 79) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5567,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R Z3233 u64 64),(R Z6650 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3534,Z6973,(R u4 Z154 4)⟩,⟨Z1117,Z4490,(R (R Z7762 u30 30) u64 64),Z1117⟩,⟨(R Z1893 u45 45),Z5189,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2666,(R (R Z5771 u106 106) u124 124),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z340 4),Z3722,(R Z7189 u16 16),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z4676,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2034,Z5359,Z2034,Z2034⟩,⟨(R u53 Z2808 53),Z5974,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3884,(R Z7421 u16 16),(R u68 Z586 68)⟩,⟨(R Z1472 u30 30),(R (R Z4950 u79 79) u126 126),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 Z2232 111),(R Z5490 u91 91),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2943 121),Z6394,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z941,Z4230,Z7580,Z941⟩,⟨Z1712,(R Z5046 u79 79),Z1712,Z1712⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R Z5660 u124 124),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u126 126),Z6737,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R Z3313 u96 96) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R Z6828 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R Z4302 u124 124),(R Z7650 u30 30),(R u68 Z1004 68)⟩,⟨Z1765,(R (R Z5092 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2500,Z5694,Z2500,Z2500⟩⟩,⟨⟨(R u68 Z174 68),Z3593,(R Z7038 u16 16),(R u68 Z174 68)⟩,⟨Z1153,Z4538,(R Z7842 u64 64),Z1153⟩,⟨Z1954,Z5247,Z1954,Z1954⟩,⟨(R Z2717 u124 124),Z5802,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3784,Z7261,(R u1 Z398 1)⟩,⟨Z1327,Z4718,Z1327,Z1327⟩,⟨Z2077,(R Z5405 u124 124),Z2077,Z2077⟩,⟨Z2869,Z6102,Z2869,Z2869⟩⟩,⟨⟨Z717,(R Z4086 u79 79),(R (R Z7448 u16 16) u30 30),Z717⟩,⟨Z1553,(R Z4974 u79 79),Z1553,Z1553⟩,⟨Z2268,(R Z5522 u106 106),Z2268,Z2268⟩,⟨(R u57 Z3003 57),Z6486,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3427,(R Z6886 u16 16),(R u65 Z30 65)⟩,⟨Z1044,(R Z4353 u91 91),(R Z7693 u30 30),Z1044⟩,⟨Z1816,Z5139,Z1816,Z1816⟩,⟨Z2600,(R (R Z5715 u106 106) u126 126),Z2600,Z2600⟩⟩,⟨⟨(R u14 Z242 14),Z3641,Z7112,(R u14 Z242 14)⟩,⟨Z1175,(R Z4576 u106 106),Z1175,Z1175⟩,⟨Z1973,Z5278,Z1973,Z1973⟩,⟨(R u117 Z2740 117),(R Z5847 u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3830,(R Z7319 u64 64),(R Z487 u78 78)⟩,⟨Z1358,(R (R Z4906 u79 79) u91 91),Z1358,Z1358⟩,⟨Z2145,(R Z5430 u91 91),Z2145,Z2145⟩,⟨Z2902,Z6198,Z2902,Z2902⟩⟩,⟨⟨(R u1 Z825 1),Z4124,(R Z7469 u16 16),(R u1 Z825 1)⟩,⟨Z1569,(R Z5006 u79 79),Z1569,Z1569⟩,⟨Z2359,(R Z5544 u106 106),Z2359,Z2359⟩,⟨(R Z3078 u64 64),(R Z6554 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,(R Z6939 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1100 u30 30),Z4398,(R Z7726 u64 64),(R Z1100 u30 30)⟩,⟨(R u68 Z1854 68),Z5172,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2646,(R Z5751 u124 124),Z2646,Z2646⟩⟩,⟨⟨Z297,Z3691,(R Z7144 u64 64),Z297⟩,⟨Z1212,Z4620,Z1212,Z1212⟩,⟨Z2009,(R Z5316 u91 91),Z2009,Z2009⟩,⟨(R u53 Z2760 53),(R (R Z5866 u124 124) u126 126),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,Z3868,(R Z7397 u64 64),Z546⟩,⟨Z1418,(R Z4928 u79 79),Z1418,Z1418⟩,⟨(R Z2214 u47 47),(R (R Z5469 u91 91) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2922 57),(R Z6322 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z908,(R Z4182 u126 126),Z7514,Z908⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5025 u79 79),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 Z2433 111),Z5571,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u111 Z3243 111),(R Z6670 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3543,(R Z6991 u64 64),(R u4 Z158 4)⟩,⟨Z1121,Z4500,Z7787,Z1121⟩,⟨(R u117 Z1907 117),Z5207,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,(R Z5775 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z353 4),Z3727,(R Z7193 u16 16),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),(R Z4684 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5369,Z2052,Z2052⟩,⟨(R u53 Z2818 53),Z5986,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3970,(R Z7426 u16 16),(R u68 Z592 68)⟩,⟨Z1476,(R (R Z4955 u79 79) u91 91),Z1476,Z1476⟩,⟨Z2239,(R Z5494 u91 91),Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R Z6410 u30 30),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4242 u124 124),(R Z7592 u30 30),(R Z967 u91 91)⟩,⟨Z1720,(R Z5050 u79 79),Z1720,Z1720⟩,⟨(R u111 Z2483 111),(R Z5665 u106 106),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3317,Z6759,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3382,(R Z6838 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),Z4310,(R Z7659 u64 64),(R u68 Z1012 68)⟩,⟨Z1782,(R (R Z5099 u91 91) u124 124),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5699 u124 124),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3613,(R Z7058 u30 30),(R u1 Z186 1)⟩,⟨Z1157,Z4551,Z1157,Z1157⟩,⟨Z1961,Z5257,Z1961,Z1961⟩,⟨(R u53 Z2723 53),(R Z5809 u126 126),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3792,(R Z7286 u64 64),(R u65 Z422 65)⟩,⟨Z1332,(R (R Z4723 u124 124) u126 126),Z1332,Z1332⟩,⟨Z2081,(R Z5413 u126 126),Z2081,Z2081⟩,⟨(R Z2883 u64 64),Z6134,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4100 u79 79),(R Z7453 u16 16),(R (R Z729 u16 16) u47 47)⟩,⟨(R u32 Z1557 32),(R Z4978 u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5528,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3013 57),Z6498,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z6904,(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R Z4358 u91 91) u124 124),Z7701,(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R Z5148 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,(R Z5723 u126 126),Z2607,Z2607⟩⟩,⟨⟨Z257,Z3649,Z7119,Z257⟩,⟨Z1179,(R (R Z4582 u106 106) u126 126),Z1179,Z1179⟩,⟨Z1977,Z5294,Z1977,Z1977⟩,⟨(R u117 Z2745 117),(R Z5851 u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3837,Z7344,(R (R Z492 u78 78) u106 106)⟩,⟨Z1367,(R Z4912 u79 79),Z1367,Z1367⟩,⟨Z2151,(R Z5450 u91 91),Z2151,Z2151⟩,⟨Z2906,Z6218,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z851 65),(R Z4132 u91 91),(R Z7475 u16 16),(R u65 Z851 65)⟩,⟨Z1573,(R Z5011 u79 79),Z1573,Z1573⟩,⟨(R u14 Z2363 14),(R (R Z5548 u106 106) u124 124),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3179 u64 64),Z6585,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,(R Z6944 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R Z4416 u126 126),(R Z7737 u30 30),Z1105⟩,⟨(R u68 Z1862 68),Z5178,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2656,(R Z5756 u106 106),Z2656,Z2656⟩⟩,⟨⟨Z304,Z3708,(R Z7162 u64 64),Z304⟩,⟨(R Z1230 u96 96),Z4658,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2014 111),(R (R Z5324 u91 91) u124 124),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2780 117),(R Z5870 u124 124),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3876,(R Z7402 u16 16),(R u4 Z560 4)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4934 u79 79) u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u111 Z2221 111),(R Z5474 u91 91),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2930 121),(R Z6342 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z915,Z4192,Z7540,Z915⟩,⟨(R u1 Z1663 1),(R Z5036 u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u109 Z2441 109) 111),(R Z5581 u124 124),(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R u111 Z3247 111),(R Z6686 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3563,Z7002,(R u68 Z162 68)⟩,⟨Z1125,(R Z4508 u126 126),(R Z7807 u64 64),Z1125⟩,⟨Z1924,(R Z5215 u91 91),Z1924,Z1924⟩,⟨Z2680,(R Z5779 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z367 68),Z3756,(R Z7197 u16 16),(R u68 Z367 68)⟩,⟨Z1288,Z4692,Z1288,Z1288⟩,⟨Z2056,(R Z5378 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2822 53),Z6006,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4060 u79 79),(R Z7432 u16 16),(R u14 Z605 14)⟩,⟨Z1485,(R (R Z4960 u79 79) u91 91),Z1485,Z1485⟩,⟨Z2245,(R Z5498 u91 91),Z2245,Z2245⟩,⟨(R u57 Z2951 57),Z6426,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4252,(R Z7632 u64 64),(R u4 Z973 4)⟩,⟨Z1729,(R (R (R Z5054 u79 79) u124 124) u126 126),Z1729,Z1729⟩,⟨(R u111 Z2487 111),(R (R Z5669 u106 106) u124 124),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3327,(R Z6778 u64 64),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6855 u64 64),(R u65 Z22 65)⟩,⟨Z1023,(R Z4326 u91 91),(R Z7677 u64 64),Z1023⟩,⟨Z1790,Z5109,Z1790,Z1790⟩,⟨Z2560,(R Z5703 u126 126),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z208 65),Z3617,(R Z7073 u16 16),(R u65 Z208 65)⟩,⟨Z1162,(R Z4562 u106 106),Z1162,Z1162⟩,⟨Z1965,(R Z5265 u124 124),Z1965,Z1965⟩,⟨(R u53 Z2728 53),Z5813,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3803,(R (R Z7297 u16 16) u30 30),(R u65 Z430 65)⟩,⟨Z1337,(R Z4727 u124 124),Z1337,Z1337⟩,⟨(R u57 Z2091 57),(R Z5417 u126 126),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2893,Z6154,Z2893,Z2893⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4109 u79 79) u124 124),(R Z7457 u16 16),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1561 32),(R Z4995 u79 79),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R Z5532 u106 106),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u121 Z3037 121),Z6517,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3463,(R Z6917 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4363 u91 91) u126 126),Z7708,(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R Z5153 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,(R Z5740 u124 124),Z2611,Z2611⟩⟩,⟨⟨Z277,Z3674,Z7124,Z277⟩,⟨Z1183,Z4596,Z1183,Z1183⟩,⟨(R Z1998 u47 47),Z5302,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z5857 u124 124),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z512,Z3858,(R (R Z7361 u30 30) u64 64),Z512⟩,⟨Z1398,(R (R Z4918 u79 79) u124 124),Z1398,Z1398⟩,⟨Z2160,(R Z5458 u91 91),Z2160,Z2160⟩,⟨Z2910,Z6246,Z2910,Z2910⟩⟩,⟨⟨Z885,Z4146,(R Z7484 u16 16),Z885⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5016 u79 79) u106 106),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u14 Z2367 14),(R Z5556 u124 124),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3183 u30 30),Z6630,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3527,Z6964,(R u4 Z147 4)⟩,⟨Z1113,(R Z4474 u106 106),(R (R Z7747 u30 30) u64 64),Z1113⟩,⟨(R u53 Z1874 53),Z5182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,(R Z5760 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R Z332 u79 79),Z3716,(R Z7173 u16 16),(R Z332 u79 79)⟩,⟨(R Z1234 u96 96),(R Z4664 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2026,Z5333,Z2026,Z2026⟩,⟨(R u117 Z2786 117),Z5958,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3880,(R (R Z7410 u16 16) u64 64),(R u68 Z577 68)⟩,⟨Z1464,(R Z4938 u79 79),Z1464,Z1464⟩,⟨Z2225,(R (R Z5479 u91 91) u126 126),Z2225,Z2225⟩,⟨(R u121 Z2936 121),(R Z6362 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z930,Z4210,(R Z7568 u30 30),Z930⟩,⟨(R u65 Z1698 65),(R Z5041 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2465,(R Z5585 u124 124),Z2465,Z2465⟩,⟨(R Z3259 u125 125),(R Z6710 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3572,(R Z7015 u64 64),(R u68 Z166 68)⟩,⟨Z1129,Z4512,Z7819,Z1129⟩,⟨Z1939,(R Z5221 u91 91),Z1939,Z1939⟩,⟨Z2692,(R (R Z5784 u106 106) u126 126),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z377 68),Z3761,(R Z7228 u30 30),(R u68 Z377 68)⟩,⟨(R Z1310 u30 30),(R Z4702 u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2064,Z5383,Z2064,Z2064⟩,⟨(R u117 Z2836 117),Z6034,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4066 u79 79),(R Z7436 u16 16),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1497 u125 125),(R (R (R Z4964 u79 79) u91 91) u126 126),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2254,(R Z5502 u91 91),Z2254,Z2254⟩,⟨(R u57 Z2955 57),(R Z6446 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4274 u106 106),Z7639,(R u4 Z982 4)⟩,⟨Z1738,Z5064,Z1738,Z1738⟩,⟨Z2491,Z5675,Z2491,Z2491⟩,⟨Z3339,(R Z6784 u16 16),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,(R (R Z6792 u16 16) u64 64),(R u1 Z6 1)⟩,⟨(R u4 Z990 4),Z4296,(R Z7646 u30 30),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),Z5082,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2497,(R Z5690 u124 124),Z2497,Z2497⟩⟩,⟨⟨(R u68 Z171 68),Z3586,(R Z7030 u64 64),(R u68 Z171 68)⟩,⟨Z1137,Z4526,(R Z7836 u64 64),Z1137⟩,⟨Z1950,(R Z5232 u124 124),Z1950,Z1950⟩,⟨(R Z2714 u124 124),Z5798,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R Z7252 u30 30),(R u1 Z389 1)⟩,⟨Z1322,(R Z4712 u124 124),Z1322,Z1322⟩,⟨Z2072,(R Z5401 u126 126),Z2072,Z2072⟩,⟨(R u117 Z2848 117),Z6078,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4080 u79 79),(R (R Z7443 u16 16) u64 64),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z4970 u79 79),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2264,(R (R Z5507 u91 91) u124 124),Z2264,Z2264⟩,⟨(R u57 Z3000 57),Z6470,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3422,(R Z6877 u64 64),(R u65 Z27 65)⟩,⟨(R u53 Z1039 53),(R Z4344 u91 91),(R Z7688 u30 30),(R u53 Z1039 53)⟩,⟨Z1813,(R Z5136 u126 126),Z1813,Z1813⟩,⟨Z2585,(R Z5710 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z219 65),Z3633,(R (R Z7081 u16 16) u64 64),(R u65 Z219 65)⟩,⟨Z1169,(R Z4570 u106 106),Z1169,Z1169⟩,⟨Z1970,(R (R Z5274 u106 106) u124 124),Z1970,Z1970⟩,⟨(R u53 Z2736 53),Z5843,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3827,(R Z7302 u16 16),(R u14 Z459 14)⟩,⟨Z1346,(R Z4732 u126 126),Z1346,Z1346⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5425 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2899,Z6186,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z814 1),(R Z4118 u79 79),(R Z7464 u16 16),(R u1 Z814 1)⟩,⟨Z1566,(R (R Z5002 u79 79) u106 106),Z1566,Z1566⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z5539 u124 124),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R Z3074 u64 64),(R Z6531 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,(R (R Z6936 u16 16) u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,Z4374,Z7719,Z1082⟩,⟨(R u68 Z1848 68),(R Z5162 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,(R Z5748 u126 126),Z2639,Z2639⟩⟩,⟨⟨Z290,Z3686,(R Z7133 u30 30),Z290⟩,⟨(R u32 Z1197 32),(R Z4614 u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2004,(R (R Z5310 u124 124) u126 126),Z2004,Z2004⟩,⟨(R u53 Z2757 53),(R Z5863 u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3863,(R Z7387 u64 64),(R Z543 u91 91)⟩,⟨Z1409,(R Z4923 u79 79),Z1409,Z1409⟩,⟨Z2199,(R (R Z5466 u91 91) u106 106),Z2199,Z2199⟩,⟨(R u57 Z2918 57),(R (R Z6310 u16 16) u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z897,Z4174,Z7501,Z897⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5022 u79 79),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5568,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6654,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3536,Z6976,(R u4 Z155 4)⟩,⟨Z1118,Z4492,(R (R Z7765 u30 30) u64 64),Z1118⟩,⟨(R u117 Z1900 117),(R (R Z5190 u124 124) u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,(R (R Z5772 u106 106) u126 126),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z341 4),Z3724,(R Z7190 u16 16),(R u4 Z341 4)⟩,⟨(R u57 Z1253 57),Z4678,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2038,(R Z5360 u124 124),Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z5978,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3885,(R (R Z7422 u16 16) u64 64),(R u68 Z587 68)⟩,⟨Z1473,(R Z4951 u79 79),Z1473,Z1473⟩,⟨(R u111 Z2233 111),(R (R Z5491 u91 91) u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2944 121),(R Z6398 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z942,Z4234,Z7586,Z942⟩,⟨Z1713,(R Z5047 u79 79),Z1713,Z1713⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5661 u126 126),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨(R (R Z3314 u96 96) u126 126),(R Z6738 u30 30),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z6830,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z4303 u124 124),(R (R Z7651 u30 30) u64 64),(R u68 Z1006 68)⟩,⟨Z1773,(R Z5093 u91 91),Z1773,Z1773⟩,⟨Z2506,(R Z5695 u124 124),Z2506,Z2506⟩⟩,⟨⟨(R u1 Z176 1),Z3594,Z7048,(R u1 Z176 1)⟩,⟨Z1154,(R Z4544 u124 124),Z7844,Z1154⟩,⟨Z1955,(R Z5248 u106 106),Z1955,Z1955⟩,⟨(R Z2718 u124 124),(R Z5804 u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R Z7264 u64 64),(R u65 Z415 65)⟩,⟨Z1328,Z4720,Z1328,Z1328⟩,⟨Z2078,Z5408,Z2078,Z2078⟩,⟨Z2878,(R Z6110 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z719,(R Z4088 u79 79),(R (R Z7449 u16 16) u30 30),Z719⟩,⟨(R u32 Z1554 32),(R Z4975 u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2275,Z5523,Z2275,Z2275⟩,⟨(R u57 Z3010 57),(R Z6490 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3428,Z6895,(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z4354 u91 91),(R Z7695 u30 30),(R u117 Z1053 117)⟩,⟨Z1817,Z5141,Z1817,Z1817⟩,⟨Z2601,Z5719,Z2601,Z2601⟩⟩,⟨⟨(R u14 Z243 14),Z3642,Z7114,(R u14 Z243 14)⟩,⟨Z1176,(R (R Z4578 u106 106) u124 124),Z1176,Z1176⟩,⟨Z1974,(R Z5282 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2741 117),(R Z5848 u126 126),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3832,(R Z7333 u30 30),(R (R Z488 u78 78) u106 106)⟩,⟨Z1363,(R Z4907 u79 79),Z1363,Z1363⟩,⟨Z2147,(R (R Z5444 u91 91) u106 106),Z2147,Z2147⟩,⟨Z2903,Z6206,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z840 65),Z4126,(R Z7470 u16 16),(R u65 Z840 65)⟩,⟨Z1570,(R Z5008 u79 79),Z1570,Z1570⟩,⟨Z2360,(R Z5545 u106 106),Z2360,Z2360⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6566 u30 30) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,(R Z6940 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),Z4406,(R Z7729 u64 64),(R Z1101 u30 30)⟩,⟨(R u68 Z1857 68),Z5174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2647,(R Z5752 u126 126),Z2647,Z2647⟩⟩,⟨⟨Z301,Z3692,Z7146,Z301⟩,⟨Z1221,Z4650,Z1221,Z1221⟩,⟨Z2010,(R (R Z5317 u91 91) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2761 53),(R Z5867 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3873,(R Z7399 u16 16),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4930 u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2215 u47 47),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6326 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z911,Z4186,(R Z7521 u64 64),Z911⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5026 u79 79) u124 124),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u111 Z2435 111),Z5576,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3244,Z6674,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3546,(R Z6992 u30 30),(R u68 Z159 68)⟩,⟨Z1122,(R Z4502 u124 124),(R Z7790 u64 64),Z1122⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5208 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2674,(R (R Z5776 u106 106) u124 124),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z361 68),Z3729,(R Z7194 u16 16),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),(R Z4686 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,(R Z5370 u124 124),Z2053,Z2053⟩,⟨(R u53 Z2819 53),Z5994,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,(R Z4052 u79 79),(R Z7428 u16 16),Z599⟩,⟨Z1478,(R (R (R Z4956 u79 79) u91 91) u106 106),Z1478,Z1478⟩,⟨Z2242,(R Z5495 u91 91),Z2242,Z2242⟩,⟨(R u57 Z2948 57),Z6414,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z968 u91 91),(R Z4244 u124 124),(R (R Z7596 u30 30) u64 64),(R Z968 u91 91)⟩,⟨Z1723,(R (R Z5051 u79 79) u124 124),Z1723,Z1723⟩,⟨(R u111 Z2484 111),(R Z5666 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3319,(R Z6763 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R Z6839 u30 30),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4314 u91 91),Z7662,(R u68 Z1013 68)⟩,⟨Z1787,(R (R Z5100 u91 91) u126 126),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5700 u126 126),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3614,(R Z7067 u64 64),(R u65 Z202 65)⟩,⟨Z1158,Z4552,Z1158,Z1158⟩,⟨Z1962,(R Z5258 u106 106),Z1962,Z1962⟩,⟨(R u53 Z2724 53),Z5810,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3794,(R Z7289 u64 64),(R u65 Z424 65)⟩,⟨Z1334,(R (R Z4724 u124 124) u126 126),Z1334,Z1334⟩,⟨Z2082,Z5414,Z2082,Z2082⟩,⟨Z2890,Z6142,Z2890,Z2890⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4104 u79 79),(R Z7454 u16 16),(R (R Z730 u16 16) u47 47)⟩,⟨(R u32 Z1558 32),(R Z4991 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5529 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),Z6502,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6908,Z35⟩,⟨(R u117 Z1062 117),(R (R Z4360 u91 91) u124 124),(R Z7704 u64 64),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z5150 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z5724,Z2608,Z2608⟩⟩,⟨⟨Z264,Z3651,Z7120,Z264⟩,⟨Z1180,(R (R Z4584 u106 106) u126 126),Z1180,Z1180⟩,⟨Z1978,(R Z5295 u124 124),Z1978,Z1978⟩,⟨(R u117 Z2747 117),(R Z5852 u126 126),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z493,Z3839,(R Z7352 u64 64),Z493⟩,⟨Z1394,(R Z4914 u79 79),Z1394,Z1394⟩,⟨Z2154,(R (R Z5452 u91 91) u126 126),Z2154,Z2154⟩,⟨Z2907,Z6226,Z2907,Z2907⟩⟩,⟨⟨Z864,Z4134,(R (R Z7478 u16 16) u64 64),Z864⟩,⟨Z1594,(R (R Z5012 u79 79) u106 106),Z1594,Z1594⟩,⟨(R u14 Z2364 14),(R (R Z5549 u106 106) u126 126),(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6594,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R (R Z6945 u16 16) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,Z4418,(R Z7739 u30 30),Z1107⟩,⟨(R u68 Z1863 68),Z5179,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,(R Z5757 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R Z328 u79 79),Z3710,(R Z7166 u64 64),(R Z328 u79 79)⟩,⟨Z1231,Z4660,Z1231,Z1231⟩,⟨(R u111 Z2018 111),(R (R Z5325 u91 91) u126 126),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2782 117),(R Z5871 u126 126),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3877,(R Z7403 u16 16),(R u4 Z561 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z4935 u79 79) u126 126),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2222 111),(R Z5475 u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2932 121),(R (R Z6346 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z916,(R Z4194 u91 91),Z7541,Z916⟩,⟨(R u65 Z1689 65),(R Z5038 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2444 111),(R Z5582 u126 126),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u111 Z3254 111),Z6694,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3564,Z7004,(R u68 Z163 68)⟩,⟨Z1126,Z4509,(R Z7811 u64 64),Z1126⟩,⟨Z1933,(R Z5216 u91 91),Z1933,Z1933⟩,⟨Z2681,(R (R Z5780 u106 106) u124 124),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z371 68),Z3758,(R Z7198 u16 16),(R u68 Z371 68)⟩,⟨Z1291,Z4696,Z1291,Z1291⟩,⟨Z2058,(R (R Z5379 u106 106) u124 124),Z2058,Z2058⟩,⟨(R u117 Z2833 117),Z6010,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4061 u79 79) u91 91),(R (R Z7433 u16 16) u64 64),(R u14 Z607 14)⟩,⟨Z1487,(R (R Z4961 u79 79) u91 91),Z1487,Z1487⟩,⟨Z2246,(R Z5499 u91 91),Z2246,Z2246⟩,⟨(R u57 Z2952 57),Z6430,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4254 u91 91),(R Z7633 u30 30),(R u4 Z976 4)⟩,⟨Z1734,(R (R Z5055 u79 79) u124 124),Z1734,Z1734⟩,⟨(R u111 Z2488 111),(R (R Z5670 u106 106) u126 126),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3331,(R Z6781 u16 16),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6858,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R Z4328 u91 91),Z7678,(R u53 Z1027 53)⟩,⟨Z1799,(R Z5112 u124 124),Z1799,Z1799⟩,⟨Z2576,Z5704,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z212 65),Z3618,(R Z7075 u16 16),(R u65 Z212 65)⟩,⟨Z1163,(R Z4564 u106 106),Z1163,Z1163⟩,⟨Z1966,(R Z5266 u126 126),Z1966,Z1966⟩,⟨(R u53 Z2729 53),(R (R Z5814 u124 124) u126 126),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3806,(R Z7298 u16 16),(R u65 Z431 65)⟩,⟨Z1338,(R Z4728 u124 124),Z1338,Z1338⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5419 u91 91),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2894,Z6162,Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4111 u79 79) u124 124),(R Z7459 u16 16),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1562 32),(R Z4998 u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5533,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u121 Z3039 121),Z6519,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3464,Z6928,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4364 u91 91) u126 126),(R Z7711 u64 64),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R (R Z5154 u106 106) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,(R Z5744 u124 124),Z2613,Z2613⟩⟩,⟨⟨(R Z279 u78 78),Z3675,(R Z7127 u64 64),(R Z279 u78 78)⟩,⟨(R u32 Z1184 32),Z4598,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2000,Z5306,Z2000,Z2000⟩,⟨Z2753,Z5859,Z2753,Z2753⟩⟩,⟨⟨Z514,Z3859,Z7366,Z514⟩,⟨(R u32 Z1401 32),(R (R Z4919 u79 79) u126 126),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2161,(R Z5460 u91 91),Z2161,Z2161⟩,⟨Z2911,(R Z6294 u16 16),Z2911,Z2911⟩⟩,⟨⟨Z887,(R Z4150 u106 106),(R (R Z7485 u16 16) u64 64),Z887⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5017 u79 79) u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u14 Z2368 14),(R Z5557 u126 126),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6634,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3528,Z6965,(R u4 Z151 4)⟩,⟨Z1114,(R Z4476 u106 106),(R (R Z7753 u30 30) u64 64),Z1114⟩,⟨(R u53 Z1877 53),Z5183,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2662,(R Z5768 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R Z333 u79 79),Z3718,Z7183,(R Z333 u79 79)⟩,⟨Z1235,(R Z4668 u126 126),Z1235,Z1235⟩,⟨Z2030,Z5352,Z2030,Z2030⟩,⟨(R u117 Z2789 117),Z5962,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3881,(R Z7414 u16 16),(R u68 Z580 68)⟩,⟨(R Z1469 u30 30),(R Z4941 u79 79),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2226 111),(R Z5480 u91 91),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2937 121),Z6374,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z935,(R Z4214 u106 106),Z7576,Z935⟩,⟨(R u65 Z1700 65),(R Z5042 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5586 u126 126),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3298,(R Z6716 u16 16),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,(R Z7021 u64 64),(R u68 Z167 68)⟩,⟨Z1130,(R Z4514 u106 106),(R Z7822 u64 64),Z1130⟩,⟨Z1942,Z5224,Z1942,Z1942⟩,⟨Z2693,(R Z5785 u106 106),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z378 68),Z3762,(R Z7237 u64 64),(R u68 Z378 68)⟩,⟨(R Z1311 u30 30),(R Z4704 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2065,(R Z5387 u124 124),Z2065,Z2065⟩,⟨(R u117 Z2843 117),(R Z6042 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4068 u79 79),(R Z7438 u16 16),(R u14 Z657 14)⟩,⟨(R Z1498 u125 125),(R (R Z4965 u79 79) u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2255,(R (R Z5503 u91 91) u124 124),Z2255,Z2255⟩,⟨(R u57 Z2956 57),(R Z6454 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4276 u106 106),(R Z7642 u64 64),(R u4 Z984 4)⟩,⟨Z1744,Z5067,Z1744,Z1744⟩,⟨Z2493,Z5676,Z2493,Z2493⟩,⟨Z3341,(R Z6785 u16 16),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3357,(R Z6819 u30 30),(R u1 Z7 1)⟩,⟨(R u68 Z999 68),Z4298,(R Z7647 u30 30),(R u68 Z999 68)⟩,⟨(R Z1763 u106 106),(R Z5090 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2498,(R Z5691 u126 126),Z2498,Z2498⟩⟩,⟨⟨(R u68 Z172 68),Z3589,(R Z7033 u64 64),(R u68 Z172 68)⟩,⟨Z1151,Z4530,Z7838,Z1151⟩,⟨Z1951,(R Z5233 u126 126),Z1951,Z1951⟩,⟨Z2715,(R Z5799 u124 124),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z392 1),Z3780,(R (R Z7256 u30 30) u64 64),(R u1 Z392 1)⟩,⟨Z1325,(R Z4714 u126 126),Z1325,Z1325⟩,⟨Z2073,Z5403,Z2073,Z2073⟩,⟨Z2857,Z6094,Z2857,Z2857⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z4082 u79 79) u106 106),(R (R Z7444 u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),(R Z4972 u79 79),(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,⟨Z2266,(R (R Z5508 u91 91) u126 126),Z2266,Z2266⟩,⟨(R u57 Z3001 57),Z6474,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3424,(R Z6880 u64 64),(R u65 Z28 65)⟩,⟨(R u53 Z1041 53),(R Z4346 u91 91),(R Z7689 u30 30),(R u53 Z1041 53)⟩,⟨Z1814,Z5137,Z1814,Z1814⟩,⟨Z2598,(R Z5713 u106 106),Z2598,Z2598⟩⟩,⟨⟨Z225,Z3635,(R Z7108 u30 30),Z225⟩,⟨Z1172,(R Z4572 u106 106),Z1172,Z1172⟩,⟨Z1971,(R (R Z5275 u106 106) u126 126),Z1971,Z1971⟩,⟨(R u117 Z2737 117),(R Z5844 u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z464,Z3828,(R Z7303 u16 16),Z464⟩,⟨Z1347,(R Z4904 u79 79),Z1347,Z1347⟩,⟨Z2138,(R (R Z5428 u91 91) u124 124),Z2138,Z2138⟩,⟨Z2900,Z6190,Z2900,Z2900⟩⟩,⟨⟨(R u1 Z817 1),(R Z4120 u79 79),(R (R Z7467 u16 16) u64 64),(R u1 Z817 1)⟩,⟨Z1567,(R Z5003 u79 79),Z1567,Z1567⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5540 u126 126),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3075 u64 64),(R Z6534 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z6937 u16 16),Z88⟩,⟨Z1088,(R Z4382 u106 106),(R Z7722 u64 64),Z1088⟩,⟨(R u68 Z1851 68),(R Z5163 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2644,Z5749,Z2644,Z2644⟩⟩,⟨⟨Z291,Z3689,(R (R Z7136 u30 30) u64 64),Z291⟩,⟨(R u32 Z1202 32),(R Z4616 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2007,(R Z5311 u124 124),Z2007,Z2007⟩,⟨(R u53 Z2758 53),(R Z5864 u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3864,(R Z7391 u64 64),(R (R Z544 u79 79) u91 91)⟩,⟨(R u32 Z1412 32),(R Z4926 u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2210 u47 47),(R (R Z5467 u91 91) u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2920 57),(R Z6314 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z899,Z4176,(R Z7502 u30 30),Z899⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5023 u79 79),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z5569 u124 124),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6658,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3540,(R Z6981 u64 64),(R u4 Z156 4)⟩,⟨Z1119,Z4496,(R (R Z7768 u30 30) u64 64),Z1119⟩,⟨(R u117 Z1903 117),(R Z5191 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,(R Z5773 u106 106),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3725,(R Z7191 u16 16),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),Z4680,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2044,Z5362,Z2044,Z2044⟩,⟨(R u53 Z2810 53),Z5982,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3886,(R (R Z7424 u16 16) u30 30),(R u68 Z589 68)⟩,⟨Z1474,(R (R Z4952 u79 79) u91 91),Z1474,Z1474⟩,⟨(R u111 Z2234 111),(R (R Z5492 u91 91) u126 126),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6402,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z964 u91 91),Z4238,(R Z7587 u64 64),(R Z964 u91 91)⟩,⟨Z1715,(R (R Z5048 u79 79) u124 124),Z1715,Z1715⟩,⟨(R u111 Z2481 111),Z5662,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z6747 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z6831,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z4306 u126 126),Z7655,(R u68 Z1008 68)⟩,⟨Z1776,(R Z5095 u91 91),Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5697,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3595,(R Z7052 u64 64),(R u1 Z180 1)⟩,⟨Z1155,(R Z4546 u126 126),(R Z7845 u64 64),Z1155⟩,⟨Z1957,Z5251,Z1957,Z1957⟩,⟨(R u53 Z2721 53),(R Z5805 u126 126),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3789,Z7279,(R u65 Z418 65)⟩,⟨Z1329,(R (R Z4721 u124 124) u126 126),Z1329,Z1329⟩,⟨Z2079,(R Z5409 u124 124),Z2079,Z2079⟩,⟨(R Z2880 u64 64),Z6114,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z722,(R Z4096 u79 79),(R (R Z7451 u16 16) u30 30),Z722⟩,⟨(R u32 Z1555 32),(R (R Z4976 u79 79) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5525,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),(R Z6493 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3430,(R Z6900 u64 64),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z4355 u91 91),(R (R Z7696 u30 30) u64 64),(R u117 Z1056 117)⟩,⟨Z1818,Z5142,Z1818,Z1818⟩,⟨Z2602,Z5720,Z2602,Z2602⟩⟩,⟨⟨(R u14 Z248 14),Z3644,(R Z7117 u64 64),(R u14 Z248 14)⟩,⟨Z1177,(R (R Z4579 u106 106) u124 124),Z1177,Z1177⟩,⟨Z1975,(R Z5283 u126 126),Z1975,Z1975⟩,⟨(R u117 Z2742 117),Z5849,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3833,Z7334,(R Z490 u106 106)⟩,⟨Z1364,(R Z4910 u79 79),Z1364,Z1364⟩,⟨Z2149,(R Z5445 u91 91),Z2149,Z2149⟩,⟨Z2904,Z6210,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z843 65),Z4128,(R (R Z7473 u16 16) u64 64),(R u65 Z843 65)⟩,⟨Z1571,(R (R Z5009 u79 79) u124 124),Z1571,Z1571⟩,⟨(R u14 Z2361 14),(R Z5546 u106 106),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6570,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,(R Z6941 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z4410 u124 124),(R Z7732 u64 64),Z1103⟩,⟨(R u68 Z1859 68),(R Z5175 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,(R Z5754 u106 106),Z2648,Z2648⟩⟩,⟨⟨Z302,Z3696,(R Z7151 u64 64),Z302⟩,⟨Z1224,Z4652,Z1224,Z1224⟩,⟨(R u111 Z2011 111),(R Z5318 u91 91),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2762 53),(R Z5868 u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3874,(R Z7400 u16 16),(R u4 Z554 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z4931 u79 79),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2216 111),(R (R (R Z5471 u91 91) u106 106) u126 126),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2928 57),(R Z6330 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z913,Z4188,(R Z7522 u30 30),Z913⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z5027 u79 79) u126 126),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z5579 u126 126),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R u111 Z3245 111),Z6682,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3547,(R Z6996 u30 30),(R u68 Z160 68)⟩,⟨Z1123,(R Z4504 u124 124),Z7792,Z1123⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5210 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2677,(R (R Z5777 u106 106) u126 126),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z365 68),Z3730,(R Z7195 u16 16),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),(R Z4688 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,(R Z5375 u106 106),Z2054,Z2054⟩,⟨(R u53 Z2820 53),Z5998,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z600 14),(R Z4056 u79 79),(R Z7429 u16 16),(R u14 Z600 14)⟩,⟨Z1479,(R (R Z4957 u79 79) u91 91),Z1479,Z1479⟩,⟨Z2243,(R (R Z5496 u91 91) u124 124),Z2243,Z2243⟩,⟨(R u57 Z2949 57),Z6418,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z969 u91 91),(R Z4246 u126 126),(R Z7604 u64 64),(R Z969 u91 91)⟩,⟨Z1724,(R (R Z5052 u79 79) u126 126),Z1724,Z1724⟩,⟨(R u111 Z2485 111),(R Z5667 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3323,(R Z6764 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,(R Z6844 u30 30),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z4322 u91 91),(R Z7666 u64 64),(R u68 Z1015 68)⟩,⟨Z1788,(R Z5101 u91 91),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5701,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3615,(R Z7071 u16 16),(R u65 Z206 65)⟩,⟨Z1160,(R Z4554 u106 106),Z1160,Z1160⟩,⟨Z1963,Z5259,Z1963,Z1963⟩,⟨(R u53 Z2725 53),(R Z5811 u124 124),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R Z7295 u16 16),(R u65 Z427 65)⟩,⟨Z1335,(R Z4725 u124 124),Z1335,Z1335⟩,⟨Z2083,(R (R Z5415 u124 124) u126 126),Z2083,Z2083⟩,⟨Z2891,Z6146,Z2891,Z2891⟩⟩,⟨⟨(R Z731 u47 47),(R Z4106 u79 79),(R Z7455 u16 16),(R Z731 u47 47)⟩,⟨(R u32 Z1559 32),(R (R Z4992 u79 79) u106 106),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2293 u124 124),(R Z5530 u126 126),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3015 57),Z6510,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3460,Z6913,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4361 u91 91) u126 126),Z7706,(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5151 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z5734,Z2609,Z2609⟩⟩,⟨⟨(R Z275 u78 78),Z3663,Z7122,(R Z275 u78 78)⟩,⟨Z1181,(R Z4586 u106 106),Z1181,Z1181⟩,⟨Z1984,(R Z5296 u126 126),Z1984,Z1984⟩,⟨(R u117 Z2748 117),(R Z5855 u126 126),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z500,Z3840,(R Z7353 u30 30),Z500⟩,⟨(R u32 Z1395 32),(R Z4915 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2157,(R Z5453 u91 91),Z2157,Z2157⟩,⟨Z2908,(R Z6230 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z879,Z4142,(R Z7479 u16 16),Z879⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5014 u79 79) u106 106),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2365,Z5552,Z2365,Z2365⟩,⟨(R (R Z3181 u30 30) u64 64),Z6602,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3506,Z6953,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,Z4470,(R Z7743 u30 30),Z1108⟩,⟨(R u68 Z1864 68),(R Z5180 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,(R (R Z5758 u106 106) u124 124),Z2659,Z2659⟩⟩,⟨⟨(R Z329 u79 79),Z3712,(R Z7169 u64 64),(R Z329 u79 79)⟩,⟨(R Z1232 u96 96),(R Z4661 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2021 111),(R Z5326 u91 91),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2783 117),(R (R Z5872 u124 124) u126 126),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3878,(R Z7406 u16 16),(R u4 Z566 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4936 u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2223,(R Z5477 u91 91),Z2223,Z2223⟩,⟨(R u121 Z2933 121),Z6350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z917,Z4198,(R Z7563 u64 64),Z917⟩,⟨(R u65 Z1692 65),(R (R Z5039 u79 79) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5583,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u111 Z3256 111),(R Z6697 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,Z7005,(R u68 Z164 68)⟩,⟨Z1127,Z4510,(R Z7814 u64 64),Z1127⟩,⟨Z1935,(R (R Z5219 u91 91) u124 124),Z1935,Z1935⟩,⟨Z2689,(R Z5782 u106 106),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z372 68),Z3759,(R (R Z7201 u16 16) u64 64),(R u68 Z372 68)⟩,⟨Z1296,(R Z4698 u124 124),Z1296,Z1296⟩,⟨Z2059,(R (R Z5380 u106 106) u126 126),Z2059,Z2059⟩,⟨(R u117 Z2834 117),Z6014,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4062 u79 79) u91 91),(R (R Z7434 u16 16) u30 30),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),(R (R Z4962 u79 79) u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2248,(R (R Z5500 u91 91) u124 124),Z2248,Z2248⟩,⟨(R u57 Z2953 57),Z6434,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4268,Z7635,(R u4 Z978 4)⟩,⟨Z1735,(R (R Z5056 u79 79) u126 126),Z1735,Z1735⟩,⟨(R u111 Z2489 111),(R Z5671 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3333,(R Z6782 u16 16),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3415,(R Z6862 u64 64),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z4330 u91 91) u106 106),(R Z7681 u64 64),(R u53 Z1032 53)⟩,⟨Z1802,(R Z5128 u106 106),Z1802,Z1802⟩,⟨Z2579,(R (R Z5705 u124 124) u126 126),Z2579,Z2579⟩⟩,⟨⟨(R u65 Z213 65),Z3619,(R Z7076 u16 16),(R u65 Z213 65)⟩,⟨Z1164,(R Z4566 u106 106),Z1164,Z1164⟩,⟨Z1967,(R Z5268 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2732 53),(R Z5815 u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z3809,(R Z7299 u16 16),Z436⟩,⟨Z1339,(R Z4729 u126 126),Z1339,Z1339⟩,⟨(R u121 Z2123 121),(R (R Z5421 u91 91) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,(R Z6166 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4112 u79 79) u124 124),(R (R Z7460 u16 16) u64 64),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1563 32),(R (R Z4999 u79 79) u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5535,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6526,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,(R Z6931 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,(R Z4366 u91 91),Z7712,Z1070⟩,⟨(R u4 Z1836 4),(R Z5156 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2623,(R Z5745 u126 126),Z2623,Z2623⟩⟩,⟨⟨(R Z280 u78 78),Z3677,(R Z7128 u30 30),(R Z280 u78 78)⟩,⟨Z1186,Z4600,Z1186,Z1186⟩,⟨(R Z2001 u47 47),(R Z5307 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2754 53),(R (R Z5860 u124 124) u126 126),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z515,Z3860,(R Z7369 u64 64),Z515⟩,⟨Z1403,(R Z4920 u79 79),Z1403,Z1403⟩,⟨Z2189,(R (R Z5461 u91 91) u124 124),Z2189,Z2189⟩,⟨(R u57 Z2914 57),(R Z6298 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z888,Z4154,(R (R Z7488 u16 16) u64 64),Z888⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z5018 u79 79) u106 106) u124 124),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u109 Z2376 109),Z5558,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3211,Z6638,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3530,(R Z6970 u64 64),(R u4 Z152 4)⟩,⟨Z1115,Z4480,(R (R Z7758 u30 30) u64 64),Z1115⟩,⟨(R u53 Z1883 53),(R Z5187 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2663,(R Z5769 u106 106),Z2663,Z2663⟩⟩,⟨⟨Z334,Z3719,Z7184,Z334⟩,⟨(R u57 Z1239 57),Z4670,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,(R Z5353 u106 106),Z2032,Z2032⟩,⟨Z2806,Z5966,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),Z3882,(R Z7418 u16 16),(R u68 Z581 68)⟩,⟨(R Z1470 u30 30),(R (R Z4942 u79 79) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2228 111),(R Z5488 u91 91),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2938 121),Z6378,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z938,Z4218,(R Z7577 u64 64),Z938⟩,⟨(R u65 Z1703 65),(R (R Z5044 u79 79) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z5653 u106 106),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z6730 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,Z7023,(R u68 Z168 68)⟩,⟨Z1132,(R Z4516 u106 106),(R Z7829 u64 64),Z1132⟩,⟨Z1945,(R Z5225 u106 106),Z1945,Z1945⟩,⟨Z2699,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z379 68),Z3763,(R Z7238 u30 30),(R u68 Z379 68)⟩,⟨Z1316,Z4706,Z1316,Z1316⟩,⟨Z2068,Z5389,Z2068,Z2068⟩,⟨(R u117 Z2844 117),Z6054,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4076 u79 79),(R Z7439 u16 16),(R u14 Z659 14)⟩,⟨(R Z1499 u125 125),(R Z4967 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2256,(R (R Z5504 u91 91) u126 126),Z2256,Z2256⟩,⟨(R u121 Z2981 121),Z6458,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4278,(R Z7643 u30 30),(R u4 Z986 4)⟩,⟨Z1750,(R Z5070 u124 124),Z1750,Z1750⟩,⟨Z2494,(R Z5677 u124 124),Z2494,Z2494⟩,⟨Z3351,(R Z6787 u16 16),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z6820,(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),Z4300,(R Z7648 u30 30),(R u68 Z1002 68)⟩,⟨(R Z1764 u106 106),(R Z5091 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2499,Z5693,Z2499,Z2499⟩⟩,⟨⟨(R u68 Z173 68),Z3591,(R Z7036 u64 64),(R u68 Z173 68)⟩,⟨Z1152,Z4532,(R Z7839 u64 64),Z1152⟩,⟨Z1952,Z5234,Z1952,Z1952⟩,⟨(R Z2716 u124 124),(R Z5800 u126 126),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z395 1),Z3782,Z7260,(R u1 Z395 1)⟩,⟨Z1326,(R Z4716 u126 126),Z1326,Z1326⟩,⟨Z2076,Z5404,Z2076,Z2076⟩,⟨Z2859,(R Z6098 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z716,(R (R Z4084 u79 79) u106 106),(R (R Z7447 u16 16) u30 30),Z716⟩,⟨(R (R (R Z1552 u78 78) u96 96) u126 126),(R Z4973 u79 79),(R (R (R Z1552 u78 78) u96 96) u126 126),(R (R (R Z1552 u78 78) u96 96) u126 126)⟩,⟨Z2267,Z5521,Z2267,Z2267⟩,⟨(R u57 Z3002 57),Z6477,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3425,(R Z6883 u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1043 53),(R Z4350 u91 91),(R Z7692 u30 30),(R u53 Z1043 53)⟩,⟨Z1815,(R Z5138 u106 106),Z1815,Z1815⟩,⟨Z2599,(R (R Z5714 u106 106) u124 124),Z2599,Z2599⟩⟩,⟨⟨Z228,Z3637,Z7109,Z228⟩,⟨Z1173,(R Z4574 u106 106),Z1173,Z1173⟩,⟨Z1972,(R Z5276 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2738 117),Z5846,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z469,Z3829,(R (R Z7306 u16 16) u64 64),Z469⟩,⟨Z1349,(R Z4905 u79 79),Z1349,Z1349⟩,⟨Z2140,(R (R Z5429 u91 91) u126 126),Z2140,Z2140⟩,⟨Z2901,(R Z6194 u30 30),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z819 1),Z4122,(R Z7468 u16 16),(R u1 Z819 1)⟩,⟨Z1568,(R Z5005 u79 79),Z1568,Z1568⟩,⟨Z2348,(R Z5542 u106 106),Z2348,Z2348⟩,⟨(R Z3077 u64 64),(R Z6542 u30 30),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3493,(R Z6938 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z4386,Z7723,(R Z1098 u30 30)⟩,⟨(R u68 Z1853 68),Z5164,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,(R (R Z5750 u124 124) u126 126),Z2645,Z2645⟩⟩,⟨⟨Z295,Z3690,Z7141,Z295⟩,⟨Z1205,Z4619,Z1205,Z1205⟩,⟨(R u111 Z2008 111),(R Z5312 u126 126),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2759 53),Z5865,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3866,(R Z7394 u64 64),(R (R Z545 u79 79) u91 91)⟩,⟨(R u32 Z1413 32),(R (R Z4927 u79 79) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2212 u47 47),(R (R Z5468 u91 91) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2921 57),(R Z6318 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z901,(R Z4178 u124 124),(R Z7511 u64 64),Z901⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5024 u79 79),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 Z2432 111),(R Z5570 u126 126),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3237 u47 47),Z6666,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3542,Z6986,(R u4 Z157 4)⟩,⟨Z1120,Z4498,(R Z7786 u64 64),Z1120⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5192 u126 126),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2670,(R Z5774 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R u4 Z347 4),Z3726,(R (R Z7192 u16 16) u30 30),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z4682 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2051,Z5366,Z2051,Z2051⟩,⟨(R u53 Z2817 53),Z5985,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3967 u126 126),(R Z7425 u16 16),(R u68 Z590 68)⟩,⟨Z1475,(R (R Z4954 u79 79) u91 91),Z1475,Z1475⟩,⟨Z2235,(R Z5493 u91 91),Z2235,Z2235⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨Z966,Z4240,(R Z7588 u30 30),Z966⟩,⟨Z1718,(R (R Z5049 u79 79) u126 126),Z1718,Z1718⟩,⟨(R u111 Z2482 111),(R Z5663 u106 106),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z6749 u16 16),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z3316 u96 96) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z6835,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4308 u126 126),Z7656,(R u68 Z1010 68)⟩,⟨Z1779,(R Z5096 u91 91),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5698,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3596,(R Z7053 u16 16),(R u1 Z181 1)⟩,⟨Z1156,(R Z4548 u126 126),(R Z7851 u64 64),Z1156⟩,⟨Z1959,(R Z5256 u126 126),Z1959,Z1959⟩,⟨(R u53 Z2722 53),Z5806,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3791,(R Z7282 u64 64),(R u65 Z421 65)⟩,⟨Z1331,(R (R Z4722 u124 124) u126 126),Z1331,Z1331⟩,⟨Z2080,(R Z5412 u124 124),Z2080,Z2080⟩,⟨(R Z2881 u64 64),Z6122,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4098 u79 79),(R (R (R Z7452 u16 16) u30 30) u64 64),(R (R Z728 u16 16) u47 47)⟩,⟨(R u32 Z1556 32),(R (R Z4977 u79 79) u126 126),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2290 u106 106),Z5526,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3012 57),(R Z6494 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3452,(R Z6902 u16 16),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z4356 u91 91),Z7700,(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R Z5145 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,(R Z5722 u124 124),Z2606,Z2606⟩⟩,⟨⟨Z251,Z3647,(R Z7118 u30 30),Z251⟩,⟨Z1178,(R (R Z4580 u106 106) u124 124),Z1178,Z1178⟩,⟨Z1976,Z5284,Z1976,Z1976⟩,⟨(R u117 Z2744 117),(R (R Z5850 u124 124) u126 126),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3835,(R Z7342 u64 64),(R (R Z491 u78 78) u106 106)⟩,⟨Z1366,(R (R Z4911 u79 79) u106 106),Z1366,Z1366⟩,⟨Z2150,(R Z5448 u91 91),Z2150,Z2150⟩,⟨Z2905,Z6214,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z849 65),(R Z4130 u91 91),(R Z7474 u16 16),(R u65 Z849 65)⟩,⟨Z1572,(R (R Z5010 u79 79) u126 126),Z1572,Z1572⟩,⟨Z2362,(R Z5547 u106 106),Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6582,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,(R Z6942 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R Z4414 u126 126),(R Z7733 u30 30),Z1104⟩,⟨(R u68 Z1860 68),(R Z5176 u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R Z5755 u106 106),Z2649,Z2649⟩⟩,⟨⟨Z303,Z3707,Z7159,Z303⟩,⟨(R Z1229 u96 96),Z4656,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2012 111),(R Z5320 u91 91),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2763 53),(R (R Z5869 u124 124) u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3875,(R (R Z7401 u16 16) u30 30),(R u4 Z555 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z4933 u79 79),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u111 Z2220 111),(R (R Z5472 u91 91) u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2929 57),(R Z6334 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z914,Z4190,(R (R Z7530 u30 30) u64 64),Z914⟩,⟨Z1659,(R Z5028 u79 79),Z1659,Z1659⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5580,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3246,(R Z6685 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3550,(R (R Z7000 u30 30) u64 64),(R u68 Z161 68)⟩,⟨Z1124,(R Z4506 u126 126),(R Z7793 u64 64),Z1124⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z5212 u91 91) u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2679,(R Z5778 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R Z7196 u16 16),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z4690,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5376 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2821 53),Z6002,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4058 u79 79),(R Z7430 u16 16),(R u14 Z602 14)⟩,⟨Z1481,(R (R Z4959 u79 79) u91 91),Z1481,Z1481⟩,⟨Z2244,(R (R Z5497 u91 91) u126 126),Z2244,Z2244⟩,⟨(R u57 Z2950 57),Z6425,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z970,Z4250,Z7619,Z970⟩,⟨Z1726,(R Z5053 u79 79),Z1726,Z1726⟩,⟨(R u111 Z2486 111),(R Z5668 u106 106),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3325,(R Z6769 u30 30),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R (R Z6847 u30 30) u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4324 u91 91),(R Z7672 u64 64),(R u68 Z1016 68)⟩,⟨Z1789,Z5103,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5702 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3616,(R (R Z7072 u16 16) u30 30),(R u65 Z207 65)⟩,⟨Z1161,(R Z4556 u106 106),Z1161,Z1161⟩,⟨Z1964,Z5261,Z1964,Z1964⟩,⟨(R u53 Z2726 53),(R Z5812 u126 126),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3801,(R Z7296 u16 16),(R u65 Z428 65)⟩,⟨Z1336,(R Z4726 u124 124),Z1336,Z1336⟩,⟨(R u57 Z2086 57),(R Z5416 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2892,Z6150,Z2892,Z2892⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4108 u79 79),(R Z7456 u16 16),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1560 32),(R Z4993 u79 79),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5531,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z6514,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,(R Z6916 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4362 u91 91) u126 126),Z7707,(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R Z5152 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,(R Z5735 u124 124),Z2610,Z2610⟩⟩,⟨⟨(R Z276 u78 78),Z3671,Z7123,(R Z276 u78 78)⟩,⟨Z1182,(R Z4588 u106 106),Z1182,Z1182⟩,⟨Z1990,Z5297,Z1990,Z1990⟩,⟨(R u117 Z2751 117),Z5856,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z506,Z3854,(R Z7358 u30 30),Z506⟩,⟨Z1396,(R Z4917 u79 79),Z1396,Z1396⟩,⟨Z2159,(R (R Z5454 u91 91) u106 106),Z2159,Z2159⟩,⟨Z2909,(R Z6234 u16 16),Z2909,Z2909⟩⟩,⟨⟨Z882,Z4144,(R (R Z7482 u16 16) u64 64),Z882⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5015 u79 79) u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u14 Z2366 14),Z5554,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6626 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3521,(R Z6958 u64 64),(R u4 Z144 4)⟩,⟨Z1110,Z4472,(R Z7744 u30 30),Z1110⟩,⟨Z1871,(R Z5181 u126 126),Z1871,Z1871⟩,⟨Z2660,(R (R Z5759 u106 106) u126 126),Z2660,Z2660⟩⟩,⟨⟨Z330,Z3713,(R Z7172 u64 64),Z330⟩,⟨(R Z1233 u96 96),(R Z4662 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2023 111),Z5328,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2785 117),Z5954,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3879,(R Z7407 u16 16),(R u68 Z574 68)⟩,⟨Z1447,(R (R Z4937 u79 79) u91 91),Z1447,Z1447⟩,⟨Z2224,(R (R Z5478 u91 91) u124 124),Z2224,Z2224⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z924,Z4206,(R Z7566 u64 64),Z924⟩,⟨(R u65 Z1694 65),(R (R Z5040 u79 79) u126 126),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,(R (R Z5584 u124 124) u126 126),Z2454,Z2454⟩,⟨(R u111 Z3257 111),(R Z6698 u64 64),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3570,(R Z7008 u64 64),(R u68 Z165 68)⟩,⟨Z1128,Z4511,(R Z7817 u64 64),Z1128⟩,⟨Z1937,(R (R Z5220 u91 91) u126 126),Z1937,Z1937⟩,⟨Z2691,(R (R Z5783 u106 106) u124 124),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z373 68),Z3760,(R Z7217 u30 30),(R u68 Z373 68)⟩,⟨Z1302,(R Z4700 u124 124),Z1302,Z1302⟩,⟨Z2060,(R Z5381 u106 106),Z2060,Z2060⟩,⟨(R u117 Z2835 117),Z6022,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4064 u79 79) u91 91),(R Z7435 u16 16),(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),(R (R (R Z4963 u79 79) u91 91) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2253,(R (R Z5501 u91 91) u126 126),Z2253,Z2253⟩,⟨(R u57 Z2954 57),Z6442,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4270,Z7637,(R u4 Z980 4)⟩,⟨Z1736,(R Z5063 u106 106),Z1736,Z1736⟩,⟨(R u111 Z2490 111),Z5673,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3337,(R (R Z6783 u16 16) u30 30),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z6868 u64 64),(R u65 Z25 65)⟩,⟨(R u53 Z1036 53),(R (R Z4332 u91 91) u106 106),(R Z7684 u64 64),(R u53 Z1036 53)⟩,⟨Z1803,Z5132,Z1803,Z1803⟩,⟨Z2581,(R Z5706 u124 124),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z214 65),Z3620,(R Z7077 u16 16),(R u65 Z214 65)⟩,⟨Z1165,(R Z4567 u106 106),Z1165,Z1165⟩,⟨Z1968,(R Z5270 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2734 53),(R Z5816 u126 126),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z440,Z3823,(R Z7300 u16 16),Z440⟩,⟨Z1340,(R Z4730 u126 126),Z1340,Z1340⟩,⟨(R u121 Z2125 121),(R Z5422 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2896,(R Z6174 u16 16),Z2896,Z2896⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4114 u79 79) u126 126),(R Z7462 u16 16),(R (R Z809 u79 79) u96 96)⟩,⟨Z1564,(R (R Z5000 u79 79) u126 126),Z1564,Z1564⟩,⟨(R u111 (R u109 Z2332 109) 111),Z5537,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3072,(R Z6529 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,(R Z6934 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4367 u91 91),Z7714,Z1076⟩,⟨(R u4 Z1837 4),Z5158,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2634,Z5746,Z2634,Z2634⟩⟩,⟨⟨Z281,Z3680,(R Z7129 u30 30),Z281⟩,⟨(R u32 Z1190 32),Z4604,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2002 u47 47),(R Z5308 u126 126),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2755 53),(R Z5861 u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z517,Z3861,(R Z7376 u64 64),Z517⟩,⟨(R u32 Z1406 32),(R Z4921 u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2193,(R Z5463 u91 91),Z2193,Z2193⟩,⟨(R u57 Z2916 57),(R Z6302 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z890,Z4166,Z7490,Z890⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5019 u79 79) u106 106) u126 126),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),Z5566,(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6646,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3531,(R Z6972 u30 30),(R u4 Z153 4)⟩,⟨Z1116,Z4486,(R Z7759 u30 30),Z1116⟩,⟨(R u53 Z1887 53),(R Z5188 u126 126),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2665,(R Z5770 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z335 4),Z3721,(R Z7187 u64 64),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z4672,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z5356,Z2033,Z2033⟩,⟨(R u53 Z2807 53),(R Z5970 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3883,(R Z7419 u16 16),(R u68 Z583 68)⟩,⟨(R Z1471 u30 30),(R (R Z4949 u79 79) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2230,(R Z5489 u91 91),Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z6382,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z940,Z4228,(R Z7578 u30 30),Z940⟩,⟨Z1706,(R (R Z5045 u79 79) u126 126),Z1706,Z1706⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z5654,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z6733 u16 16),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3577,(R Z7026 u64 64),(R u68 Z169 68)⟩,⟨Z1134,Z4518,(R Z7832 u64 64),Z1134⟩,⟨Z1948,Z5226,Z1948,Z1948⟩,⟨Z2704,(R (R Z5787 u106 106) u124 124),Z2704,Z2704⟩⟩,⟨⟨Z384,Z3775,(R Z7247 u64 64),Z384⟩,⟨Z1317,Z4708,Z1317,Z1317⟩,⟨Z2070,Z5399,Z2070,Z2070⟩,⟨(R u117 Z2845 117),Z6066,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4077 u79 79),(R Z7440 u16 16),(R u14 Z661 14)⟩,⟨Z1531,(R Z4968 u79 79),Z1531,Z1531⟩,⟨Z2258,(R Z5505 u91 91),Z2258,Z2258⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6462,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z987 4),Z4290,(R Z7644 u30 30),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),(R Z5071 u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2495,(R Z5678 u126 126),Z2495,Z2495⟩,⟨Z3352,(R Z6788 u16 16),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37378 ok37378)
