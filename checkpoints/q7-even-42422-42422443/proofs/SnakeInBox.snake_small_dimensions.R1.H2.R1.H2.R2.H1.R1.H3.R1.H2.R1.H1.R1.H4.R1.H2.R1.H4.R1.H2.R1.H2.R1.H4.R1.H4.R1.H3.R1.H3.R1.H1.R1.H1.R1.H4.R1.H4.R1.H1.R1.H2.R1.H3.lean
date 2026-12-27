import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s38355 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227925) (lf 855787293226024980) (lf 286725)) (node (lf 1384489) (lf 1135006071070359604) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1026915279751790636) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1035951066443415636) (lf 1892579) (lf 1892579))) (node (node (lf 1646761) (lf 3440961) (lf 990893083829436472) (lf 1646761)) (node (lf 8707709976289488437388) (lf 1026933973664432206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 7896125293534955274286) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941675) (lf 1022407285298987028) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3285391) (lf 7674728336952530599984) (lf 1812111379)) (node (lf 1482805) (lf 1135033558995271782) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 1035930175722176566) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175177905) (lf 936845487771353136) (lf 16175177905) (lf 16175177905))) (node (node (lf 1279072873453092876) (lf 810742499852582956) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 846779546229620890) (lf 1026922976333217822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810635) (lf 9298122885732774887482) (lf 1810635) (lf 1810635)) (node (lf 16443580633) (lf 720657313769357326) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1597575) (lf 3490079) (lf 855771900197453846) (lf 1597575)) (node (lf 12416524453) (lf 126452763508790) (lf 12416524453) (lf 12416524453)) (node (lf 127008023109831) (lf 963864884029325356) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 9298239994716249522262) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 972885282389688388) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 125353251864660) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306960662733) (lf 9371909855430677545006) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 1022431474689376278) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 936853188714823742) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 918828887084204062) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728659) (lf 1080977167783411766) (lf 1728659) (lf 1728659)) (node (lf 679987) (lf 1044959920871243838) (lf 679987) (lf 679987))) (node (node (lf 123156108083344) (lf 1035922479140667397) (lf 123156108083344) (lf 123156108083344)) (node (lf 8523341883) (lf 1135020364117164062) (lf 8523341883) (lf 8523341883)) (node (lf 68725718556749) (lf 8265069198701746569292) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980549853) (lf 936836692953399310) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1105927) (lf 3440941) (lf 828750302701617178) (lf 1105927)) (node (lf 11745452171) (lf 1026922978548154426) (lf 11745452171) (lf 11745452171)) (node (lf 7047159881) (lf 9371954890327439704108) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 9298240003512342544486) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 43433863553039) (lf 3408215) (lf 846773497975144484) (lf 43433863553039)) (node (lf 3288719405) (lf 1035945568885194757) (lf 3288719405) (lf 3288719405)) (node (lf 12322920481182758551622) (lf 837768492375031860) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523751535) (lf 124808529707088) (lf 8523751535) (lf 8523751535))) (node (node (lf 117657945956486) (lf 94566925828126) (lf 7969930297422576746566) (lf 117657945956486)) (node (lf 93696104730989123407855654) (lf 1008901980485435422) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1135030259721961526) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 720657313635139596) (lf 8389566517) (lf 8389566517))) (node (node (lf 88255274414891845003001860) (lf 95663149137925) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 1080987063388209182) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089167) (lf 9298122895628379537484) (lf 2089167) (lf 2089167)) (node (lf 2089213) (lf 7674728318260832927758) (lf 2089213) (lf 2089213)))) (node (node (node (lf 598057) (lf 3424567) (lf 855774099891798052) (lf 598057)) (node (lf 95119232770189) (lf 1008918475777507404) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 927837185984872494) (lf 13758980291) (lf 13758980291)) (node (lf 16175145161) (lf 1022425976460066828) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435957263) (lf 3514795) (lf 7674728331454972461094) (lf 5435957263)) (node (lf 797232803100295312) (lf 1135030260460388448) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781587041621250719886) (lf 8412724202890844700724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 1022418281623388198) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458905) (lf 123154228576286) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751532957909034) (lf 102258474139678) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14430036119) (lf 8855355991966666555450) (lf 14430036119) (lf 14430036119)) (node (lf 7986667575) (lf 972865489838211084) (lf 7986667575) (lf 7986667575))) (node (node (lf 56628003282983) (lf 837768495663366196) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 8264925065921484406828) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 8486466157483194499150) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 936836693356052500) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 7674728321559367811092) (lf 548875)) (node (lf 7046766631) (lf 102263641554998) (lf 7046766631) (lf 7046766631)) (node (lf 1026932878448541828) (lf 7527109346167288709164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 64328477483045) (lf 1080989262411497556) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1812045835) (lf 3178821) (lf 108864268927046) (lf 1812045835)) (node (lf 26941189349391) (lf 1080977169327194190) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344237589254090412032012) (lf 7896134300734210031662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 1022421578950361108) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 3457393) (lf 8560226095687728234544) (lf 12013707411)) (node (lf 64324987297813) (lf 1135039055815114759) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906966728) (lf 927853678659469366) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132506789224625) (lf 1022421581366280248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044242358287) (lf 837764097751072812) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 1144016568389681182) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832722075) (lf 8855446063959214129210) (lf 14832722075) (lf 14832722075)) (node (lf 1777849) (lf 846759202847375374) (lf 1777849) (lf 1777849)))) (node (node (node (lf 1335443) (lf 3227941) (lf 972865490509299734) (lf 1335443)) (node (lf 15637881001) (lf 138546787041285) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 1080958476085788716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 9298185957018279116896) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5167751181) (lf 3457359) (lf 972886381901316166) (lf 5167751181)) (node (lf 96218744414351) (lf 131948912214021) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 9371972905825460846638) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 1022413882771505178) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 3441021) (lf 972885284268736580) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1008900880973791262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51133264076869) (lf 126450682986550) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 1022438074846249028) (lf 2007251) (lf 2007251))) (node (node (lf 11208532131) (lf 1080958476085460999) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 125351037141022) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 9371873843126332932172) (lf 15101305037) (lf 15101305037)) (node (lf 1139544861982818492) (lf 7674584203072756809742) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 581639) (lf 3440943) (lf 891800697484918810) (lf 581639)) (node (lf 1417261) (lf 1080966174210916410) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 9371972904725949218860) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 124809066274904) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370651179753903570950) (lf 3539287) (lf 7969786163542802956324) (lf 81605370651179753903570950)) (node (lf 3288702993) (lf 1135024762768031830) (lf 3288702993) (lf 3288702993)) (node (lf 12322920480632667160590) (lf 918833285667848244) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 1022408385884373028) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825410071) (lf 98964972404766) (lf 8560262142076933308496) (lf 3825410071)) (node (lf 1515577) (lf 1135002771930857502) (lf 1515577) (lf 1515577)) (node (lf 12618104419007622332438) (lf 1144039658134208566) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072821) (lf 720658413146783756) (lf 2072821) (lf 2072821))) (node (node (lf 125905692565667) (lf 1008901983103090734) (lf 125905692565667) (lf 125905692565667)) (node (lf 17047216314) (lf 1144039658134208542) (lf 17047216314) (lf 17047216314)) (node (lf 53332555800657) (lf 9298167931624653324364) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114734817) (lf 8560280120191559106574) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1253511) (lf 3277113) (lf 990883188224786470) (lf 1253511)) (node (lf 103915728511117) (lf 1080976069681348684) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695947) (lf 1080959575597170734) (lf 1695947) (lf 1695947)) (node (lf 893027) (lf 1044959917515800588) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3457381) (lf 7674674293757002055728) (lf 9731956877)) (node (lf 1080961229026295952) (lf 1035953267547095140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192783) (lf 9371954894725486215220) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 936839988602601510) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 126450682544133) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 117653515976734) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348821) (lf 7896134307331279798330) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 846766899294666764) (lf 17114783975) (lf 17114783975))) (node (node (lf 88858040197222780681601030) (lf 927840488345157684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 810742494550982700) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 8855446074954330406990) (lf 15101305049) (lf 15101305049)) (node (lf 3227913) (lf 6493992585651732906004) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 8560262109091584475156) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 5637586949) (lf 3825606697) (lf 3825606697)) (node (lf 56630687883331) (lf 918828887621337132) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 1135039055815114836) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10403029131) (lf 3162439) (lf 127555966599272) (lf 10403029131)) (node (lf 34637770711055) (lf 1144027563976278094) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 9371873826633658515502) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1044959918052671508) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3359091) (lf 7969876246530466807864) (lf 14161207443)) (node (lf 103916265447603) (lf 1144046255204073479) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609906933904) (lf 1026932871938015286) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958563) (lf 124807321976894) (lf 958563) (lf 958563))) (node (node (lf 1288063580369010710) (lf 94563637493765) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 138551150198964) (lf 1008918473160097822) (lf 138551150198964) (lf 138551150198964)) (node (lf 120960373571738) (lf 8855473085556978401338) (lf 120960373571738) (lf 120960373571738)) (node (lf 1040507) (lf 720660612304289806) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3162407) (lf 846773497035620374) (lf 106501)) (node (lf 3959791659) (lf 139647037456438) (lf 3959791659) (lf 3959791659)) (node (lf 5436416071) (lf 8486466138791496826924) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 9371981940512506298464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 774698310208405636) (lf 3260753) (lf 990906277968969808) (lf 774698310208405636)) (node (lf 131404458745999) (lf 138546787287045) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 9372080992216517935150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 124805576917028) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836387863) (lf 3359103) (lf 8560226103384309628990) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1144008871808172062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 1026938369496236086) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023603) (lf 1022438075651555408) (lf 2023603) (lf 2023603))) (node (node (lf 12013854883) (lf 1144008872412823596) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148511) (lf 139646433132574) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843415) (lf 1035940071327039564) (lf 1843415) (lf 1843415)) (node (lf 1720444884832141374) (lf 8117315068041846112270) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1630343) (lf 3244337) (lf 1044923084815794202) (lf 1630343)) (node (lf 90673421184014633310388236) (lf 1144016568994218042) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564335817) (lf 9372026947921477763116) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 1022401787203895308) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 783705509597364358) (lf 3293529) (lf 7674728330355460833316) (lf 783705509597364358)) (node (lf 91882494582086001678942224) (lf 1026943869403299936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 8265069185507607035956) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 1022421580024102948) (lf 7449731119) (lf 7449731119))) (node (node (lf 5973155865) (lf 9060139038) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 918833285130780702) (lf 3825655833) (lf 3825655833)) (node (lf 16577667287) (lf 1135039055815114806) (lf 16577667287) (lf 16577667287)) (node (lf 16980549813) (lf 747685508469276684) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229469349) (lf 1035923580867362862) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325425) (lf 1135039055815114782) (lf 4228325425) (lf 4228325425)) (node (lf 193520556802128) (lf 9298194953222417596492) (lf 193520556802128) (lf 193520556802128)) (node (lf 139654890127584) (lf 846761402273316884) (lf 139654890127584) (lf 139654890127584)))) (node (node (node (lf 1253509) (lf 3391803) (lf 936845490254381104) (lf 1253509)) (node (lf 130304812884133) (lf 1144026464464650316) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 7600896323561772761134) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 1022413881966198798) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3539303) (lf 891816092124102704) (lf 10805715085)) (node (lf 3959857203) (lf 1144039658134208519) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 9298239976024551850036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488242360368) (lf 1022418282294476848) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627475) (lf 131950455947294) (lf 12550627475) (lf 12550627475)) (node (lf 103916399583387) (lf 131948911968286) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691760790363645214744) (lf 9298086856935755857978) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023641) (lf 7674638245168773726220) (lf 2023641) (lf 2023641))) (node (node (lf 127004935774371) (lf 1008905281503756340) (lf 127004935774371) (lf 127004935774371)) (node (lf 46734412161093) (lf 8855247897879028072492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101304993) (lf 9298194954321929224270) (lf 15101304993) (lf 15101304993)) (node (lf 3195149) (lf 8560027921910960783380) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 747685509140365334) (lf 1597573)) (node (lf 11879653543) (lf 123154228576310) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 7896134299634698403884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108474179749) (lf 9298167937122211463254) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3293511) (lf 972881983854805054) (lf 11476787339)) (node (lf 105015240155307) (lf 117656804573268) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793849485) (lf 1144009971320127534) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1022418280549646358) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3539315) (lf 8117540271112959230008) (lf 1220629)) (node (lf 103915996995733) (lf 783720896249823262) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761491) (lf 113255335444534) (lf 1761491) (lf 1761491)) (node (lf 974931) (lf 1022424880303865918) (lf 974931) (lf 974931))) (node (node (lf 10805772432) (lf 1008900883457245228) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 113255335444510) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9372026955618059157562) (lf 6510321749) (lf 6510321749)) (node (lf 1711436586065756268) (lf 103364831592462) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1155205) (lf 3309863) (lf 8117504223624242528278) (lf 1155205)) (node (lf 12550774955) (lf 102263641767994) (lf 12550774955) (lf 12550774955)) (node (lf 5973286981) (lf 8412724198492798189612) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 9371981942711529554020) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891648401540) (lf 3424597) (lf 1044956070567280732) (lf 918828891648401540)) (node (lf 8781505959783715651726) (lf 139646903238740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 1026919677798301748) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 15235252384) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 8117504248913009967172) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 918829986595848222) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632852) (lf 1144031961552699446) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 1044956066809143388) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 55528894308389) (lf 837765197128482862) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705567) (lf 1135024762163740702) (lf 69823216705567) (lf 69823216705567)) (node (lf 17114603735) (lf 8265105227498765598796) (lf 17114603735) (lf 17114603735)) (node (lf 2089199) (lf 8117360104038119899150) (lf 2089199) (lf 2089199)))) (node (node (node (lf 335889) (lf 3391797) (lf 747687708834709540) (lf 335889)) (node (lf 97318390292645) (lf 112159112200268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1022413881831981068) (lf 15638257833) (lf 15638257833))) (node (node (lf 927837190347636870) (lf 3408225) (lf 8560081975002093977638) (lf 927837190347636870)) (node (lf 132503030849705) (lf 1080987063388209157) (lf 132503030849705) (lf 132503030849705)) (node (lf 13893197967) (lf 1026919677798547508) (lf 13893197967) (lf 13893197967)) (node (lf 16175194287) (lf 1022435873675477028) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877015) (lf 113258757996574) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 1008905279020367902) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 918836584202731578) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800663) (lf 855771899526365196) (lf 8523800663) (lf 8523800663))) (node (node (lf 8412526037914533249156) (lf 1135002772669693998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 21475344432) (lf 783720896786710572) (lf 21475344432) (lf 21475344432)) (node (lf 1843421) (lf 1080977167783460942) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 103364831641620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384593) (lf 3522875) (lf 103366442352696) (lf 1384593)) (node (lf 8707709976289488486564) (lf 113258758045774) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 8855274920576303972398) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133264657432618) (lf 1022431474152505358) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3342697) (lf 1044938479454978096) (lf 14027071633)) (node (lf 12148170899) (lf 1080990361923141639) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 927843783054671926) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194289) (lf 1022424879364341808) (lf 16175194289) (lf 16175194289))) (node (node (lf 6241345557) (lf 139646903238686) (lf 6241345557) (lf 6241345557)) (node (lf 102816351084699) (lf 927843783054671902) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 1080966172667183162) (lf 14564384969) (lf 14564384969)) (node (lf 16577667257) (lf 882808890453426188) (lf 16577667257) (lf 16577667257))) (node (node (lf 8486285992611741450374) (lf 1035926879268028468) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 927836086473244716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 1008923970718318676) (lf 15101206689) (lf 15101206689)) (node (lf 3260687) (lf 7231952420594004721684) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 882808890990297108) (lf 548869)) (node (lf 2751782949) (lf 1135006071204577332) (lf 2751782949) (lf 2751782949)) (node (lf 918844288368394372) (lf 1080958476085542956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1080987063388209236) (lf 1859779) (lf 1859779))) (node (node (lf 7379454317793767374980) (lf 3473729) (lf 1044936279357980728) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1026933973798649934) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 9298077843139431333934) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 1022408384810631188) (lf 1958115) (lf 1958115))) (node (node (lf 1812127763) (lf 3375473) (lf 7969876242132420296752) (lf 1812127763)) (node (lf 31339638579237) (lf 1144040757645852677) (lf 31339638579237) (lf 31339638579237)) (node (lf 132505178579145) (lf 1080966172666970166) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057660081) (lf 1022435874480783408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 156136825372692) (lf 810742499986800684) (lf 156136825372692) (lf 156136825372692)) (node (lf 855786745484361882) (lf 1035930175722176542) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 9371909862027747311674) (lf 1810587) (lf 1810587)) (node (lf 16443580601) (lf 7674512145478718750734) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1204363) (lf 3522847) (lf 882793497961725974) (lf 1204363)) (node (lf 15637749925) (lf 126452897726518) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 1008900880974118956) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 9372026971011221946454) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3490125) (lf 990899680899203140) (lf 1155085)) (node (lf 131404458762415) (lf 126450682986501) (lf 131404458762415) (lf 131404458762415)) (node (lf 121510062301325) (lf 8855446057362144362542) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 124805308432410) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 3375485) (lf 972881985733853246) (lf 99516071190675)) (node (lf 134702591025301) (lf 927836086473162782) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995625029) (lf 1135020364117164086) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 1022425980218163268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 123156108083344) (lf 1035922481221517356) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228309039) (lf 1144027563506122782) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 8412643151291691417676) (lf 6241820749) (lf 6241820749)) (node (lf 16980484317) (lf 972865489972428814) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 122887) (lf 3457325) (lf 103364831690778) (lf 122887)) (node (lf 12550758563) (lf 1026922978682372154) (lf 12550758563) (lf 12550758563)) (node (lf 13490512069) (lf 8486529189186280128556) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 9372026979807314968678) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603750411) (lf 3424599) (lf 7010555471708161441828) (lf 25840603750411)) (node (lf 62125695688749) (lf 1035945571099918422) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364581849158054887438) (lf 8264979113515059462196) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 124809066578008) (lf 7584211023) (lf 7584211023))) (node (node (lf 117657878806662) (lf 94567060045854) (lf 8117504250012521594950) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 1026916379263352862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1144037459110920246) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 6051198665889813790732) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414894044227608580) (lf 95666437783598) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866543) (lf 1135030259721961502) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114521807) (lf 9371909871923351961676) (lf 17114521807) (lf 17114521807)) (node (lf 17114833137) (lf 8117450176030667472910) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 79791760605869320014184452) (lf 3473719) (lf 990882088713158692) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1026932874152804428) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679563) (lf 95663149203502) (lf 1679563) (lf 1679563)) (node (lf 16175145129) (lf 1022431474018287628) (lf 16175145129) (lf 16175145129))) (node (node (lf 3288473613) (lf 3539297) (lf 8117504232420335550502) (lf 3288473613)) (node (lf 1080961229026328744) (lf 1144037459580928096) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1712209) (lf 8486511179185817124916) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 124807187578918) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 123154362794014) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909018) (lf 112155286749214) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577650839) (lf 9298077849736501100602) (lf 16577650839) (lf 16577650839)) (node (lf 2089207) (lf 990879888347725836) (lf 2089207) (lf 2089207))) (node (node (lf 56628540153895) (lf 918833288956182580) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 8412499018511429255212) (lf 13624713411) (lf 13624713411)) (node (lf 1843409) (lf 8855401038958056620110) (lf 1843409) (lf 1843409)) (node (lf 3383707) (lf 972865490375082004) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 8117450179329202356244) (lf 286739)) (node (lf 3288670245) (lf 112159112134710) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878649892996) (lf 8264979109117012951084) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731139018789) (lf 1144039658134208596) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812062219) (lf 3195205) (lf 114361827065936) (lf 1812062219)) (node (lf 34637904994343) (lf 1135020364117164037) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947084) (lf 8265069182209072152622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1859755) (lf 1022424877485293588) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 3482023) (lf 7674701319752812838968) (lf 14161191059)) (node (lf 11363716797751741530148) (lf 1135039056553410672) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8265082710607389065360) (lf 112155823800374) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16174948529) (lf 1022425979412856888) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696870935) (lf 918828890909671468) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 927853678659469342) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728715) (lf 9298167921729048674362) (lf 1728715) (lf 1728715)) (node (lf 15638143161) (lf 7010438366023221690382) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597587) (lf 3260709) (lf 990879889018814486) (lf 1597587)) (node (lf 1400875) (lf 138547391594550) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 1144008871808499756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 9371972933313251541088) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3490127) (lf 990900780410830918) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 131950321729620) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886822541) (lf 9371981913024715604014) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 1022418280818081818) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 3473789) (lf 990899682778251332) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 1026915279751708702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672078421) (lf 131948912214070) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007219) (lf 1044959921273897028) (lf 2007219) (lf 2007219))) (node (node (lf 11476967587) (lf 1080958477629521964) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 126450682986526) (lf 8523341871) (lf 8523341871)) (node (lf 16980386013) (lf 963882476215369804) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 846767998940528654) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3457327) (lf 936836693758705690) (lf 1171591)) (node (lf 26941055082509) (lf 1135009369605242938) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 8855473077860397006892) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227529) (lf 1022395190134030348) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370723237347941498886) (lf 3178841) (lf 8117360116132747804708) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 1135024762902249558) (lf 7583703085) (lf 7583703085)) (node (lf 14027448523) (lf 7896125296833490157620) (lf 14027448523) (lf 14027448523)) (node (lf 7449927727) (lf 1022413883442593828) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972893719) (lf 98965106622494) (lf 8560280160873489334360) (lf 5972893719)) (node (lf 3825655861) (lf 1144009971319816222) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 1080990361923141686) (lf 14564384979) (lf 14564384979)) (node (lf 2007269) (lf 720660612170072076) (lf 2007269) (lf 2007269))) (node (node (lf 125906229436579) (lf 1026916381478387758) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1080990361923141662) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401323098192) (lf 9371954907919625748556) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072817) (lf 720658413683654676) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1384583) (lf 3309881) (lf 828759099197292592) (lf 1384583)) (node (lf 130304812916909) (lf 1080976069815566412) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 1135002771930923054) (lf 13893197963) (lf 13893197963)) (node (lf 1007725) (lf 1022399588314824718) (lf 1007725) (lf 1007725))) (node (node (lf 10805715087) (lf 3424615) (lf 8560118009296671146032) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1080989263820882020) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192781) (lf 9371972909123995729972) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1022431475763118118) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080595987) (lf 126452897726494) (lf 2080595987) (lf 2080595987)) (node (lf 105016045559963) (lf 123151745204254) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287332425) (lf 8265069188806141919290) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783959) (lf 7674584201973245181964) (lf 17114783959) (lf 17114783959))) (node (node (lf 88859811084653856798556166) (lf 98961684070405) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 810742496564248620) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 9298167932724164952142) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 6789140490831622602772) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 8560280123490093989908) (lf 1138821)) (node (lf 7046832169) (lf 8926167094) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 7896125292435443646508) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132901) (lf 1144046255204073556) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 11476770955) (lf 3211591) (lf 882809991307231294) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 1144027564110495822) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 1008901980485746734) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 1022401787874983958) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3391859) (lf 8117450199120411656248) (lf 12013756563)) (node (lf 101716973740197) (lf 1144046255808168048) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 1080976068271767606) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 124807724630084) (lf 958547) (lf 958547))) (node (node (lf 1288063580369010702) (lf 94566926155820) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 138551150198956) (lf 1080976068271767582) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810525) (lf 9298194943326812946490) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 747685508603494414) (lf 1007675) (lf 1007675)))) (node (node (node (lf 172037) (lf 3211559) (lf 8117360108436166410262) (lf 172037)) (node (lf 3959808043) (lf 918836587491065914) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 8855401020266358947884) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 9298240000213807661152) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3293521) (lf 1044949473497514064) (lf 918813498284261508)) (node (lf 7010555477762724118670) (lf 138547391594580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 918833285130797108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 124805711134758) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 3383707) (lf 7674737355146901635140) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 810743593928343582) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 1035945568885194806) (lf 64327135043605) (lf 64327135043605)) (node (lf 1859795) (lf 1044959922079203408) (lf 1859795) (lf 1859795))) (node (node (lf 12013887651) (lf 810743599364210734) (lf 12013887651) (lf 12013887651)) (node (lf 69823216705591) (lf 1008923970718318622) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843407) (lf 1080976068271833164) (lf 1843407) (lf 1843407)) (node (lf 1720444884832075838) (lf 846773496498749454) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 139271) (lf 3309873) (lf 846773497304055834) (lf 139271)) (node (lf 11068532859376786292748) (lf 927853682350473292) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15638077641) (lf 9372080991117006307372) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 124805308317708) (lf 15638257893) (lf 15638257893))) (node (node (lf 927820697673220230) (lf 3342681) (lf 6789194543922755797030) (lf 927820697673220230)) (node (lf 97318524526761) (lf 1035951066443415557) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040730831) (lf 8855364995867386429492) (lf 16040730831) (lf 16040730831)) (node (lf 16175194343) (lf 1022424878559035428) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893333) (lf 102263507337246) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 927840484519739422) (lf 3825639465) (lf 3825639465)) (node (lf 14564384919) (lf 1144046255204073526) (lf 14564384919) (lf 14564384919)) (node (lf 16443547829) (lf 792721504743063564) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229502117) (lf 1080959577006932014) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926021652528) (lf 1144046255204073502) (lf 175926021652528) (lf 175926021652528)) (node (lf 193520556769360) (lf 9372026965513663807564) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162371) (lf 738678309751390228) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384581) (lf 3440955) (lf 972874287273410608) (lf 1384581)) (node (lf 130303739076749) (lf 1144026464598868044) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 837765193840148526) (lf 44535388921925) (lf 44535388921925)) (node (lf 909355) (lf 1022418280012775438) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3211625) (lf 936852088397889584) (lf 11879456909)) (node (lf 3959873587) (lf 1144039658738401380) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 9372026952319524274228) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312604388730732592) (lf 103365904982064) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550627467) (lf 138546786844677) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 138546787041310) (lf 105015911276715) (lf 105015911276715)) (node (lf 12691792317210438467608) (lf 1008908577555513402) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023609) (lf 7231952416195958210572) (lf 2023609) (lf 2023609))) (node (node (lf 127005338443943) (lf 1008905281637974068) (lf 127005338443943) (lf 127005338443943)) (node (lf 55531042086981) (lf 9371756731943835041836) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 9298239990318203011150) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 846773496901402644) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 792721505414152214) (lf 1138823)) (node (lf 12416524455) (lf 123154362794038) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 8265069181109560524844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9003074085041039229124) (lf 8486529212276024311894) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624270987) (lf 3342663) (lf 990896382364319806) (lf 13624270987)) (node (lf 97318524510351) (lf 123154228576340) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301381) (lf 8265105211006091182126) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 124807187447830) (lf 8389501029) (lf 8389501029))) (node (node (lf 5704458261) (lf 3252619) (lf 8560280143281303289912) (lf 5704458261)) (node (lf 103916265447589) (lf 810742494416699422) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 963883575726948406) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 1022425979815510078) (lf 974899) (lf 974899))) (node (node (lf 123156108083344) (lf 1008900883591462956) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341815) (lf 963883575726948382) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057741) (lf 9372080998813587701818) (lf 68725987057741) (lf 68725987057741)) (node (lf 1711436586065756252) (lf 855771899660582926) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1220741) (lf 3326247) (lf 738678310154043418) (lf 1220741)) (node (lf 11611234443) (lf 963872583899070522) (lf 11611234443) (lf 11611234443)) (node (lf 7047028805) (lf 8486511174787770613804) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 9298240002412830916708) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1171471) (lf 3473749) (lf 6789149506826970382372) (lf 1171471)) (node (lf 8781505959783715618958) (lf 139646433132551) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 1080962874132054068) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 124807321747518) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517546404981246148614) (lf 3506559) (lf 8560226106682844512324) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 927837185984806942) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 1026943867054456886) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 1044959922884509788) (lf 2007157) (lf 2007157))) (node (node (lf 55528894341157) (lf 918829990421299246) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 1144031961552699422) (lf 34638307647519) (lf 34638307647519)) (node (lf 17114603727) (lf 8412679180088710447180) (lf 17114603727) (lf 17114603727)) (node (lf 2089151) (lf 7674674275065304383502) (lf 2089151) (lf 2089151)))) (node (node (node (lf 598033) (lf 3424565) (lf 792723705108496420) (lf 598033)) (node (lf 103915728511147) (lf 112159246417996) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302231115) (lf 9371756733043346669614) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 1022418279878557708) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3440993) (lf 8560118003799113007142) (lf 1187857)) (node (lf 132503030849681) (lf 1080987064797626464) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040714439) (lf 1080962874132299828) (lf 16040714439) (lf 16040714439)) (node (lf 17114718439) (lf 1022438072698765348) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 8926167070) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 1080962874132037662) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 7896125300132025040954) (lf 14430134471) (lf 14430134471)) (node (lf 8523800631) (lf 882793497290637324) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412526040113556504708) (lf 1144009971790233646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926021652528) (lf 6862972516317008347180) (lf 175926021652528) (lf 175926021652528)) (node (lf 15101304993) (lf 1135020364117213262) (lf 15101304993) (lf 15101304993)) (node (lf 3416479) (lf 855771900063236116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646737) (lf 3350935) (lf 855785095008075832) (lf 1646737)) (node (lf 8707655931444491223180) (lf 963883579015348302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458688525) (lf 9297996778346138517550) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 1022435872199081998) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3359083) (lf 7231979457584931782704) (lf 14027202705)) (node (lf 12550824099) (lf 1080990363466727526) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 102260219002934) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507191877809) (lf 1022425978875985968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241345549) (lf 139647037456414) (lf 6241345549) (lf 6241345549)) (node (lf 855787295844221098) (lf 102260219002910) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564384921) (lf 1144016568389894202) (lf 14564384921) (lf 14564384921)) (node (lf 2007273) (lf 990895281510514700) (lf 2007273) (lf 2007273))) (node (node (lf 1035920284480454790) (lf 1035926879402246196) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943860034904068) (lf 94563637575724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 1080981565829988436) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 7969822183543728963604) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155659) (lf 3326229) (lf 972880883537870868) (lf 155659)) (node (lf 3288670247) (lf 1144013270325116980) (lf 3288670247) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 1135001672419295276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 1135030259721961556) (lf 1859747) (lf 1859747))) (node (node (lf 1138699) (lf 3522881) (lf 104466222415934) (lf 1138699)) (node (lf 26941189349415) (lf 1035941170838618117) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 9371864819434403758126) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958091) (lf 1022413882368851988) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 3408241) (lf 8117450194722365145136) (lf 10134659219)) (node (lf 29140480991253) (lf 1144040758250029158) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 1135009369000722486) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 1044959919931719728) (lf 16175145169) (lf 16175145169))) (node (node (lf 156136825372684) (lf 94566925910060) (lf 156136825372684) (lf 156136825372684)) (node (lf 103916399665325) (lf 1080966172666970142) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832787659) (lf 8412724206189379584058) (lf 14832787659) (lf 14832787659)) (node (lf 1908953) (lf 720658413281001486) (lf 1908953) (lf 1908953)))) (node (node (node (lf 1335435) (lf 3178789) (lf 891800697216483350) (lf 1335435)) (node (lf 12416589993) (lf 131950321729590) (lf 12416589993) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 1026915279752036396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 9372081014206750490710) (lf 1892455) (lf 1892455))) (node (node (lf 3020038157) (lf 3408207) (lf 1044942876427747396) (lf 3020038157)) (node (lf 131403519221903) (lf 126452763508820) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 9298167915131978907694) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1022407285701640218) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3391869) (lf 990896384243367998) (lf 810731505810817156)) (node (lf 103915996881045) (lf 94563637493790) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995624981) (lf 123151745450038) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023669) (lf 1022431477776384068) (lf 2023669) (lf 2023669))) (node (node (lf 2617548835) (lf 1035922481355735084) (lf 2617548835) (lf 2617548835)) (node (lf 4228309023) (lf 117653516222494) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 8855365009061525962828) (lf 8389369941) (lf 8389369941)) (node (lf 16980484285) (lf 990879888481943566) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 188423) (lf 3522861) (lf 855771900465889306) (lf 188423)) (node (lf 12550758539) (lf 1035930177802911802) (lf 12550758539) (lf 12550758539)) (node (lf 14027399367) (lf 8855464070661142249516) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 9372081023002843512934) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 3473751) (lf 7231916400593078714404) (lf 43433863667727)) (node (lf 7583703087) (lf 1080981567373705302) (lf 7583703087) (lf 7583703087)) (node (lf 12322920481182758551566) (lf 9371783757939645825076) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584210991) (lf 124809335013468) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253401) (lf 95666437472286) (lf 8560226107782356140102) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 1035923578652311582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788998) (lf 1080989262411497526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 846758103201513484) (lf 7852564533) (lf 7852564533))) (node (node (lf 95119098552483) (lf 95666572001326) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819316910) (lf 1144037459110920222) (lf 12819316910) (lf 12819316910)) (node (lf 139653010866382) (lf 8412724216084984234060) (lf 139653010866382) (lf 139653010866382)) (node (lf 2089201) (lf 8117459183229922230286) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1106053) (lf 3506487) (lf 103365234393126) (lf 1106053)) (node (lf 103915728511141) (lf 1035940071326973957) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 1008901980485500974) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1022435872064864268) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957261) (lf 3391845) (lf 846777896827027504) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 1144037459715145824) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750412365) (lf 8855446060660679245876) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 1022421580158320678) (lf 16040714415) (lf 16040714415))) (node (node (lf 14564139161) (lf 125353251864606) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957843482) (lf 113254932594718) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076770979996205891734) (lf 9371864826031473524794) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 1044923083876270092) (lf 2023655) (lf 2023655))) (node (node (lf 56628003266595) (lf 918833289090400308) (lf 56628003266595) (lf 56628003266595)) (node (lf 14161584323) (lf 9297942734051098345516) (lf 14161584323) (lf 14161584323)) (node (lf 15101206689) (lf 8412724217184495861838) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 990879888884596756) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 8560172037099036901396) (lf 548883)) (node (lf 3825541157) (lf 113258623778870) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 8412553061706957799468) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 1080990361923141716) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033287691) (lf 3260741) (lf 118759873577048) (lf 5033287691)) (node (lf 26941189316623) (lf 1135020364721520718) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 8486430111093989425198) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 1022431474555158548) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3506545) (lf 8560145035292481929272) (lf 10403111059)) (node (lf 11363716797751741530132) (lf 1144046255204073477) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8855378520966094717072) (lf 963882476215304246) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 1022431476971077688) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636696870927) (lf 927836090164428844) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916332548268) (lf 112155823800350) (lf 103916332548268) (lf 103916332548268)) (node (lf 1728667) (lf 9371954898024021098554) (lf 1728667) (lf 1728667)) (node (lf 1108019664322756792) (lf 7305586271203111387150) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1044923084547358742) (lf 1597603)) (node (lf 3154485291) (lf 138547525812278) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 8265105209906579554348) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 8855473106447699329120) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552835723) (lf 3178833) (lf 1044943975939375174) (lf 112711552835723)) (node (lf 105015105872015) (lf 131948912214023) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 9298239972726016966702) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177901) (lf 1022421579353014298) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 3506557) (lf 990910677894529112) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 1080958476085461022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51133264076821) (lf 138546787287094) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023651) (lf 1022431477910601798) (lf 2023651) (lf 2023651))) (node (node (lf 12013838499) (lf 1135001673023848492) (lf 12013838499) (lf 12013838499)) (node (lf 8523341855) (lf 131948912214046) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1008918473160163404) (lf 16980353229) (lf 16980353229)) (node (lf 1720444884832141422) (lf 7305658328797149446158) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1237127) (lf 3506479) (lf 972865490777735194) (lf 1237127)) (node (lf 11068262641749675245580) (lf 1135009369739460666) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564270277) (lf 9371981911925203976236) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960348811304) (lf 1022398488668962828) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 96216999387275) (lf 3211609) (lf 7231952429390097743908) (lf 96216999387275)) (node (lf 7583703081) (lf 1144031962157006934) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 8265060178308352278580) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 1022418281489170468) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 3624124421) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 98959670804510) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1135033558256894006) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 846761401736445964) (lf 2007221) (lf 2007221))) (node (node (lf 99517413531813) (lf 1035923578652311557) (lf 99517413531813) (lf 99517413531813)) (node (lf 17047216302) (lf 1135033558256893982) (lf 17047216302) (lf 17047216302)) (node (lf 1585320401323098192) (lf 9298185946023162839116) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 2072801) (lf 7010438369321756573716) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1646727) (lf 3326265) (lf 103365905481776) (lf 1646727)) (node (lf 130304007577741) (lf 1135019265209892940) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 1144009971319881774) (lf 1663171) (lf 1663171)) (node (lf 893003) (lf 124805308334094) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3457383) (lf 855787295105073200) (lf 11879456911)) (node (lf 1466419) (lf 1135032459349426276) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 8855473082258443518004) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 1022435873809694758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2080595979) (lf 131950321729566) (lf 2080595979) (lf 2080595979)) (node (lf 103916399648939) (lf 125351036895262) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 8486430117691059191866) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 7674593209172499939340) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811120682653817520134) (lf 98964972666932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9371954909019137376334) (lf 15101305041) (lf 15101305041)) (node (lf 3293449) (lf 846766899831537684) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 720660612841160726) (lf 1204357)) (node (lf 7046897705) (lf 9060384822) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 8265060173910305767468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644037) (lf 1144052852273938516) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13624254603) (lf 3227975) (lf 891817190561988670) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 117653516222469) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793849541) (lf 1026916379263664174) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389533805) (lf 124805308399638) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3424627) (lf 8560172056890246201400) (lf 14161240211)) (node (lf 101716973740181) (lf 1144052852743716988) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 1135019264605519926) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 124809066807384) (lf 958515) (lf 958515))) (node (node (lf 1288063580368977934) (lf 94563637493767) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1135011022429913260) (lf 1135019264605519902) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555767885) (lf 9371981919621785370682) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 792721504877281294) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3227943) (lf 855787293360242710) (lf 303109)) (node (lf 11745468587) (lf 927843786880041018) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 9298122878036193493036) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 9372026976508780085344) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3342673) (lf 990910676015480920) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 138547525812308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 98961684086836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 124806382223408) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447049751) (lf 3408255) (lf 8117459212916736180292) (lf 47832447049751)) (node (lf 31339772796967) (lf 95661135872030) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 1080981565829988406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859763) (lf 1022438076188426328) (lf 1859763) (lf 1859763))) (node (node (lf 8338730055520019054755) (lf 810743599498428462) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576082975) (lf 1026938369496236062) (lf 34638576082975) (lf 34638576082975)) (node (lf 2089185) (lf 1135019264605585484) (lf 2089185) (lf 2089185)) (node (lf 14093884496544902529086) (lf 7010555459613533536270) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 139269) (lf 3326257) (lf 855787293628678170) (lf 139269)) (node (lf 11068532857727317475340) (lf 927853682484691020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638143177) (lf 810743596075876398) (lf 15638143177) (lf 15638143177)) (node (lf 16175145191) (lf 1022407284762116108) (lf 16175145191) (lf 16175145191))) (node (node (lf 7600842263877932630150) (lf 3318163) (lf 846773498109362214) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 1035951068523839584) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448463) (lf 9298086853637220974644) (lf 14027448463) (lf 14027448463)) (node (lf 17114734831) (lf 1022425978070679588) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 102263641554974) (lf 10805780631) (lf 10805780631)) (node (lf 3825639449) (lf 98961684070430) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 1144052852273938486) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 828750301762093068) (lf 2023543) (lf 2023543))) (node (node (lf 6641602578041397330052) (lf 1080959577141149742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926021652528) (lf 1144052852273938462) (lf 175926021652528) (lf 175926021652528)) (node (lf 1585320401323098192) (lf 9372081008709192351820) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195139) (lf 792721505279934484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646725) (lf 3473723) (lf 990888685782925360) (lf 1646725)) (node (lf 130304812884109) (lf 113255335444485) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140427) (lf 7896044228741662457902) (lf 51132727140427) (lf 51132727140427)) (node (lf 811051) (lf 1022421578547707918) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3228009) (lf 972880885416919088) (lf 14026940557)) (node (lf 12550840499) (lf 1080990361923141637) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461164236816) (lf 9372080995515052818484) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194345) (lf 124807187660848) (lf 16175194345) (lf 16175194345))) (node (node (lf 102264984453258) (lf 138547391594526) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 139646432886814) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691792317210304249880) (lf 1026922976333430842) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798361) (lf 7674674273965792755724) (lf 16577798361) (lf 16577798361))) (node (node (lf 127005338427555) (lf 1026919680013271092) (lf 127005338427555) (lf 127005338427555)) (node (lf 97926090784102505085681668) (lf 837764092583657516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709622460577) (lf 9372026966613175435342) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162383) (lf 7010555462912068419604) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 828750302433181718) (lf 1204359)) (node (lf 15637749927) (lf 125353251864630) (lf 15637749927) (lf 15637749927)) (node (lf 118211393167559) (lf 8412643133699505373228) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074085041039229092) (lf 8855473100950141190230) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476885643) (lf 3375437) (lf 1044939577892864062) (lf 11476885643)) (node (lf 105015240155303) (lf 123154362794068) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306155323589) (lf 8855401021365870575662) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 1022421579084578838) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801155093) (lf 3449251) (lf 882809993186279486) (lf 46732801155093)) (node (lf 103916265447573) (lf 94561624227870) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1008919572671742006) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 1022431477373730878) (lf 811091) (lf 811091))) (node (node (lf 15033704600) (lf 1026915281966759980) (lf 15033704600) (lf 15033704600)) (node (lf 4228341807) (lf 1008919572671741982) (lf 4228341807) (lf 4228341807)) (node (lf 6510321741) (lf 927853679062138956) (lf 6510321741) (lf 6510321741)) (node (lf 1711436586065690716) (lf 882793497424855054) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1351813) (lf 3375405) (lf 747685509408800794) (lf 1351813)) (node (lf 11745452195) (lf 1008908580038639674) (lf 11745452195) (lf 11745452195)) (node (lf 5973352521) (lf 8855446056262632734764) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 9372026978707803340900) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 25840603766799) (lf 3490133) (lf 7674593222366639472676) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 139647037456468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139599) (lf 1144013269854765108) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 124807724400708) (lf 1957999) (lf 1957999))) (node (node (lf 83573018345606) (lf 3539327) (lf 8560262135479863541828) (lf 83573018345606)) (node (lf 30239992635415) (lf 95663149137950) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 1035951066443415606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566565) (lf 720654015100207116) (lf 8389566565) (lf 8389566565))) (node (node (lf 88253503491431971867082756) (lf 918829990555516974) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1026943867054456862) (lf 69823216672815) (lf 69823216672815)) (node (lf 1761487) (lf 8486466156383682871372) (lf 1761487) (lf 1761487)) (node (lf 17114783935) (lf 855787292823371790) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335897) (lf 3522869) (lf 828752502127525924) (lf 335897)) (node (lf 97318390292621) (lf 963882479503720524) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996995) (lf 837765192095285294) (lf 5167996995) (lf 5167996995)) (node (lf 15638241481) (lf 1022421578413490188) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140973581) (lf 3473761) (lf 855787294433984550) (lf 1140973581)) (node (lf 132503030833321) (lf 1080987063388209159) (lf 132503030833321) (lf 132503030833321)) (node (lf 13893165199) (lf 1144013269855010868) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 1044959919126413348) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 9060384798) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 1135006070465789982) (lf 101716906541208) (lf 101716906541208)) (node (lf 14430134423) (lf 8265060181606887161914) (lf 14430134423) (lf 14430134423)) (node (lf 7986798679) (lf 891800696545394700) (lf 7986798679) (lf 7986798679))) (node (node (lf 8412526040113757855876) (lf 1144009971924451374) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 21475295280) (lf 783720898799976492) (lf 21475295280) (lf 21475295280)) (node (lf 15101272273) (lf 1144027563506171982) (lf 15101272273) (lf 15101272273)) (node (lf 3449251) (lf 882793497827508244) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384601) (lf 3375425) (lf 936849888300892216) (lf 1384601)) (node (lf 8707709976289488486540) (lf 1008919575154917454) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 9371783754641110941742) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1022401787740766228) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 3391851) (lf 7969849220534656024624) (lf 1204243)) (node (lf 12550824083) (lf 1135033558256893957) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 1008908577555300406) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177961) (lf 936845486160740400) (lf 16175177961) (lf 16175177961))) (node (node (lf 6241296397) (lf 783720902088310828) (lf 6241296397) (lf 6241296397)) (node (lf 855787295844221082) (lf 963872580610506782) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008925627905540248) (lf 8265105217603160948794) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007257) (lf 8117423153333391573004) (lf 2007257) (lf 2007257))) (node (node (lf 1035923583082487942) (lf 1080962875541815348) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713432342723) (lf 963864884029079596) (lf 112713432342723) (lf 112713432342723)) (node (lf 843875) (lf 1135024762163740756) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 8117396136133673811988) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286731) (lf 3162391) (lf 990895282047385620) (lf 286731)) (node (lf 3825541159) (lf 102263507337270) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 1144008871808253996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 1144037459110920276) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3547567) (lf 107764757299268) (lf 1006739467)) (node (lf 34637904994347) (lf 1080977169192976462) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939109294114947140) (lf 927837186387722286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 124807187431444) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 3441009) (lf 8117459201921619902512) (lf 10403094675)) (node (lf 31339638464533) (lf 1135039056419192944) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579089) (lf 1144016568389681206) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145137) (lf 124807187726392) (lf 16175145137) (lf 16175145137))) (node (node (lf 156136825323532) (lf 837764097616855084) (lf 156136825323532) (lf 156136825323532)) (node (lf 139100906021045) (lf 1135009369000722462) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832787611) (lf 8486511182484352008250) (lf 14832787611) (lf 14832787611)) (node (lf 1908921) (lf 6124994650483552600078) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1597579) (lf 3195173) (lf 936836693490270230) (lf 1597579)) (node (lf 15637815465) (lf 131950455947318) (lf 15637815465) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1035922479140995116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 8486529217773582450784) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5167521805) (lf 3440975) (lf 936857584882286662) (lf 5167521805)) (node (lf 105015105904807) (lf 126452897726548) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 9371954891426951331886) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177957) (lf 1022408385213284378) (lf 16175177957) (lf 16175177957))) (node (node (lf 83572884127876) (lf 3416479) (lf 1044939579771912254) (lf 83572884127876)) (node (lf 134702322458773) (lf 963864884028997662) (lf 134702322458773) (lf 134702322458773)) (node (lf 46734814781461) (lf 125351037141046) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 1022435875822960708) (lf 2007267) (lf 2007267))) (node (node (lf 3422871587) (lf 1080958477495304236) (lf 3422871587) (lf 3422871587)) (node (lf 8523341879) (lf 123151745450014) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9298086866831360507980) (lf 8389369933) (lf 8389369933)) (node (lf 16980353213) (lf 1044923084010487822) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 319495) (lf 3359023) (lf 882793498230161434) (lf 319495)) (node (lf 6862972516324592599178) (lf 1080966174076698682) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270279) (lf 9298185928430976794668) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243941) (lf 9372081028500401651824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 7674638258362913259556) (lf 81604190059559036492267526)) (node (lf 3288703017) (lf 1135024762163740677) (lf 3288703017) (lf 3288703017)) (node (lf 12322920481182758518798) (lf 7600977391653600460852) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8523735143) (lf 127558583844968) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 95666571690014) (lf 8560262136579375169606) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 1080959575597105182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419557713788950) (lf 1135032458745249846) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852433461) (lf 7674512144379207122956) (lf 7852433461) (lf 7852433461))) (node (node (lf 99517413499043) (lf 1008901982968873006) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796044462) (lf 1135032458745249822) (lf 139650796044462) (lf 139650796044462)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 2089185) (lf 8117504219226196017166) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1187975) (lf 3522871) (lf 855775199403425830) (lf 1187975)) (node (lf 97318390243469) (lf 1035940073541779532) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 1026916379263418414) (lf 13893198019) (lf 13893198019)) (node (lf 909421) (lf 1022438071088152588) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3424613) (lf 7010591507102250238000) (lf 5436219409)) (node (lf 1080961229026328720) (lf 1035953265466703877) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843434573) (lf 9298167918430513791028) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1022424878693253158) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 125353386082334) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 5637586974) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777753) (lf 927843783457488954) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 6493992581253686394892) (lf 2023639) (lf 2023639))) (node (node (lf 56628540203047) (lf 927840488210939956) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 9371729710346070769708) (lf 13624729795) (lf 13624729795)) (node (lf 1843361) (lf 8486511193479468286030) (lf 1843361) (lf 1843361)) (node (lf 3211529) (lf 1044923084413141012) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 8117504222524730900500) (lf 548899)) (node (lf 7046766629) (lf 113258757996598) (lf 7046766629) (lf 7046766629)) (node (lf 56630687899719) (lf 9371783753541599313964) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 1144040757645852756) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3342661) (lf 120958896832604) (lf 9597722763)) (node (lf 34637904994319) (lf 1135020364855738446) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 9298086850338686091310) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986468854513834) (lf 1022435872601735188) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12013723795) (lf 3539313) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1144046255673950320) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855446076609906966672) (lf 1008918473160097846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974965) (lf 1044959920468590648) (lf 974965) (lf 974965))) (node (node (lf 34636696838159) (lf 927836090298646572) (lf 34636696838159) (lf 34636696838159)) (node (lf 1135011022429913260) (lf 963882476215304222) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1663131) (lf 9371972912422530613306) (lf 1663131) (lf 1663131)) (node (lf 1024123) (lf 8117243010447808053262) (lf 1024123) (lf 1024123)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 7305658333195195957270) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 139646903238710) (lf 3020251171) (lf 3020251171)) (node (lf 4899528773) (lf 8412679162496524402732) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 9298194964217533874272) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 3244369) (lf 972891879459455056) (lf 112711552868493)) (node (lf 131404458746023) (lf 131950455947348) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 9372026949020989390894) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 1044959918455324698) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 3539325) (lf 8117504245614475083838) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1135001672419213342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 139646433132598) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1022435876628267088) (lf 2023635) (lf 2023635))) (node (node (lf 11476983971) (lf 1144008872278605868) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 138546787287070) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553499295948) (lf 1026932871938080844) (lf 138553499295948) (lf 138553499295948)) (node (lf 14093884496544902529086) (lf 7674593210272011567118) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1368199) (lf 3522863) (lf 990879889287249946) (lf 1368199)) (node (lf 11068532859376786292772) (lf 1144016568860000314) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15638012101) (lf 9298239971626505338924) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960214593576) (lf 1022399588180606988) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113811198713999) (lf 3277145) (lf 855787294299766820) (lf 113811198713999)) (node (lf 7583703057) (lf 1026943869269082208) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 8855355988668131672116) (lf 14027448519) (lf 14027448519)) (node (lf 8523735087) (lf 124807187562532) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 8925921310) (lf 5972893717) (lf 5972893717)) (node (lf 3825655849) (lf 837768490630152222) (lf 3825655849) (lf 3825655849)) (node (lf 14564384967) (lf 1144040757645852726) (lf 14564384967) (lf 14564384967)) (node (lf 16980549861) (lf 738678309214519308) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692598437) (lf 1035923580733145134) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044462) (lf 1144040757645852702) (lf 139650796044462) (lf 139650796044462)) (node (lf 193520556802136) (lf 8855473095452583051340) (lf 193520556802136) (lf 193520556802136)) (node (lf 1974497) (lf 720660612706942996) (lf 1974497) (lf 1974497)))) (node (node (node (lf 1187973) (lf 3359035) (lf 855780696961564720) (lf 1187973)) (node (lf 103915460010125) (lf 1135019265344110668) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 7527109347266800336942) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 1022408384407977998) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3506535) (lf 882808892869345328) (lf 14026940559)) (node (lf 3691421747) (lf 1144039658604183652) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 9371981916323250487348) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510795824) (lf 1044959919260631078) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959676955) (lf 131948911771655) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648923) (lf 126450682740766) (lf 103916399648923) (lf 103916399648923)) (node (lf 103971162662587912732344344) (lf 8855364999165921312826) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023657) (lf 846773496364531724) (lf 2023657) (lf 2023657))) (node (node (lf 88859811120685952419553286) (lf 98965106884660) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 46734412128323) (lf 8412526040109193527340) (lf 46734412128323) (lf 46734412128323)) (node (lf 123709890896033) (lf 8855473096552094679118) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326217) (lf 7231862348601457147924) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 738678309885607958) (lf 1335429)) (node (lf 11342766245) (lf 117656670355510) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 927836086876094508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 8855446079352376918102) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3260743) (lf 936853186835775550) (lf 10403045515)) (node (lf 91277957943849737030778894) (lf 117656670355540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 1135002771931168814) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1022413882503069718) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3506547) (lf 8117504242315940200504) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 1144052852877934716) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 1144026463994478646) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 127558584074344) (lf 974947) (lf 974947))) (node (node (lf 10551816850382935736334) (lf 963864887183458348) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 138551150149804) (lf 1144026463994478622) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057749) (lf 9298239979323086733370) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675347548) (lf 828750301896310798) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 565253) (lf 3260711) (lf 8560181045397803286550) (lf 565253)) (node (lf 11611234467) (lf 102263507550266) (lf 11611234467) (lf 11611234467)) (node (lf 5436416069) (lf 9371909854331165917228) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 9372081019704308629600) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3375445) (lf 1044953871544025176) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 139646433132549) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 1008905279020384308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 124806919094328) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 7969930296323065118788) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 837765192095219742) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762089264516544363790356) (lf 1135024762163740726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691))) (node (node (lf 1351717) (lf 95666437537838) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1080981565829988382) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101255887) (lf 1144026463994544204) (lf 15101255887) (lf 15101255887)) (node (lf 2089207) (lf 7674638246268285353998) (lf 2089207) (lf 2089207)))) (node (node (node (lf 204817) (lf 3375413) (lf 990895282450038810) (lf 204817)) (node (lf 11068532859376786243596) (lf 112155823800325) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8560262142083443769540) (lf 8264952088618760306734) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1022408384273760268) (lf 15638257865) (lf 15638257865))) (node (node (lf 927837190414786694) (lf 3375457) (lf 8117360117232259432486) (lf 927837190414786694)) (node (lf 132503030849709) (lf 1035951068658057312) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893198023) (lf 1008905279020630068) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1022431475628900388) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393367) (lf 112159246352414) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 963869282075574302) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 7600977394952135344186) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800679) (lf 103364831576076) (lf 8523800679) (lf 8523800679))) (node (node (lf 8412490009117514285188) (lf 1135002772535476270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 21475344440) (lf 6641611587432091074604) (lf 21475344440) (lf 21475344440)) (node (lf 15101305049) (lf 1008919572671791182) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 828750302298963988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253521) (lf 3506491) (lf 1044931881311469616) (lf 1253521)) (node (lf 6936768500368374268044) (lf 113258623828046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 8264979110216524578862) (lf 44535388921869) (lf 44535388921869)) (node (lf 614443) (lf 936826794463068174) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3309929) (lf 990895283926433840) (lf 11879587985)) (node (lf 12148170915) (lf 1080990363332509798) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 918836583665713206) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194321) (lf 1022421580829409328) (lf 16175194321) (lf 16175194321))) (node (node (lf 1812111373) (lf 138547525812254) (lf 1812111373) (lf 1812111373)) (node (lf 105015911211163) (lf 918836583665713182) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272279) (lf 1035930175722389562) (lf 15101272279) (lf 15101272279)) (node (lf 16577798329) (lf 855787292689154060) (lf 16577798329) (lf 16577798329))) (node (node (lf 783718705347707014) (lf 1035926877187244037) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926681079912863791333380) (lf 918828887084285996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272225) (lf 9372081009808703979598) (lf 15101272225) (lf 15101272225)) (node (lf 3244303) (lf 7674638249566820237332) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 103364831658006) (lf 1335431)) (node (lf 11879653541) (lf 126450682740741) (lf 11879653541) (lf 11879653541)) (node (lf 127007486173379) (lf 9371873825534146887724) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 9371981935014948159574) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624369291) (lf 3440973) (lf 936856485370658884) (lf 13624369291)) (node (lf 97318524477583) (lf 125351037140997) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 9298122879135705120814) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1022425977131155478) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704687637) (lf 3187075) (lf 891817192441036862) (lf 5704687637)) (node (lf 101716973625493) (lf 837764092583575582) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 1026933971449659446) (lf 1728707) (lf 1728707)) (node (lf 811059) (lf 1022438074443595838) (lf 811059) (lf 811059))) (node (node (lf 15033704592) (lf 1026915282100977708) (lf 15033704592) (lf 15033704592)) (node (lf 4228341791) (lf 1080977167783411742) (lf 4228341791) (lf 4228341791)) (node (lf 8389402717) (lf 7896134317226884448332) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 891800696679612430) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1613957) (lf 3391789) (lf 792721505682587674) (lf 1613957)) (node (lf 12550791339) (lf 1008908580172857402) (lf 12550791339) (lf 12550791339)) (node (lf 7047094345) (lf 9298167914032467279916) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 9372081021903331885156) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 43432789811215) (lf 3359063) (lf 8560036937906308562980) (lf 43432789811215)) (node (lf 1450033) (lf 1008923973335646294) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 7527109350565335220276) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 124807858618438) (lf 7584211047) (lf 7584211047))) (node (node (lf 963853893275631750) (lf 139647037456389) (lf 8560280149878373056580) (lf 963853893275631750)) (node (lf 34638307581975) (lf 963865983540641822) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726248130400518164) (lf 1080987063388209206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 7674485122781442850828) (lf 8389566549) (lf 8389566549))) (node (node (lf 88255274378863047984037892) (lf 927837189676056622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 1035951066443415582) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089175) (lf 8855401037858544992332) (lf 2089175) (lf 2089175)) (node (lf 17114718399) (lf 8117423154432903200782) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 598041) (lf 3408183) (lf 103365100175396) (lf 598041)) (node (lf 103915460059301) (lf 1008918475643289676) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 918829986595913774) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1022424876948422668) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 3490145) (lf 8117423167627042734118) (lf 3288473615)) (node (lf 132503030833297) (lf 1080987064931844192) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040714383) (lf 8265105214304626065460) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 1022413883576811558) (lf 16040911023) (lf 16040911023))) (node (node (lf 14563877013) (lf 117656804573214) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 1144013269854748702) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 8412634134196832010298) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 936836692819181580) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 98964972421172) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 7895990184446622285868) (lf 4765294659) (lf 4765294659)) (node (lf 1843417) (lf 8265105228598277226574) (lf 1843417) (lf 1843417)) (node (lf 3514795) (lf 891800697082265620) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 3408193) (lf 972878685319921720) (lf 1646745)) (node (lf 8707709974640019669132) (lf 1008919575289135182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 918829987132964910) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941707) (lf 124805308383252) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3457387) (lf 8117423173124600873008) (lf 1543675923)) (node (lf 837768498751226002) (lf 1135033558861054054) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573265) (lf 1026922976333217846) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175177937) (lf 1022431476434206768) (lf 16175177937) (lf 16175177937))) (node (node (lf 156132396138508) (lf 783720902222528556) (lf 156132396138508) (lf 156132396138508)) (node (lf 855787295844155546) (lf 1008908577555300382) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810643) (lf 8486466146488078221370) (lf 1810643) (lf 1810643)) (node (lf 2007225) (lf 8117450174931155845132) (lf 2007225) (lf 2007225))) (node (node (lf 1035923583015338118) (lf 1080962875676033076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 1008900880973873196) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 1026943867054456916) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 8560117993903508357140) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p38355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc2c8527f826a0d1a93ec4130c5149ee32386eca4f31e9c2c852778b3a1a940548bcaa4eb1b3c3d9527389f21382938c44f010548c60cf838122aa0bec918526f8fd6018a0cfc68d048609140cf486b91aa21aa3f1c7e3107923fe36087ac8cf323fc33c526d8d5a49ae2349242a4d304d40628194a4cf1e3c3ac87b0a4cb147c01747db8fb62492931c4e70ddd498611f868e88d711ac461525f90fa0f6292ec34907b91ece3c887b2a4b709140b98380a4b301ec03f819aa4af1b343d952558f1e1a8c160879d24a70f64928c925124e21fa927c6d723a1237e3ad87b08fbf1f7c46f524d821a050a925c6c124931d6c3d652398ad2151a173c6a324721eb2171c2e700f20b8a923c6a10f2d491636787910eb60ef43d752438dae1a3a235c91d126d119e2358467005d1e5e3c887972483213c91fc7910eae1b1c3d7462d8bfa18b291ec6010dba10843b68642a477117c9095239909e1e7291bc21d042e187291ac6010c0a07e247dc7e311f619e2918c2fd08de48c2919c09f02e248c6236802e88cb1194230802ea45f0e2435b8278a45b0bf4017522b853a0ba2914c2cb0dd9489e323862aa44b481449b52238c0618140175221872e0e0290fc7590f59487649588a19216228290dc69909ce116c054848aa4331bb490bc925124e241290ad15b1205211e34c92030dda211c4998902a4271ae48e852118d82483e3c887aea41b0b2c377520b8bfe1d3c357861ca41308fc15c52078bfe1acc8e8484fa3ee24c23f0c7e1109d47d63c8822d23e921264249205923a23aa901c22d05860a4a47ec8fd0cf14806209862ca3ff03cc17451f587560b043da91f5052547f61798360a3f7145c2a247ad8f221eb28fcc233058a0a4a8fbc9331245212e485884aa3eb212c4858938a3e707dc36f81faa3e3013c0fb86df11211fae48087eaa3df0f842124333807a085c0d481d886530ca43958332a3db03dc0d140b1807209a405851eb8216042439c51e985ea0dea8f3c6d9017202c4355809504821a3a8f2c03b0e9a04b2857c54b0aa21ce2854d1df215210c485751e3a3c641ac10a9076a3c708441099082a3c3478485b843f215d4786220843d2165477e219843d214d477601d815d010546f631a8449237918de30086370d1d476e3a9832ca3b306a40eb51d78e9a0cb21f3c05107ce117c21151d5a12a10d484e50a5a3aa429421b90b289af135c1f38422a3ab10fc21d909ea2a345448e98429084e133c1f084aea3a7110c22284aea2a3135c8a851d184721a3a8e7c45f0d1d4166104820f20b146f602791bca39b084c107905a824b041c09251cb82ea0ddc8e4c58f0d1d471e083815d024947168d080b3238708d435c91c188c61a3a8dfc07b00f2019c8dec1fb005a109a2afc55f0ab61ce28ddc161033146e63828512a36f01442248082a36b194c0ec51b384d20baa8d8c6010ed21ce28d7c3210e9607628d6c26f234146ae1ae91a98e9a0cc28d3c107063e04928d2d1a10166468e35c8278a34300e405848279242209a448c2171121467e0b081a09123013c0d481fa90e3247c448481d90e2249c40e519d876a466e06281928fbb06ec3ee51998f221d6c1df87b4a32f114c04151958cd21e7c488c9230fc621bc48883610cea1c8a334c6690cde1c8c1b08915123a21ca8c7c1050255227e3c883b9231e33b23eec5a307e61d0c05485fb0c22239c3ee8841113e45cc33b848ca32701dc2be5191926621ba8c7d1770f5d143e57c85ca8a13142403d850e9797139422d848a8faf1f5c5e5518d8b3a462e27285d0a3130b041ec51738d4a45ca8c3c791076e1b3c11987b322ee0d928b6c5fb0e8a1a7c8b6518586960f5a8c1c2f5066146062b485caa2e317fc30d4def8d021ea26e7c4630b21352e35a84630f521ca42c84ced8f220ee40b7823106c9312e49e83d9110b1f8444247d79c86312c6f78e410fae373a57cd15b11ad1f5e62585c7033a1f5c6c8816f0b06410a3ebcc4b1c8637bc72083ad0b261d248b889310fc621f446b85d10b9e10f48428eb915ea2be41eb83d902a2084407380630fda1f5c47b864d21221dbc1e6823f1a960d2c67682f50e72161c1c04dcf8e92171c3d486b51b9e06748bfc59d211d45f609a8190a2cb1e7433783609c1b0ffc0174def8f22459470689230fc624c46f74e0d8f22167c3cd873f1c1938763a086a30f31312e72191651c861e4470e8d9122fa1f8c43e892322fe39042cf879b0f3a1d043518ced070a312a8bfc38719da0f5c1a58d4aa2fb24c48b88e429c3b38748bc8e40a2f71e448bd516b8f2245ac3f1892322ce21c43ed893522f71ec43d9870f0cce1e628b3c3630e2a459a8bcc79102de167c8b587e312461e6c38787150f620d8c8bbc93522eb249c438516b8f2221bc49883630e361ec270ec79122d621c43ed8e1ca2e702a412a51718f2237ba8b7c2f106c145b60dd8610a2d705bc1b2836304620bc4625838b19d945a627285caa2cf0d943378798a2cb0efc6a548fd924e23f28b1c2fb03f545861f084430e96101a8afc2c10d9e0eac1ea87af22bb21f48adc93312614566351879ca2af02a47ab51558b221cdc1c04e1d8f2224d46f7c7b10f661d643668e1d0b7a37ba8a9c5950a69067e2c8851f0a4200ba0cec19d00ee067a8a8c3e70855453e22d84130981453603b807d05d5) (ReplayFast.packedGroup 6 0x20fe493883e902b249c40a48e1924e239245fc933117d206e499881a911b24044464837920220da415c90110551fe648087f89163240445848979202225a44ac91b11e920d648d88349017246c405480192362002443c91b1129219e443886690bb221c42e4845910e2112411c887104520664438818918f238446348bd91c222f2451c8e1114520864708820902f238440b4679921619e2473c90b1211216e48e885a9173247445c488f923a239a43dc87b111d235643d88f891a721ec46948b590f622d244dc87b1135222e46a88f690a72354429483991aa20e2416c8d510591f5649087d49063248444547d3923e1f4a3f7c91f10611c8e48c87228fdb245c39140638fde018a3f3c7ed00c51f963f380628fb31f9403140118fb200423eac7d5002121e643c8887127a483a913c6bf0bfa489a92bc79124ad0d863c9836086c71e4c1b1479f8f1e1e7a3cec78f0f39183e2fd860e8c2317ec30847dd8d4a1f72994c04b26514b1602692c4a507012c94153038d564c0a953c051254d4ab611a92aca3e3085c8f851f3809e47ca058c0f3016148de2ff9236a3df01448f7522f847248ba926c04d2499487e366921e89af014426b51d9842e47628e3c03b238d46f610e91bc824b00ec092533d812246b20fbc04f03ed07e602781f883f7013c0fd41ff809e07fa213c051084d10ae028842a884b0144212442380a2108a214c051085107f602781fc83af00f40eb5163809e458a6a5c5ad1a9502de01c80b6816700e405941b58c0a06d2095c03b0255049e01d812681ab012c06a40d980960362321c6010c85463e01d918e827f013409f4143809a050a0a0c04d0281035e02580d681a3012c06840d38096034a05ac039016902e601c80b8825300ec094413d809a04f2096c03b025918762ff861c8c4317fc31046418c02190231fc6010c7d18f6300863c8c77180431d41d5807a07520eec03d03b9076601e81d883b700f40ed4405807e1012201c03f0805102601f8408880f00fc203440b807e102a70ec78f1c39187e2ff861e8c4717fc31144cd8096133230dc6a70c354b7635692dca46b013c91a5161807e458299dc3c10f694ce623484e08fa71f4c00853378bc215f299ac0d10132313e04d868e97cb313c16282cb17c9313e65682c1189d4cce213860307d21ce2998cf491f9605dc80a40a18e72045c050532f8d16091412187390a37146c28e802e81431a2c34480a124454cb686a90e5067640c2995c6c70c55133607784cd2653026c06953278096013c15b53258d3e06ec12752998ece1b5c300865525311ed636587570f694c8e302868b03b209ea990c45b09ca131298fd0a30c16418a98ec16303453f7e7f08f81097e3f7a98dcf591fb605f484d5023a12a3e6c25f90969f3b3e748118189208d4c66827902b03123e92988c5fd0d961d7c98853178b4a284a98ac69b26271cf4987c23325170edc9874925a5162492988c1e70c554c3e36791f78f1e47da437ca330b4228da3f1c7e310dd4c3639e869b0f331e3c3cc52d38c024b4a985c3a70742281a984c3a7075a253a983c3ad2481210e4858842a60b0e9c4c25303807200fc28284b8a60339fc72992ff82ee3a8a97ec5e103414bee01d803d0e9a460a97cd03f1faa05dc7a952f7a2ba0f5a97ac23325251e6e3c7879aa2df08cc8b752f3a03a3e5c0c49040a5a719543b292d2a52f096c34751f78f3247dc94b52efa5de449a454c90b11514bc61d583a113714bbe305911ca5db3d5c0bb9042a5d700ec01c803f1fba3d6c0bb9046a5d324bc44283d4a4831e3c9208798a5cf153439c52e583be0ad2420c1bb10814b8e17f8738a5c30bd41768a4b0f2608cc1d7836087a74a241e952df84624a4a96ec039007a0b5c11a827a90831d142fd869f058208b4307824f11ce247442048eb858223aa1a0c2ef06960d0296dc84b10e94b660dd8ecea5af080c77752c7a58e018a96ac29b05420e0a7f6c03b007a047c1cb8feca5a71b4c31e5289a32221f2475c22d0525186e2ff861a914f23ac48e88a68c371d2c32d861a926324c4499928891d3242c47452d18d8e18a23f4c91b0fd2018a279c4f3256b4ad403152b980c64ae40de52cf8e7a1a6c2fd832f036e183c3cc92cd91ce247449452cb853a07e2403c91f100d4b060b092c09227249c489872294f712fc2a18a7a8fff24843ff52c9887215d2963c7f10fcd4b160ac813c90c324744304915923a24543914859924e21623fac91f0fe94b0e1d083a71a091fc649087f0a58303dc04152bf81f2020a95ecacf15a2020a95dc063037e4ae641387e6a56f45d442f47eb8aea018c3f588cea56b1fa448d88ae9053246c41452b395de2bcc04152b1a2ba0f52957c16501054ab616b92ab8db20ae2954c14902a2151a953c51907d2108a952d2810b221a3c290851f047608dc01752a38b3e1742950c7930766237a93fc76124fd230e48e88c291572384455529f81f6020a94ec88710f123b648588eca3fb1e4c1d991fca5371e4c17983b106c14a66210863aa52f24c443787af8f221ebc38d8360a52b464449152938f260e6c8fe52918e6a1a3a947d2230d1d4a3634c920ca517249c46c528991ae1742916c3c30dc61a3c2c7846f08da48b41c152018bfa4802943c3ad24cd4a163ab86c70f594a0e07680d2a45b0bec91652818d12)) (q (ReplayFast.packedGroup 6 0x1b7434753d78d9e483a70bce170b56160c2e085bf033a23041d287a70f760dfc9eb9045048a08fc81080d9287306247cd54378e8e50d61a582ef2847047c1864e178b6a385a92ac3a52845385e2df85c10afe16042c18593033a1edc3dc87bb11820e94a1a8e331c2e495409a823920420e0c17e8142a86b067446083a5286a495471081350ec222fc70854359d76230411c92130706142417e9097028650d409a9020a4ab23041d28ebb24aa04d481093d702860e5c17e9436a4ab30cc92a9085193a0e5c11f82f5070550de3a68738a86b378c91cc4e51b7d22fe2b488bf247150ce34e9402a8630bc41b1542f874a2302a16c07705d150ae11f8382a853384c9c38cf2a84704d43b09422a84f0eb4a0f48bf8b9e22fc46b542587524952a11c34b05de0d0aa10c3a9045a4f62a0fc93b125a1ecc3d886670e1e1e7aa0ecd6f09ca3582a0dc077024d5066a0988c0a82f04641a4832c88431b743b684210c7550560dd87450c1d504e1df88dea8230f043d8540f878249d2a06c73f0f35502e11a827ca81308d415c5407846a1a3aa02c69b0d463112a01c3f30c2150060e98330a7ff333c2728cd2a7fb0dbc39c53fb83ce49fa233c4670d1d4d3e3a9934ea7f31e7c9fbc84f0f614fd63a58cbaa7e71d049a653f1811e00ba9f7c7410f3d4fb63669198a7d704d42098548a7d30bd41c053e783a618729f2c1e705254f8e9129310a7c317f43af8914a3eb1b448fa53df848a0dfa9eec6450c794f6e3a0879aa53708c494d53d9818a1b4414a53d782864934087837ca7ab0bcc93f5321818a1b4499053d3826a1d8491cc51724714f461798362a79f05640a053cd87760ec463c53cb81e212ca9e4c85d0e4507f610d81fca78f01f40cd53c58c8a1872947c17302e20ddc94753c380f606829e0c0770a254efe0b78362a77b0bd4196427184e21a3a9d8c155027934d63ff87e49a57074c690c6b30c45344e1c387a8918323042d88d350b6a354c2d98d21243e24d43ed87cd1aa234ac634c73f16e316943cd48c19a264ec45b88d3f1aa61c943a4874b0ef635446a28d2b0d3631a435e86c70d9a1f5c690863b0b7a103469a875911814eee1188364a7571b943474d139a7e344c2cc8d2a9a2734ac9d88d532756354469f8b71075a4ee469a819d1a254ee63ac8569276f1ec49dacaf90b9d344e6a98b71075a14642de8d2124ae24ec3ef85d109ca344c23185ad0d6a164484d87a927670dac1e453b1a7561f046a853ab8f2a4eac3e85179877245e29d7c23906f54eb617a8738a75734fc2df859f1a6a34fc69593a98e7e15a49bb879aa74f0e049d2c23f07994ad695a84f0a74724d49d0c7db0f3d4e7e34d873d0f3d4e7604c80d8a73708e48f453998126468265dc76519754e5e4969395902e06129c9c73f0eb215a49c45391875a495a9c7c3e508054e363518798a71745dc3d85389a712173a235c46b0a8d4e2646c88d70fb6456c3cf86670f5922ee1f9869d0e86145c29a88bb116e23a445f860d0a8a340e322840d0c7532ee329937c98d3165c39d872b0e9a1d2c65d8d450d361e7c491892d22b6205c3d9839907720f046818c69047e0e0c0b49387823e060a9bec63b0c8219ec36f923726fa07da9c2c84f0f314e0e0d681d4a703047c29e879f26ff22f4496537d835218729bdc3e108454b3e2cd933f09ca4b3c49652cba59624b29bcc799252a0d8a9bbc92d0fbe173a995c16f26554dd636d8769088e115431d40cd8482033415c537386ce0f229b8c3f510f6018a9b7d1a509c14db62cd936b8d421e72460c5690b2e1cfc28b85450f3e1f6c46044018d6210048b85369922624d29a2c6af26894d9e04b80d0a6cb055c09e536389c613029b0c3ad07ad4d7e8a6935d844a0d729adc15d02514d6611f837aa6af41242a1904ca6ab0bfc0128174a6a7025c06c5351a3d604a2916c69d24594d3e0e9832aa69b1a8c3cf534b87e6454e2b485170e86454a9a4c13b268f201c3ec53458e9e45c29a1c09725054d0604b80d2a67f166c99dc6a10f3d4cd62b385ce923b139448e532b84661e7c94a8364a64703bc06b52d181f2066a967c7df0b954b2e3ef92a2a303165c8c052c1843e077293ec2270cc949a6086813ca45b0fcc306520381da035a8fac22d0cf102f605e87d2a3cf0f8421347d38fa61f628e2c5690b9d46d63c792ce9fdb0c047f651b3874a49a28d7c23f24590b9e3c782e6a34f08848da51958f1e46528b2c78f22c946960259334a2df17fc99148478586211a8b3c03923cd457e01c91c48cd700e48d246698cd619a28acc78f22cd45463c8915ea29f1d7493e49338b3e423a493c6cf23e924860289150923f08848d7491d8d92453a48dc791267524662fe932a8f6b1e443da49178f2645ba485c5fd25a1242602792ca9203089496048f98f1e456247bc6c52405237e3c888de91eb05748d348e581e646ca1b2c79306c918362fd860c8c5317f431441bf806a06fa0e0c035038106f601a81bc87ef00dc1fb43f5806e0fd21fcc03707f102ae01880aa8277011409d4139808a04e209bc045026d04860198120818f010c06340cb8086032a064c043019107ae02381ea83db011c0f641e9808e07a21fdc03707f5070e01a81c283df011c0f744178092105a20cc0490831105602484148837012420d47b18f221ec2315c5fd0c55) (q (ReplayFast.packedGroup 6 0x342a5fc03101ca1f62a5ec6310aaa109aa5dc6810d1a12d20dcc1b907f152e63a986229023226c40854b78a5e0f7c1fa54b582320c1c297832f19b14aee2f8819c904b1f9c42982d0837f011c01a81a5257607ac3f788250fb2192c0df54b38946144aa58c0f50a2150b603e942c991304dc00581e8990f32242b48c86a95f19ec34284b4a95b1ae4a0354aba32252a643e83d6a57700d432486472575529e04080790a214f1e07b93c705d151ae34a946aa94b10d43f454a381020ba2a50d18524a2527e34a949d8e821e62a4dc3dd0dda52664738882a92f1adc3a887a8a92b124c252868ea927083401a8045029249baa42c14f01fe150c09d51d588c612d2248c4d101a908a61149099290a10b4248909d23aa10fc21d909721260f84201854f0afa13dc211549182261ce2a46c1ad03b10c9e111802923d60c9ca45c61703b1521e10b81f68fe31ac4317c74b0c3913ee0838126893b1e9c842449184521e1484c4229887a10cc84b9095045203bc7cd8491099e522a248c43d212e08a407a8f5901de3e6c07d906f00f210e48498433212a0f84220909d085a3aec2388491093a13ec21286250c5e18d434790670fe252440d290610c33186420347f18492092c83086190356075a114d487204210e48498433212a0f84028843d212e110484e9485085a3aec938821d044608a4113906720c241ec83781a506765234238849f092212747ac824b0fe23e6c26884250c5e1a3c04c80d28fe3016c030828d010e1fc40f4548d87c21014267948ca917110484e8439212610cc84a83e1085a101430c90610c0e10f484b8061084a5234312863501ea03ec8338f5920de0694146948aa90f10b421e90970866425421c909307c2521aa45c24b03d6522c0df549180b60184146808703d61fc605587f11065521e2678561084552162169485213210cc84a843d212e01dc220909d290e133ca41548f812202caa46c4250ca21432a43d485213210e48498433212a0f8421e909708824274030842d1d76100c20384f70c0e186430a8423084a4184312876d0c6a419c0d294871fb6054c0ae91eb204241ec19d81ed1066209c0e083010255521ea4290990872424c21e90970936426c24f817d1eb15216030842d02b205940af902120f63f6c2bd9485290e425c2188437087e4254849909d23ce107c31a862520ce0cec20386070c32418418381a5038207b4a45c7ef1049521ea428785290d522619d81a503d9521e26791d4a90b15ec2169487212e5214849843b085e427484a842900ee19542f98510a90b15eca43909700ee10b4a4285f30a1552162bd9487212e057ca425487885a10c421b909526f6424aa42c49b093e4c6aa41c7050a21032e04380caa903153c211547f8c2a101aa3ec08f01d2034a3d7d15b23221ebaa3dc87f10fa45d48ad87aea8f31e4ca3a94778cf221d449c87aea8eb1c5c38f9473a41e51c68bb8360a8df024c07a80b2a8db087c0ec546ba4321e7aa34c22103ad519e177946586960c2aa2dc73f0b2e1e6a938c03f24e151663ac87b0a56b4b34306471b8e360d8202ac4f90dae1aac3c3870d0f76015422f868f05320f328cec0df20e1440e04580c89fdf03847ca4e7b887a10dc8814e6f806600dc01a8fee80ab1e1c02a441d8d9e08cc8fb40558dce1b5c27c86ab083a1c342ff860308be5164a3284bb0c024674a2c84dd28b639ec11285ff0c0a11c407994191cde467c7638047088208243268895115e3b04278805700aa4ad2737cec91dd63bbc737820f087a519a459c88b11654ad695a80e11cd939ee2388f2f1dda3cdc104843f1cf6519e07084f1115e225432654658966110c203545988be138415090598f760f3220ec4f90d56117c36b841d09c21eec3c3870d05420f3220ec62509f21aac22f86d70dce10742a091e728b21f3c3c3861b0e1a1a3c22f86250a82479c25980f3233a08943018605084e506403f842d09ba06840a08ec31d823acc75e8ec720b23ac474a8e6d008e00dc305814b01c2518e3f394619116193aa2cc6ab09f2117c312841d0a82479c25986d728c251643c382990e19518607987870e19516635584f908be189420e854123ce12cc36b87870e1a0894a2c545f8d46517639f8798a7031d049c051e78886479aa2dc5d90b6e2482a2cc25d05c1514e0d281bca833099c0eb47a18f421d3c9d3c407095d10763e587c50f0e1dfc27c86d70d561c3415f862508be0e641a483cd05ae4e9c200841d23a6164ca299418a8af1cf43cb5453a5d21e7498686a3185d50661cc8e25256248fa9d3c3cd0532117c34786030b7a109a948c03f007212ca8cec29d03f9385e1da8233233a20741b24cd392621eca667c5810b06385c2c985d928a61e8c3d385ad199e38d4701819d28aa0eb46729085023e3f6409582fd274d333ea2b819d28aa506449d893d0fbe22142e88ccf0b8a334c46083cd077e4212669c23f0dca4a441c04ccf8b7a23041df8ccf09ca46146694ccfa30a333aa2bce13033a5154679811f1fb204ac17e93a4a8ab0bd49d2c381274a0df2a29c5d91c2e1f42a28c84f27b5513e0af812ca89b08e41bf53c382c64f0c2be544b8e560e02a24c84f0f39511e3b083a5026a065425f8548a88b02a40c3544385fa0e02a20c84f0f3514e62b4811f0a2e14e2a1fc0f1017150f60aa8140a877) (ReplayFast.packedGroup 6 0x56c07881a2ab13128c0595587841e08247645585806e00d47694f25887e10ec79252b9834a4ae2ac1c1610be2068c07b80f104f956062548408aaff006c03380b2aafb0c7cabb4edf9dbe3c141028eee9dbf084c1048edea96b111ca5a4da59b4a0fcc6ec557b820e04aa66cc7cd19b155e6225955caaef17fc3029562aaeb464442b4ea5804602ca73eceab1d4a0c1c73e55738c163af2ab8c88d10193a7e02480451d3d55be39687330c02180c2b284cf0849559e300860503f555862ff860504460762aafcebd0a5e3b0a66cc7a719b155762ff8603080d222e44587e6a96b1804301854f084d33663e58cd8a8630cec74a52798d121ccc2c88ce18076557266cc6b70d12336401f803900de01c425b81a3007e01d430085ff00e6199401c803d1d8a3af47588e530906298c3058ec699b31adc670838b1b0a33647624e2782ba04b266cc6b707160e243e08d8524f21804a5a87890f0a513c75b8ec71cfe557c75a83d119b21f5c91f893522ea16646bc8cdb02f250c266cd44f1cfe17fc30186e91d8211442038ebd0a62559c66c8e2704de5582ab3c60b1d6209bc713555f84d2389aa5acec30b921664aaf94b50742555e1d68b7aa96b1b047608ec30e5a1cd42ff86030e4e1eccaab89390692239c3c686452ab2114cab786eb025a101c13786931cfe3af4a5a8eb0aabf18043eb8d7919b64a141d09281126a05a48ba9430aaaf4bdc3d952798b3249e4aa9c5ff0c02382c70986471c1d49e62cc86830d1617fc3008ec72ade1e141348ec31d6a1724760845301ea1994288821d09aa3acc73682b7051a3262671c93522ea0d8a670c38907161adc93c87a70f96338c6704d85aaa6555a671c5ff0c0201d403980390cca557a670cce319c23614ab795578e5a1c9caab9566aadf3b147638e532ab205ec0be8ea3024a39fa6c2cce319c209bc6c25567aace068cab5d5590f193616940819d1d8a3b1c3c295591d860494ab08e7f0a5a335a670c72d0e4e19146c2878d07423384ab38e2704de55aaab6c5ff0c0655a2ab5c5ff0c063ac43058ebd2ad311342035567aaae4c72713cec51ca605ec0be8ea32a5a39fa671c7871c4e554c7638d850742338aaafc6890bfe180401f8ad5159e2b6c25b864714be3cec73484831e55554eaaf816100de068a6c2c5ff0c02361c6c286471b11338e1a486011d8a394c1eb887f10fa45d48ad923f1b0e338c0bd94309c4f0d24300803904de557cab38ec719c23b1475883d70c12220443f887d10b645d48ad923f1b0e338c178943102f20c32670c6890e6617fc3008d8519c2389caa9923eaacf17fc30083a11b0e36146c486471d8d52ce07a94b2aacb03d4285556384420762ab0ceb71d620c1c73f555faaae467aaaac3a719f949e61c492790f82363293cc6890e6655540b49278aabb041caadc091244555662ff860100fe01f4332555780f203dc078916eaaab0e2c2ff86b7033a1f046748e2b178a1d14178839f06c621d443b88e911ce205caaa85930306047c70355558bfe38ac3008e310d123b143e58e350d261afc323860d0dd60fb4271847d095e372aaa9c93522ea50c40b48590aaa303ec288554f8e9e1ea2aa6c39b25be552e94483d8a7cf1d4c9f355498cf61a0415c554788660f7c29784190ae2225c46755458d6645c2aa1c3e1080d550644688ceaa7f086c0fd553d820a054c09f553b83520752a9cc0f3234154de14890d4aa6b0bec121837aaa67188c1119170aa631ae413f552f82e64f7aa96c15f024954ae07980fb096554a63b9877f0e714f2e07c93ca87fb1aac28183fd0965549e0759366aa4b1c0c37d868eaa4703dc98e55218eb6483aa8fc22103b954769c287aca29f17f48a7551b80ee0502a8cd01f210a545e0c78f98aa2b1cdc2bf858d033e0e0aa89c8e7245154469c69217245106fe10781bea0fb41c484b83d120f9543e0ab8140aa1b01dc09e550b838e53aaa84c58d2461541e35a85ad0f515416048837eaa07456c94255018c8e1afc91454ff879a0deaa7ed20f0ce60d82a7dc2cb049d48a634c922888f711ec12953c9a8ce0bbc9e454f984460772a7bc6530f1953d62e085089147228c48654f385960f52a78c645057e1bb24e2d30d138953be1df917c938b1a5436089c50f3a169463987990e1e0e84907893522ea45640b78b3c938b1a544e2879d0f321694387874118aa0e143608bdd05962cf464ac3ad1896483a4e2c69529d2164c2d285a70f321cec3a08c5505ea32544e289c318fe48c40b8925b0d6253ac0e981cb1c1a53baa75c2f529d553be231925b096e12bc07a91a0a9db20840c854eba3060cac0ae8126a9d31a543ce54e783a61acc13c54e58d2a5362470c8e11209538e2298510a5a3058c96854e1a2b6483aa6fc845121d5376323860ca9b71cbc3c654d98b3e1e72a6bc5190e714f9e35993e69c5b165c39f879e8faf1f5c7164781821e04443bac7810eea1ce2a6ac42708460f9ca1d54d3827e5346088810f0e71533e04780e9234202cca3e80d1299b117c37294ac801b003400284bf0192105444d87faa99708f40fa86df05691fbe3f787d8a99314bc07f8120a98f19ec34284b2897312e433f84b0893312b424c868ea98b0bec1218380a987056c09354c18c4e07aa41dc62703d6106c44d883aa39f101c20186b1239d1fbe3f781e90506)))) (q (q (ReplayFast.packedGroup 6 0xac08881b98c3243ba088d48510121ffc0a3831f2992181c18081d880c3051c022805d0046114c22790f321de52fca5b8f6e80bb00a41008061022240c40dc90e5041a085486090f900ba112422a844f21e243d487783271fe62004180834d03b2181c18f43278372439410a90f9041a430410390d5040200a477a832680bb06e4872821521f20834860820721aa08040148ef500ba0c9e319832680bb06e4872820721aa0804014805d03f50c7e29783df290a55c41fc405d805606e4872820d2182085487c861921de3fcc10390d5022240c402e86250c6a43c418f90f50a86551a18fc6310372439410a90f9041a4304014820103b2184c0ea820721aa007418f827d20da18de0b195c88c6306e417c91d68a3b058c836431f805208d40fb41b9822240c4015851d21e206e418082f90c620c7c7f986370662186487788010f1643d2191c62503f50c7e31881b905f208040148ef502160c8c18f8739100b4354319c63303f520062a1806100ba5324297880511a615c2318d0f9005214743188201041243543b281fa8f0705848364777804646820dcc51d040200a431b81b921f2083c10490c121aa076465d81fa837318dc28e90f1022240c40308201005200ac77a878b21ea150c0dc8607197607ec86a82032182186487783df0eee3fcc29783f9111221c4403841903c652123bbc77723d51c96aa0856e837304448188201005200ac77a81d92182080c86a81fb0c4a18cc8f58ff32c420f7c03085430832224c3ff8831037118de28e80290e4a1e0c318c20121f2082486a81fb23e618ea28ec201005218c487c820f218214743a5874d03b1147610080290c6243e410490d503f61d940fb820f218218dc77a91eb0a3a07540ec96170d6608d4221960904fa02bcaf8451d9fe60804014863121f2082486a81fb0eca07dc10790c10c6e3bd418083130a3a045482988010f1243d2400c80100f606648364801822240c402e8059040203f401595f1084612ec0678fb32ba21fdc40094c9024243bc296960b02ee43dc2548f6e8c630444818806100ba080400a802900563bd43bb84490f061e2c48f91eb21ea43547f9820321821864877852f2c4a194c8d395e3060253243fe88050fea234c3188570ac4b43d4088903100c2017402c8023003a0054014802b1dea109421384bb0a82146c2b8873909ba232c0898fb30fea589231bc7870c6d247e31a81fa8c6f0d6c1008015005243e410782092182435448f81d503b2585c0fd81f70d6608d431b96088c630444818805900563bd42a0961d084618c425d95b30e723ecc08a9625aba2414a31bc27d092e18dab11c1f721a906e6030805d299214bc0dc5621a1de587e2278406ac3b1124213561b89ba034ab0bc1d52a8a0762b0ac1771ede03c48d5c4a90165044610091ab21ca055c088835ca57f007400a844b257d584623895bb81e202caa45c15520d946ae10690c1042a43e477a82010052081c86a81fb0c6653443a695ba822358440888ef5235643541019615218146ae0ab961721f25844082810f04023bd4319948b2355586607891a0ac2f58440888ef5041e085486090e52c2b1d941895611840200a4b0890f904125832b08cef52c221d34a68561381a63ecab08c105021e1c943bb832cac1f11c423f80b31edd522e088802929a20c4ca45560d83f64352b05c52f080643bab04c3e10886100ab03c44d0af958162188414ac0721ac407560184360d72affc447084557f6a678fb2abf7023c07480b2abf325ec4bc8082863f081c10190e5063e4302afbc0910cd557d608395b4a94b0124a5255f38e9a0bd485755f1802a007404155ef8026006c04155e9abd2049aaf6d1eb024d0c4e19083130e714b16a6892c4a90311442679480abd704a4af4d1e523d5579e2548402abcb1d9c3b28426a6e301241ef9370a373114c2f691b8abc70c4c0ec55e182520c541918738abbf0f848f384232bbb1b7431e55db863a4d6aaecc31d238d575e04980950d1d575622881590aa615f230cc44f0c3154ee10b953aaba712fc06455d18312440aae7c3df0c4e105aae6c08708fe02aaae5c0e92341572601c80f1010517ce22885f30a25571e21783df082a0fd44188892ab8b0e7448b55c3874208c43d755c18eb60e9c1a592b1241d525e1c59496854b0f94204429b85360a9434754b7885a01ec44494b708e202caadfc5430271095e12580aa849b09343378256ab7b176c0cd55bb8c2e0cca0f6c83903d956e62ae8111027d56de26c9328ab6b057c09355b389ba108a8c9c07b232556c62e284690b21070610181a5038156be26e9340ab5b144428586ab096d465e07d9196ab5700dc21c926eab53022c06355a78646389aad1c27904fe03cc05955a1812e488aaadd57f2ab5563634595a29b0b012c03382bd05d1336635b872719b21f2c3e687a90d161cd4ad08d852b07560cac6832cab4b456c3d84d858d16566c6c255a384fe51b413e55a199b23ae2acfc6e91d81561e0a98e949e67182c7674f259e4a3cac21b8f32a5af561c96b8edcab3b03a404780d0ab3700f401c827eab2b1a2c39a85ff0c0a1c9c13e827919c25652a36c5ff0c0a51b2accc1270659565e0d18eb6ab2b0cb40ec55938bfe180cac0415382a60414093558dab1a056c8f6827cab23056c0d1558f867632d2ac6c5f12b17) (q (ReplayFast.packedGroup 6 0x41b40dc90f5001e14bc877852d2c2a43da007d06d064601840869053001e43e40dc90f50882017c7f9803300ba03f401180291dea12440bb817900f63dbc87b95bb299e46ac2388fb321de010c93787e5100620c41fd81208647036c030801d002a0c8ca45808286470c8c03f83f688ab02fc20c43f781b641b41a6c5e503350c8e77a845521e50a9e22284d1084504be191844521e603940708f6f1f661374a3e40bf8c4a189cb064061a062011400790f9037243d4220805f1fe600cc02e8029069a43c42a1906d017e43bc03080db01e203ac07c94a50fb23dbc7d990f30fee21c425f80cb08360a0c3139622817f06e487a800f21f2110402f8ff300660f7c05f812f21825324180830721ca05841ae4061801e43e40dc90f50882017c7f9805d004600ac03090f308960a9c7b7817d21ee17bc24d960b0a2610142b886e70c0e518446842a7893e02ca030c023033201fc0308f6f23560fdc87b4061801e43e40dc90f502c2439403f80450882017c7f9803300ba03f4014802b1dea03940be94bf24de43dc40388cf027615c403083392c1647cc0fb90ed092a129c153868e869b40c4011834d00f6111422190f321de583c24981b921ea3fcc2978045001e43e4220805f00660174014926f0fca200c41894c907f70fec18086070c16076486044939dea115607280e12bfa3dba1a6d06d069a150481883f7257643da1fbc045001e43e40dc90f50882017c7f9803300ba03f4011801d00523bd4296817d1ede533cae480f11f66468405985711196233c403926f0276038403090f323e607dc24994ac869b40c4022800f21f206e487a844100be3fcc019805d004600ac21184bb069a1fa445784cf21e641b495d90f702fa17247b7961109dd0d3601583238846133cad990f301c23eca0dcc1b920d90c8607a95888503135407780d2837317840ce411b888e058c2a7933680bf3fcc0a39031021a414c02f81771edd0446228834c80bf3fcc0a39031021e0534872814f21ea41b402b805f028a003c87c8023003a00a407895c9088e113422890f121de43cc1ef83f92c2204444498871106222b41fb83f509de181c30585310b8e430487b81d903ae56ec256832104c2560a088c3df2b9e105c19190d480c305540b0932c801f04448608ff31dea003c08d811f20da06e47b7817702fa414c87b810d022a044c818851d00c20114019805d005200ac77a852f2c1643bc24d840721e6181c30a80e5087a1ce43f28827038220120dcc023003a03c405981b921ea14bc29690ef095243da0dcc4550c6d003e8368ff303721244818811121823bd427f9053022a044c00795f1050214763ba90f4850303e487980db028e0114019805d01fa10f4937880302420c1c3c390e4801f3fcc08881b9092240c428e8f6f02fa43dc0a38045218200cc02e80fd005201dc0b1816121ea43941838121100620ac14081bd28a6003c86a8557123e43c22abc433025d0a0602e802b014a49bcad5843d21de43cc24d85ef080a196c289427784ee1a04140451d828e430402e80fd0046007401495c901e246840b0866b0492439411a83070242200c41594532c4513fe2489031028e0174011801d02ee05e47b790f72b9203c48d080b3094658540b18161049211c487990ef21ea439473d83072992200c415888d037a003c1fa4491803a0434829817720da3dbc0aa95c8837301ec216844908a6115422790f121e643d4877814f00c206e4818406188aa43d422790ef089243c41ef845321e610b403d80230a860184438960507f312ec25f9612837300cc02e80231dea043482981771ede533c0598fb308e213fa088cff300660174011801d1dea0444818810d20a606e4836815509220fe40bb81791ede43dcae480f1299e02cc251961508923ecc23890f321de43c427fc0e126e10fe60158ef50c3243bc29783f889233bd40a783f98f0243d218fd61b1f6506e60889031005610b431890f1063e43bc21c843721ea43cc0ac85572be2108c27f857c822300ac08890f1063e43bc0dc8439086e43d4a4090f2869b058c07c95f083730444878831f21de11247f98147008a00cc02e801d005206e41a6807701b61fa43f9878b20da572407c80eb1ede43cc7d995cd049207540eb82f923b50d3600a851d236d06e608890f1063e43bc2248ff3005243d41a68607037207541fc86130c0e14bc2248147008a00cc02e802300563bd430b83fb106223343f2849104c202cca6a85410ae112467b7827d01ca037411a90f309223eca30bc02308e202cc7b7848308fe43dc8dc90f287f314bc0a380450066017400e80db00c621ec1fd906d00ee572407c8f6f08fe43ca0dcc34d0c2e3fcc08890f1063e43bc0a380450066017400a830105f253241968803037249ba1a6c11121e20c7c8778ff3028e0114019805d0052076418082f92992200c93791d7002a06e606d8783236d04467f9802b0c62044487a81b9017f150c0a380450066017407e802300520f7c297812f29920c040ec860707f222244188871100e02fc3f2412f8a86011402e80fd00461ff44018871100e49bc05fc4152b7e036c25d80bf2c2504463188111005204bc0ec82f9069904be09780290ca607ec3c5932c8c6310bc18f90ee82233fcc088878521e90d363c591d6864f04ec4088418863f00ac30c41118052) (ReplayFast.packedGroup 6 0xb041169324ab2b08cc9869295252556363cc892323220e843ad92930ce655028cdc9230ce6466aac4c2350d5a1a3aac1c449084549ee162927aaae31e64aadc84f2825493e3568469249d111e36780c5088e483aaa7c6cf058a312c3d955478d3a1a4c6d94f6981523da2a82c0b701265412aa1c22d058638749928845908a24baaa0d385241d5486a4e9295122d54263239310a9bb0bc49df52af8d2a4aba881c69522050fd621c83f4863f110c18f5371885e4dc208dc149023553560ae95e09b0b01ac6c254c98cfa56523d0c6b50f414ea62cb93a8a667014499948798eb621e2a60c07709f518ce34a86328c2f1a5430b400d81c20032a3ac57f2a1119c63389474a2df19f48b748478d8a211a996c2f3265952f63609520923f052c48f425781c6095aa5bc43b2b9d524622195dea917167c1fd54878bce0672216c46d0859521601c955aa9030824a6050f181e643c22f7c3870bdd51fe2ee95d4a8c31134af354538406514a1fec46107f9506633e958ca29f1b248a740cb81ba032aa05c21f28314676070919c9fdf039c7f754058d2a501248cc7571231242e3ab890a9213086448448f5807623d2472c22511c922b607488aca747023cae5537b82b613ea99bc4432a8534ae3a98d2aa3fb110c9bd51f1835247c28f7c44323dd476601e91d890f30ecc43c91fca65b08c41d9836087a70b141e952afa74654823fec2f90ff9440e9c295208bd7440c70186951c0a1a5c6d685ad2206380c34a8e050bd61f047035207a95a125c13d45eba206380c34a8e050d32308ca4b8cd70d2637fc30983891ae60bc4333866f07420d8494e85ea87a70e741e995c4a3b70b5ca0551b7a53a24bc3cd519ba3220d82881d2af2336381c36a91b723b6440c70251dba3361f0c70351038d361a846ff8dad0bfe118ca568c93220634928dbd2af2336381c36a87cb1c0a1a6c3508dff1b5a118c903519ba33635cc8db83a123b54afe32d861b0da6582431d519ba33636b43509236a3374abc11c87ab0cce1f2c702869b1bfe17fc3c18dd70cb64f9c66b874108c6481c36c86d3192638041d58757241e24d449d87db10421e6c8cd85930aad466e1d5816923362e9a957cc230d4648de3e58e04a3b7469c3ad8d24a36f0bcc69251a78cce19bca395197852e19dc264516188c61cbc2c851039ae608cc1ce9293253a24f48818e070d9e5482881cd7304664a4c43a884b073a1d8c3e28e030d8a0b1488182930db6079c700510384664a4c43a88e710960e7436282c50d2a0a4c37681df03ce191431e8e00a1e7089495750f1843e099c1754cbb82ba32ea392c5c90e4904462018111080d439607a80b89cf7111426784289977569caf6491f8a862336081813a915b023ca3e86e501a1224e3b68640911b01140a587e8911303bc26a934090f71b94270483b8d5a1c32418c0f308352046076936690131b9c2864805844e465a04fc09f013a1a3a400d23703f51ff617b802e8f1706a4a4347838dae117c3c0c6ab0d1d1dd617895c52aea0c32392c4370a5211f41fac72507e91d4614d863781da469231ac45b090d18ce165938d0c63485c3774617858a1bb230ac44508490aee0ad819885670aec34382b2852b1b1414a46138d5e553a2f7d1e90ea237ba2f5c93d0f65157e49a917527a1155e2c885190b891476a778823127a46621fcc3f9095d12c625884b50d62550a27fd22322c20f8439c82fb005d111e2238192894f1a4ca6e449591fe124e57c85d2892303ac9a04455a82653bc223c821127510b6013802b0a3e05d42c8441b812246821fdc5a70b4a36b21fcc6b9234212e21fbd15b243d0c8e0dd90c0863f157c9bd4261a4de233c2b941b981a6034425d8283107504be3fb95a882370d5cb018136822b0454a4841118d62187205fc2610d1d000e836800300fa01e40cc4061834a07a202fd4950165017601b843724dd000e001906c801f111c0414003801e042c084801d00563bd40ad805f21e6000caf895c91ede017421f8437087a10c487c90ef21ea43c4a3f94bd0e7101760839053020a40c40758fb30312022401880db008a042c084805d1dea018487895d302f61fdc87b87e90292052c87290f52b4e17ac39c8767232501860839053020a40c40c48031008a017407e802b023643d40a587d90fea201c8818139097615042114003800601ecac8800e8007000c2fb90f4800710b403d805f21e6003c0ad810520620114083905300ba008c015814b000643c422190ef006e018405f8541025e49bc467819b0b8e176c2ba852921ed02fe01b81052062052c022805d01fa04e4406849324dd01860c4831e8007003c0829031029610b403d805f21e6041c82980fd004600a42a181b921de113c87c80610006044443888072b7e06247d980bf01a612ec20d4111820a40c40a5842d02210186007805f21e606e4877844f21f204148188543029610b403d804500ba008c03088cb297e3dbc8d590f70b9215ca0dcc1052062150c216807b00460f7c0dc887107f210520dcc037020a40c40a58111808a017424987d880bf003c0ad81052062011402e801d002a044407c92bf21ea020c877814b085a114c222803721f243c42a183df00c222243ec805f0a5243dc2f7819a80c300a4438845480bf008c1fa84710166029c7b7400f80463fcc030810d20a6))) (q (ReplayFast.packedGroup 6 0x5a8e94a938ca25f1684273912ead4348b41f984870dd20f62b4fc76123291f4e442969687df0fbc3e9569d809e0144321569b8d1a09eab48d69113955a660f48837906e2032b4bc2c507b15a561d283d698b32cb41608b4697e331641608bf0a7b30ea49ec569382d2577aa79d38d24a253cab48c6b30c3d5a3e1e8909aad1b1ac48b8568b806600dc29e56898d62187ab3ec2cb058a2f6242cc5b510b259f43e696891aaa0e6c45e887710422f542d8917d1c495a260b78bd4908f077c42356878d861bb2424c5fd10913a9603b8ea4ad0b47ac09552e3805600b49715683848208f4017568189ce18d2b3fc77329a959f63e68d9aacf30e74119836484a71a7c47488432cf2094c1f680a3097159ee29790b4acf31a7c30648bd87364f423f6c535117a1fb2b3bc6c911f559b6361966caceb1b94234868eace7101c25c56718046049aa6fd4df0ddd59be4218252acdb139c375566b82de2dd2b34c3a51711568e0e9965d004e568a888c6c51096239c47b9111245121263ae89148c570a4c424862aa7bb212c47382930dda44460ef93dc9ffb1b6c3b4863c9ff344447fc8ffcaccf19fc346827eaccb0f94b2e5207846a481cb25566385965532903c6b9046a17fc69581d3240d592e2ff86b31a56592cb2e566185960f62a55d4ab27a112c625c84430961596e01e803904ed11de23b86ee8c3b52e4b2d861cacbf009c0158174acbb34ac9f3965b889e100ab2cc6970d263732b2bc45f096950063a99400a3831aac8e048598f9e2162b2ac3a907b1594e05486a504a548ce1d183d8838f3fcc0e39233251d594622d848cac9f0ea4b26d0451fb605dc7ac56438d4a19e242cc5b510b158ae0be908ea2233ff4296853122213fee5e882c516913fe67fc85291ff558960ae84faabbf08e417a838507014e6e1c2939aa4c71b0c931542b87864dee11f837ea06f1d4c70644ab979a2dcc0f38b48892f125c255868e92430f0ca1548598bb25894aef88590f9a391cb15874d2c86054c9bd810709f653ac03f81d3038e38fcb2686b90e9a2c5c58a81730b622f54911802f1c4a147c9d685b30ede1d946aa8df71c8a248409a8647082640dab26ce3f1baa102c2d183f32145590eb15874d05ea2c5c58a9183065a071c3b9817302e2488c017851f062558ae67a957b023e179c7ec5625abbe1f3458b8b152461577eaef88590f9a0e1467a811f0e8e35541a582ef2c49220644083d6a87b16aca4b4ff5abae02ca7f9d5a3012209fa7bec5311ffd21662ec943d0f9a38fc6298e472bbe3df442c8cf51fe60b8c5ea82f5047e0e046aa914d2c5605c42d8813d203e04d47124f7dabbe1f347238ff5229a3df41b5962b2c853df63e68d552bbe50f47238c531fea0b8c11f8f7d229a0b2c5ea962b07b2220443e88c3103616c423185911c4a05042f185b30a2a04d46fb9447204d3df66298e3f1baa1aec1f980a90b4640cc7338f7f1efa1024151964b87c61a3a819c0f301713fd662982cb1fea314c16590329feb0dac7fa5649879a0e0a42cc2cb0e8606ec42c8d54ac8f19ec34284ae90b30d2ca33885907a937be6f78380ac7358e483a56458d8a1bb2b0dc65329871d9431e543dabbe50f4b0d8e471fe60b8c11f962b210a0a8ca6185d9211d530e2ff85a31baa1ac48e050f7823e3f627f9cc5305963fca706c6b122e2383430e50f5839600ba7f9c00320da17dc2f894c321ea43dc2968ff2ac7f2f4c1658b30ac0754ccb018402ac7b0f8c201543dabbe58fc17a83871c8e314c16583d9110621fc40a8c531c8e58f4658943d02d20dac7fa914d2c56590c2c98185015216a46ea564382e605c4a9c812726353fd683785f126f63fd2a1ec23f070640cc151914d054258ac2ec8d5517aa17fc2d88e25028204d498c90150b4605ec6ea8f490d62575ca9c50338bb235545ea85b11c4a04d4b218dd50b4641d4a1e9032ac8716c423185910bce14840a1901aac83018c45a84eeac7b212c4218d550d3208b447b824f03ce58f2b1fc7cd072d58f672281b72c771d2c32993f521fb1874310844307c21ac42014ff5a1fe3fd4837852d0bee43f2b1ccfd502f240fab12c30d07ae216642c887eac435894b108c50ac6f057c0945635843607e2b19c0f5083557868ec82b5057a087caf056318d26191ca8088e1282958be27184b8ac5b0ad415986e526814dbe343868b0d1a4dbab15d14d2c5303dc0cc5627844e0baab12c2cb058232ba88cd07f07a241ca7fed1191ffa14bc88955df8f9a577ab11c0fb05d558861628be6ac3716ac30956158e6e0dbc2c8526587061ce408a817324c9584e15a92830579584601380d2ac1f354c1d28bd2ac1b5814b05c3a9074a31b2b02cb4b07462dd2b01d5330102113c0ea861cabcf579c1d183a5169157f608f8fdeabcf2dcc1d48c6aabc71a6412955e181da0baa706c1cb1c1954ce311953303a918b6476862cabbf1f1c5ea83a51aa9575604880b6ab3348a447d8902a8d30bd4acc8107230651a4196559985ea53ac0eb807d04425662ae9c84b10c5555eaab83a1073634baaabd5571af5574636f82b529e218f2ae7c6450dd947a611f91e8ab9b1d6c8ad9191241e19cc94955cb88c61aac94755c98d361cf430755bf85ea496c0b8851924464eb230bc6c50c2d56ee2319212ab571ab411c8278ab531b0416595c0ab4f) (q (ReplayFast.packedGroup 6 0x168495757378d82440a185c85b06154a46355803f00725b3494857358d2a1e7ab99c22523b953ae17a8331020e53aab98c2fd02e20df2b97c5930b214df68b8960926f95cb611888789a07116c3758d0309812316a6881428c5b18b446255d1847a5742b95c5a5255d5ca62d283eea55f1b04957572784665c52b92c4692b115c8e118945f252a0d82b90d57b02560bf41be571f8f2608c4b21c45b2c8555d636b84f912224cdc2575473aaea0c3a9c5c3b70d9e08cca394ced87724e2c676571d813e05d2b8dc16f0772338c90757198d1a0ae2b8bc0bb05795c56368845b11f55c4e3539170ae231ab413d54fda2b64644a7e56778bfa59da945c2310d464a2ab87c3b727ad368625a8da0ac1b1a4c33c55ab8e4e17fc8ec832a8e471c8cb06515fa49e08e493086d905ae11bcad5827d28fa457c15b80f511220ccc329883aae1b37246f584e71c655c1eb838ccca677168499d570b87924212b84c3a122d559e60b79678ae0f33942738cd0ae0b02dcaea80950b215c0e3b58738adfb570c41e56e78d4a5bf2aaad6e72aaa363287ad60f21e95c0618b8738a7cb08b416093e4adff00f401d8330adfb1b3422d9478adf71a8cac64ddf89ce377ab7cc5bf1af95bde1d593d6a8430b04a1056c3ad8630f41608ca2adeb4bdc90756f38d9a483ab78c6d709f21c32338c7910ce15bbe8d3958cad074a04b418590922313e448896ce99171b3c64556ed8d821a54aa056eba9c2248ab74c6d923855556b7395548e470eb4b74467590e619d2338c6710e46245494e8675926e53f2338c6750ce15ba61d58b4099171b3464556e787420e7c5e256e58d9e0eaca20920ea4c31b6493056e38d465502ac4c6d92b115b863719260acab2214b2a56df82e605c491154a380f6528ab6ec6e323855b6e0b783649c2f05bc70b4e0d9c1a0e0ab6cc5831d895b5e1b8868ea36f08cc8db9292adab194438656d3873e0d82b68c2c118c90fc628b83f086cb0e7c1b256838a3e1484b41868ea52301d401f803900de56b494856cf8d5613e4b2b56cd89f2117c25956cb8e1612cab61c2cb058a2f82b5ec16f20855ab646d85d4ad430f0c9ac569f857e511ab4bc6db0c75501e35b8cd9280d59be1629644acd7113420547d3873a1f4c487564b858a1b14377563f999e2f02b07c03f007a188aa23c3a507b543d687a861ca86b08d4b25541781d646920b5c7cf02d5500e301961ea70f141435592838b5247528b9c6a3271a0b04116966f12553c7e3cd885d90ba24ba6fac6d907992c36399878292234e8c2704859845a0b04b294849abae02da334c2bf0e1905ae42485b502d6366442c873f0b62388c28b83f11aa506160b7818487e31e3c1cd82f30ec219a4488879887df0bcc39f9282845f1104130416b90b21cfc42485b50b4a1e6c491881b1252230c42d8d53286a33cc3a6816b1ba616c471185170b62388c2d48d5317a616cc2f385e3288e37d20b5c5a50e7e1e6c4968817125e2214494885b1aa650d46798f1f18a20bd45868b1117a6583c05486a10e7e16943cd892f110a24b440b892b108622841eb818507b2061c1a48351069e05b40b582c902320cbc0db91730cee08bc24683f107dd3c7e17a939b2bbe0e141cc94169c1b08e41cb4c1f8ffa1ce2424ce0d0b6a307c42c85a512f225ec39f86950f3224bc4428923232224a442d892b114223a41af96ad16ea0bcc1cd929325be22f433b8233166205a45a58f1f270e2e5c2d484630b621ae49528bbb0dbe21245e7538788e25a84b2e8bc89e3f17642164c1f9c1a21641cf873f0d2a1e644919191125e2214b4b892d102e0d7c2da83c9270e307cb1f82f31a2e1694b30966b0b52118c78f8c07030a426ca5680a30bf252ba60fce0d10b216d460f969f05e20bcc65e874d2805307e706839f0bb2307aa01c5a1073e1cfc34a8799125e22144968817125623a4b4f82ed05e605bc1eb81830692046419781b703a6500c6a4569f873e1cfc34a963f82de4de29c3cc6d225f05bc45e48498e7e1e3c28b8848983f21642da8e0d0e7e1a543cc892f110a598442c835f0792178c2d9912f183d4a0e28b969e9c1b3834b5e85b517120e946834e0dad7a21642da85d90bce16c42d983990d2a1cfcb0685a50f3e24ac494892d11ce216c40b8e0d2d8a28bc1d289789c1b0e640b4817302e216349269387273658fcb619283174638349318b96a50740ac83a818f25063e92ae8c1f52ba14e1eb5683a5270e32f2b64c38306fe5b1e17a8396ad8b08fc1c1837f05f60bf4b0a868508de11b4b09804f005d5b0eb618b30ac7f0b2cb1f96c3874a301ab5ec8590b6a17642f396bd0b4a5b061e4909aad7b178c2f385d910b21a542da873f2d7a16c42d987991252248c49788c3103622141ec82cb2c7e301c60f8c370a2e1694a23d447216138364bd897924461d349d6876f0eca38345e795011791536e39494daad7b178c2f385d910b21a542da873f0b6216cc2d2879f125224bc42d88852d795afeb5c909aad7b426cb5c95df25025ab41ec908f2162413c374836721721dbc3bd87390a42050c09593191fca51f4b5dc1771ec55ae61b5908ead6f139c85856b589ce5ace1f98634ad63047c50256afa86a28baa0bc16907ae505c0c156ad96ea50d45af56ab887e13bab54cc490c8e3132b53c7650c755a9639587310f19) (ReplayFast.packedGroup 6 0x9fe1c8827ea1fb1d2c87e5807ac361acc329878b0c5d43f632990fcaa17488c3a687390a3e542c0175805823e3e02c01c29b2349111e1e08446893f02cc05c86ad2bad003e028800e87c3117c24f83e109c156e698c95b90b215dc635b87a8a72b02a49ca93baae2f1654bb847ed8e8616543f655d3a4fe574c14b512d83be5c5a895d12b200e14bc89643af8d960ebac00c6cf23ed5ab63a39422a8971adc1c4823928961ea29eac3b127a94f7e068936727bd594e45c96aca9bf1a5c36282c329be594abffd23f244a2462b06c445084d48063ac920ea3731c543cc51958eba480260fd29518d11c7e3a6868908de307a38ec5170eb219c238bc5fb2c1919b638e87110e2e1c7c8ca448f81ea46e2244c48f0cda1222a19d33b259a50cabfec92f127a45eabfdc73d2b1951c61d091f7a3ee5fec38a9470aff7483c38791f6aff30ecca5e57f7873e5372bfac6950f314b6e1d0871a875f0ebc97a81e725b60a4abf9c22303ad5fc617d824307055f76aeb80b0a9c31b3c8c497dd10fa1c3ca7057ef833a4082900c6c924014f163d293c50dd9510e095957b288559561629655125d52861d294a0a7df169c35093eeafdb0e948c257eb904246caa00c19d1fb14d3e1c295df05ea5004b12934eafd3024401754578d36515a0e3c385038d5cf60db9432a3371c8438c87130742469cb9e919b0f315f9e3a6803d00760cba198c74d065632ec19841c78e9a0bd4b7f81c6afcb0b2c58c549989d61a5cb2550fd8ed21b6c87e9696a25352641ec50fda1fa18f2802d0050a6244a2bf1cfa3031e40a246dc8db2fc316648e251a384720e148d151978da203148cb57df808e20d20e3c1c72bbd5f769c6925123115f6e3dd909aa7974f2c8cf46298d9618a28fac5fb23e9476e35691daae4f1e4cb9357b18b9e064c2c997b0afb31aac28297d788c616a425757d1afa248b2995c3b52655071e0e3939aafab1a3425757d3910a5a52be8d2cd26755f3e1de92aeaf9b456c9224c63874e0eac63157cb874e2d9abe4c20d2b915f1e491915b2f715f161d393f8a3eb1a7c8fa57c38d9a1b3c63857c1820e05d2bdfc6b9095d544ea898938af7b1b4c36f8cacaf7724d43ed859f273d5ee61d388de917715a445d57b7909e1eca716c69b1c595ed62ed859091fb08b447e5275875649d238dc7b30f6219cc38d57b38fbe21da29ac5170a694bbe97790ce8a6b15a429a54778f221b3422d9476905720ac434462d8c5a152290ec6930b420fcc90e933aaf6305a46e757af8d821ecabd6c2c305295eae49291c4af53191c8a7518189d238b44929180a43b4874b4057a78c8e5daabd2c4e92c955bbe323976caa071d6cb7754418db247026cac92322b623fa6c9c6951c59071e1bb81c68cd3138c33447d38fa6185a6c8c5a50f364944b4a4d878d5649826bfc5a91b9d35dea8189229adb4ddca2d4c918d861b146484d019256239c30b488b911619325c1cb831b0e51043e68d92970735dc6808d910b322e0a680d4410f96364a5c1d7a51b2a2e0c6808d7712761f7c8e285d11afe13a46b653b7875a4edabd2d4410f82364a6b6c5bd1ad951066bb94411b0e165c39f879b2f4a35fc491915b170616fc2de8d6d27223652bd2d4411b0e4ea46bb54419aee1cfc5c185b11afe5e942d29441250d5e960b58d769a03504c6805263858a498abd1c09702e95e863b3878c992b1b041658c94af3f1a842d3879caf3b1cf49c6579b8596498abccc75911fd553e1d5954eaf2f13a434a85cb124a1e7a11ec23d2ce95e56177874712255e4e162822d2bc54ae6322922c991322a4264483584064ae2405c80b106a3222bc8c26910615e3e132953aaf1b050409e876729a143ce226803f009603b48794d35874a2d7a080c14f020234d2bc5c80302415e2607982eaaf0f3d540be8fd6a523118c948578588be13e4257430ba7e606ec1858928a75708fc9d55783ab924b349cf4c858b3a3212bc0cc992b2a382ab51d6a325bd5dfe905953b0c795bce8ba87db252619bc3cc55ab8e6a56aa006c431001953c635394f0a6071d64b795291a6064a42a19c74328654cee39f933aad9b1aacb66522d8e8648b2b2cc6952cb1505634f9414aefb17dca9147ef808e1fba27fc05109fd06e610481b8aee31a74bb856978ed25a5a94dc6a325355dee2d285a31b8143f63c590fcaef306bc0ff5777875e2d1abbac6af2c1d5dc61f99770aee7194430f577189ca18d2bb7c8e72edb1b0c27486eaaed71afc375576991562132bb3c3ed0c8a4d12bb2d1752ec708cc1b052638d2e498abb0c2d7056d5d7e16b883aaebb0f84202575b85ae1c32bacc4e90ddd5d5e27586970ddd5d5636086eaadab180436f91c2a9e31b4cb6a44678dae119aa73d3e729e2539aba9c82711e55d463c986cf046619e2ba7c4eb2e9b16742e8574b8b32173a6d1c4e909d6368a663c4eb198d5d2609a8c34ae8f08d436c82d705695d1636c82b6ae871a3415b4d359a6a0482950d32d253a24f4950574184625d02647c6cf191d5bbe17983b32ddd5d063608878a72b4e5443b4c8f8d9a323a31fc6d30c7d1fb62fd83f30fd95cfe36086cd173d4cae2d2932aa1eb08e417047538d4e1d4c87a573da34e5502abac45f2ae95cee372940684a308b416182508edb1b4c3b686510c75043e0878142a5374a6c94a879eae73))))) (q (q (q (ReplayFast.packedGroup 6 0x38f407b86e71c1605ac7158e831d163b3c7248e8f0a6614c42938f350f4e38fca2d864f125223cc9f0882705de3a02767c52f0ada518c06d919f1cfd3a2e7418e8b1e4e053ca3180db233e3af2741c43b08823c9a740cecf1d020704776852f1d053b3e76981c11dcd3a460ae96ee9d0f1804302953e957703dc3e78abb1d0d109e3008603084e16f42124e879c7a383c76d85af2ae61a2433e93ca9c1f383c70385a51c6d383e2cf85991c292f2e791860b1da9080671e80f70dce1a2c39a85ff0cfa1f2c5e5815d2afa3a1c1ae8201044a086c8e38279070260bc7898ecf1c1e1d043058d4918925a8c6c74e87979655f407b8e3d0dce1e1c300860506020d640fd92d71c1f3c4c7678ee30876182c0e097530c9d2f2e3c48e3d17963a1c7074e819db214bc7404e0f8bfe382c7998f1297971e2407b86890bfe19f43008605112208840eb8bcb0e16502c16b84b31d0e383c6978c991b6e079cc298eea9cbf397c732852f1c992f2e3c480f70f9618142ff822103ae3bbcabb835b007a3a443c386830d1619f4386827d014603d47438abd1c0e020c2818e15157a36dca45869b273e020c49584fd11422f2a777c5ff1d0e382a748c7cf01ed38f63c487871e560d242ff8f371dde2aec71e807f306a5bbc748852f1c1634bc70a930d125e2214b4a8bb09ddf03dc3c38079044a3b1c2fc919e9c7b1e1c7958f37087200dc07b86010c0a07ec77780471c7a092477c8ef529360d74b77830106363a4476e814f0a5e20d455c80db0105526e3c3949a9deb180430281fb0f0e3bbc77c8ef5293705847634ef59dea0d7277cc6830d161804025976103c53bd633e868b2b361a0c04182df107660dc13c4e3d8f0e38f40ae8ef89c7b1e1c30285ff03ae3b7430081fb1dde3cdc79580f71d2214bc7058abd157230acc2881bb193233741ad808305b660c255dc7cb01ed078e5188b0503ce277207bc6050bfe03dc11081d719b21f44c0b80f72aee0c6cc1a40f79c7a078c3c4955302d61f4466c96a905962aec77a822505d603dc75c4abb99b2615cc15822505d603dcaaf8e7e83c738f43c385ff0c023cacc2c8e0b1576383c69786930d7e1d7c78b98571d22526c70a87d10f124c342e38f37125610e40a788ed11ce15d491386eb0dda233c0f182cf00b9526e3008e0f0d7e17fc705869306923364c11949ab0b31e1cc1a98571d2214bc3c48f36b0af0c7471358358f0e3c5a71ec7870bfe61543e88cd90f1238f47098edd1e563cdc794852f06b20d6c7488ef9adde3c5a71ed8551c6a17fc71e95531df2166476d4ef98f0e17fc71e8f1530aa1f443d398550fa2336462885ff1c7a467c07b80f11d9e60d477c585582d6384a78ad5731d8d3a1e78a8f130a5e3a1ac15d82b1e053ca671e8f2919e5614e773847f1cad614670781e71a5d613e0ab95f126c9613663683a51695612e07c919eb09357bc8d058478bfe1814c0d58358c1660d2c18c6830cfa1c3478285ff0c0a01e407a81d730612f2e5e58ddcb08b4b744d758439ca63ad41258eb0b0834bfc73f583f80e601bc170582f8bfe33d4c178eceb07b05ac70a583b9de23b341258e5a9d133b4478483071d1117e6341867d0bf21c32c1cc72d0e4e1c143c64f0b9dc2189c7855837807a1a2c33e827d039a03d40414ef99d96182c77c4ec99d92182c77358358496397a974d2e9261960ce9c688452b4d55ceab98eb0b0633b741258e68b05f38fc0dd8c52b05b4e8c15b582b9d0a14bc77c582983463ad2c13c5ff0c0201ec03c8664b04b1afca88482b86ae20aca295823859630aab54c5ff0c025aa2c10c72d0e4e1e342ef87d0b03f1e342bb87d0b03b17fc30282653037087c0eb559f9d8e567c75a4f298376314276dcedb0c163ca2ad0c10d2b4160662ff8e3d1d62182caae8ebcb02f05acaa9581588a21442c09ccf5023e3852706ce0d06f9604635986530c5d5e5e16082cb13a55dbe24e909aaddf0c741ae48a7923a229c8a752738cc2198c0414a43a50a2e0a51cca39146a177c034806d0b7a15f251dc6d700a2012c22f92729473290c5268a3b0e7e28e2521c5df147e01a403685670afa28e452185990b96235c8ad85bf14a24e444aa4a4389d21f2c5244a3b9476177c51f806900a2013c03685672dde5e5c524865b0c7e15f45c18a4311ae173a521d15b14855bbe51f85971471290e94285bf14a128ee25d85df00ce01b451d851114861f2c5264a43adde12ec03385df00da28ec2888a43009e4b4cbb78b82addf12ec03385df00da28ec3e285109477290c51d8a4d2dde013c9698b830f8a5dbe2ef8a3f14a25eec94256ef948628ec52685df147e01440278a492dde2944bb78b830eca1e14320576f8d364a14323976f12715bbe2ef8a3f149228ec5268a430d361da45c186472eda24143ed930c947728ec52885df00d201b42df857c9477290c2ef8a3b147e01a40338051009e1e143e58893149206845c184e90c8e42ca51dca3f00a2013c51d921f0f0a1f2c3b889390c8229244738b830d265bbac07c7650ca619023b4c6db0ed25a72c06d0ab097e42c2894c2c52252592a7bac6552d4d21769ed885d061d23f635188fc9edb3db47ba821b03ed602e3ad83a7068153861d594e0a48f2aac39f8a69248e2bdac04c3a7247d5b9639f96e489ef16a427b84b896e31d04a11885d16e1) (ReplayFast.packedGroup 6 0x1e34300860505b207ec65482bf07b221fc3ed8ceb0696548c75b4ceb99ea4c346754ca9b03a03dc39a8727065e5df40a98e80905f0afc6548cb10a67494c98640f9840214cc0b58c9902aa38f41c885331c7a033cc0e815501ee1a2439987350e4e0cbc07c8af12ab2176427d859081f338f4067815501f114ce71e80cf02aa03dc39687270fa21c1c3c6956d01f238f4067981d040217fc65483c71e423b443058f1881f30b5c1c940cf81f220bc29980cf07912bc607b9820819f38f407c882f0a660dac06785d92501033e71e80cf01f203dc417853306d605540ce8ec71d6e3ad475187d10f0a1c1410e866104223b0c7608eb301ce10f4023833b1d2a054c73f803302025574aaf482f819e0554396864501ee1c9c3c686830cfa1f943e8870d033a070e07b8eb706a21804ab68ebd006e070ca3f88911c891f963e79816838719142ff91cd1e2a3ad47588ebd15e210ec3f281c305960b24a3147e5905e209c46a87e5059e193a679d7e7140933be192815319de4e8cc2180eb81d60aea677c6830d16180430282b703f601e403e8199195f3a8c74a81891cd932ae34586830c02224474540cf819e05a407b86890e660d2c75b97b50339316e1a58eb6819f0c04345868301f24c9c07b86010c0a033c8c78c5b056e07ec03e812506963aaa62dc3951d5a0ab47474395807618143018097020e00ba067c30101f2055471e85ff0c0a0e54067807d03b232aa1cac30101ee1a0c345860105720adc4488c5a819f1a2c34180f9264e055471e80f7195e033c1ca4caf8c0204f4657803d1122488c04b8e8e995f3a2473e836b2f450e56a3e83010d061a2c2ff86010c0a005401180d300f207ec0ec916f056a39f41b58394819f0c0407c81551c7a1a0c3458601019e32ac44882b5072206641b58ea299570c040aa8e3d01ee3a2462dce7d06d60e42299c6830d160ad410e8f2081f308040aa8cb10bfe32a407b872d0d0619f4302872719de03e4bf985330e1a138c986892d0fbe1e343e78567194e167c2ea4533ac4214cc78240f9840233bc62d8155196203dc39a8727065e03e41e68ef681f32f9c08c8cab02b617fc65486830cfa5884986892d102e1f3c0d18ca701f2167c38681870c8a092cbc14cab8bfe32a43008cab261a24ac49688e7102e540465787cf194e167c75a8eb10496061a2fcc15b01e2068c93985f898b72f9c2ff8ca901ee18140ed8e4918b533be67782011c7a03dc1c28c5b06960f347844cef8402055465885ff19521a6c39e8c7d05e64de40b78b4a82ab38f466c8155070e1f2c67783c72c420b8c77b4cef8f9638f40aa838719b203dc39685ff0c0218143938cf319de07ec448821d010201e43c687cd2ada4c747638eb51e2a60641658c4899e70e1c66c981d1d360afc66c80f70e5a17fc393878d2ada5df4679954d1e2a3122679c5ff1e2a363a677c6830d163a2a484c3870791055672181550f9633642ff8c490c02313407b860503b63b3479486471e1e5564c1380f70f9a565a0aac5ff19b203dc30281db1c863b341008cef19e63c2471e8e49121238e475382a102aa39ca753c0f719b21a0c34487330cfa60ec38680f50f4e106c2c84e398bfe181466c81db01ee1a0c345821d0e0e60b4c1d415581ee17fc1e48bc906d63aac0c48eb702aa3a62484c5ff19b203dc30281db1d9a3ca41658ef11d3603dc78486010c0a0b2c77889090bfe38e439687271e1e3c2ca5a878c99e732a40dd8be699df390c66c87cb0bfe03dc6758bf30c0233bc679864705963c3c7788e9bb04e589a721ce430f9a067475d4e439c7a180474d8e43069633ba721ccd90d121ccc2ff834b1c860dac2c84e9b8f4e38f210ec6010c0a08740fd4e43998a2fcc67592df0f9621d467988e72a0138f678880f71e0e0f241a580f71c7a1cd434583811e0e390c34186890cfa28149474e3d8e6a3c1c30087271c79390e026804f1c853a4e35f86ec9d1f3a9c749833b1d553a2e1e482b49d073c24772833b1d393a0675b8e45a8623aca71ec32b065a22440a98e4284031804302828303fe08041e38ee503ce03dc784834b19de38f411985ff1c720cec74e83350e6a1c9cbb1887510863a047228cd9189a0b0434f824f036e054c1974e818c02181414181ff04020f1c77285ff03ce38e4aca8e3c9c930d2c0dd8ecc84031804302828303fe0804724828301ee0f34784833b1d763a740aac1552c5139261418e491d020f3475d8ef72a4e0a3473a4e8185061a2c39a96489c931804302828303fe0802721ce9b06763b8a71ecb8303ce31f2299c5ff0c0232ac6578647195103de07b87870f9e14ca225c07f01020d7207bc0f70bfe4cdc07b844b2ab92aee0b0835d00f2467a225cabb19b203dc74387870c0201ec040844b0f960bac8cf8e0b2b3e390a55dc0f71d0e1e1c3008abb1c8a38f403d8443233e382e7058ebe9c7b557407b4abb81ee17fc99b87d1157638f415f83490c0217fc71c930d125e22141ee4e3d81ee1e1c341867d2af21c3255dcabb1d0e1e1c07b955d24b2382e75986271d8d2aee07b955d00f6467c75f453382d6179caa98ec684030f3477240f7840203dc18d957681ef080407b83490bfe2aec6a4853302320c7467582ef0f961f3c71f8e2b0b3e1d0478f830c8a671e242ff8abb1a92180471c8af11d0e1e1c96b95850402)) (q (ReplayFast.packedGroup 6 0x1cb4341868b0cfa180430287271d6a567c386984304f626a498095a11d2a051c412828302fa3b1475c956d0f4e1e341cb830106b220d40fc8eb28aeb39fc025803f01d2023c2ba81471d023a522bac04b0c06181401f808f005e03a473f8ec10aea039c75a81171d035684751817923563b1208bc7330e6a045c73ed7911d7115d6afd8ec71cd23ac410780351d8210fc73e926f119e12a4ab68ec51cfe10fc76185c90a5a15d273ec5ff00924cdc75f4e738e5a1c9c2b3878c9cd339a439687272ada1e32734d57706363ae2724c3252ac11c262ff86010e1249f229ec5170a79390e2ff860308110aee07882ba9c7303c40b1819894f717e4344873314f638e472195930b21391634d873d2481390e39685ff0c061c9c72998412ada3ae4c2b961f0f1938e653d8e389c7b01a40d14e39a5764a022fac5f525a13786026810d18b529ee2fc957914f5363e73f8ec502fa394a53dc5f914f6353eaae85e724b129ee2fc956d017617e434186890bfe29ec99b84e094f73b047618a7b0bf21cb439986010e4e47bc75f84bf1a9e316c08685651d2a150c6f08d8f1c163a1c3c64d8f8bfe500a6a7cd4f1cfe394c0be96d89a9f17e40838d8e94f73b0476180bb0d061a2402680511a9e3a542708a7b1d7d363eaae807f024d353e3968733009a01442b24d3580964fc267ac4a30b5d33beb3891a099d71e9c3e84cbd8602463a655c4a321c90e56025839499531804301960c98b7181430180392fd12bc610c829f2469242610994a48fcb0a849b346698fd21fdc06345f9a90e3af2196c7350e4e6074196946c8a67023c05841e9844e1c1c33241c3840e0cec0f44155857a20bc15c40f9874e317207bcc4b247d033e0e1815501f2033c07b86010c0a14cc0fd821d00f201f457887cf03420e9462d8b5e8a67033c1cc86830d1614ccc2682bd0bf2070c07c80f70e6a0e94100897916be0e0c1a595a11d320cfc77045f98d061a2c2eac04b009e0af2299c0f90746033a0e1c0f9019e0e8c0e1984d019d070e06783990d061a2c30081c311220ad4c23939b01f2033c1cd8668838703dc39a97e70602055407c80cf07321cb4341868b0cfa1c9c197853327360e6c5288669056a09ec10e85d515e21c342fc81c30f1919a62ff8d8f02aa366c39e869b0c022e0c15f82d71b32191c35f86ed242e5fd2299c0f70e6a1c9c197832b02aa033c1cc86830d1614cc027882f05720e541c183928a6703dc39a8727065e0cac0aa80cf07321a0c34582b5057a012c4844201874a0e6c5c4415599b203e40678155040214cc1c396688a6703e40678d350c0a33642ff81db019e03e407b83a50a66392459845338bfe2f22100c0f9019e0e6407b868b0e6a17fc302837b1b1e303c1d18c7d0402076c7248cc484031a0c34587350e4e56ac195984705690556067839b01f31f9433480cf07321a0c3458533105e080463682bd146203dc57882d7180e611c07c85ff1a9203dc39a872702a903e6c2387350e4e03e439a8909872a4b541c947e58cd214cc38387d102d634ba334c53319b219a43f2853319b2611c60380cf07321a0c345882f040231b415e8a310bfe352407b87350e4e3b740dd8f17197a1e9c1978f3b27460e54734817b1d5d1f963008d4f0bfe35243238caa8a671a0c299860101ee033c2ea860507321a2c1008c6d056a07ec03e80790fca60a407b80cf0a6617543f286010d060e64345820118da0ad430281fb00fa01e41e895968bab3c3c1e88f048a67033c1cc86830d16087415a8c6d0403033c1d48b74819f18040678d4f0bfe35242ea86451212355434d930d1256239c10082bf0e0e3a4c6a94201840217fc0678d49121235542ea8645261a24ac47495c9036e24b440b8a310d121ccc345867d04f6028c299811919c25cbc0c34533819e1a2c33e85ff1a9224246aa85d50c8a4c3449588e92b9206dc100827b014624bc442892d102e03dc39a8727236a32f41eb83071952061a100c0cf146217fc6a489091aaa17543228201261a24ac47495c9036e03dc39a8727180e505465e832f0d161a0c334821d0a660b0463682b7072a33bc5ba45338bfe033c6a489090a663552484c2010baa033c2ff8d490c0a336460397f30cd233ac77b89091d9533ae66c80cf180e0b2c655c7cb1aa519a63838e9a8403175406785ff1a9203dc39a86050e4e19a41008d5519b2301cbf9815586560552100c6450c02353c2ff8d490e7a5e0c0db8201057e1c1c6a986bf28d519a6067867d0b2628bc51886830d123c44940928f0791175630080cf1a9e17fc6a48cab0c8e354c3e787cb1a8635542cf85ff019e35246aa873d0d361cb407b87270c02353c3c685670c8e354c3cf892d125e1f7c44286830cfa167c2ea866907b132ae06785ff1a923c846758d5519b2301c78b8cab1dba24260dd8909197932ae66c85ff0c0a60740ed838719560f1a675c0f70e5a1a0c33e87270f2a33ac2e387d11d8e1e340b191ed25a21c32675c0cf19523cec2ec8d429953169469742018bfe352407b868b0e6a19f439382790656301c0aad2d9197903e61978396819f033c0aa80f7040203e43e78af12ab258a475b40f9840217fc71e8155019e03e415f834b07b221fc3ed8ceb070a1f3c74d8af0905f1804302821903f5080671e80cf0bfe08040aa882f0e5a03dc39387d10e0e) (q (ReplayFast.packedGroup 6 0x68c7e948338e963482417c6b904f520a62fb87d595722c542d28a05281a24a442d87472d5d17de5178ab902d61f5458a87d10e7e17dcc2247d582d628bc038806f007200fc03a815b0f962bbc58781a30e4a1ad43ea87a7096e12e422f85108fab1d3401d803d2306045c5279663135d1c965878ae300de00fc03a8a710a260fcc275909e8bef5a8c52782f50bed1c261c392fa8bef0c0467983490e7e36444bc45f1a09a14bc7e745ed9482056c52545e5943a056c51545db8712045a2b7c69b0d46267227bc06f002610662e080d287eb0e1497d43df8bf623ec41e9324869b1ac43a5960e864f00e401f84f683db0fcc8b641eb8d2a1e5a0adc74f2ee9045e11a86b72b350306027804b0d1a1a1415e40a788865d72045d1f3281207da02cc3ad073e31f202bd44f0e9a57b2029c25d273100460088053033a3a52029c0111d2a015c08283ed0d1219f42f28ea101c239acafd85f1095d004600880590bca014a02cc05700b2036c08283ed0d121ccc33e84af291e164202cc01100ae036c344873300b250fca478cd92f6a16ba02cc10507da19f4beb8053833a004602b80a7022e3a8c08180570d121ccc0ad8ea300ae17fc302805b1cda037c0458eb528161c24758882f197a041475f83df1d8e014c02c80371d66382c0d280110faa226c41994b7018207aa08bc057022e39b406f8e7d1d69045e08b88891d81045e02b80e101ce39b475a805b072a045a0adc0231351029e76080e101ce39b475a85331d71016e01c86050c0634d202bc34d01c60fd42b7815b0b6e32a402b8efb1d2e038c78185431d6a036cac880e301ba39c406d810507da3a14c158177014e3aa4ae384bb2681015e0ad856f0b6e32a41fa834d01ba036c08283ed0bfe180438485db00ae20bc8cf8e951cda3b0c7638eb31c163afc19f85431d76386c150957326ce55f4c2040578bb60fd41a680dd01b6015c578919f1cd9015e2ed815b0e1215bc2db8ca907ea015c02d805901b604142f6919f1d863acc7058ebf07be150c20c83271132002c0f645ed8bb60fd406d919f1d29176e0ad87090ade0cb22dbc72d0e661c942b2432d8e4e1cb43c6415b8ade0fd41a680e301ba039406d81050e6a1c9c7608ea11cf23bfc7978af11dd6467c786833b0342056c746832d065e14bc76b8307196915be1a6856f01ca3b04071977d1dfd15be06d83f5263a11441fa834d01c6037406d8e6d1d6a1354385851087eb0d341fa85dd01ca17dc76043f5869a0394396873307ea15942db88290bce3b021fac34d07ea176c2f688710ade179474a48718bca3b0a2f6c10507da1a2433e85ed096d15be2e380e301ba015c02d81050bfe18042f28e6d1d6a3afc3848af107be150c70584191b7a386c43883f3119615ba2edc3f5069a039408283ed0d1219f42598ec11d423cb479785430bb63cbc0828f310bc3120c2948daa87eb0d3406e80e50c02180c654842b09ba39e21a6ce4f069a39842f08e5301b604141f686890cfa52d42ed85e51cca12dc7338e6308fa14a40708e4b2b5e2e341fa8e508e4b1114ab745e1869a398430086030e4a32a42f0842a8e4b0d3473094b51ca618043019259084a55bc2f0c4dd1cc6038472543f581b6062c0c48e5d1c962f2c26e8e6301ae039c1508e58869b0d3408283df1c9e394c02b83ed1a9e392c7218e6301ce39645788e571c9a1c942e385db0bc2399c72f8e6508fa150c1fa4e4d9c9a393c08283ed0e6a1c9c0b08163065a396c72f8e55065e0c1cac747258e4a394a721ce530bca06726a7ce5301b6038406f8e631cb217940d187090e5a1c9c0b081630f190d367278e53069a150c73285e11ca6056c392c0db03410d3608283df069a398c729815b00ae036c0828d4f1cce1c9497e8e649a9f056cade434d9ca6036c0ad834c997b133c4144bcb89a220a253dc10507da2f2c3138ec893530c842c848298c02180c30a470988a61c223f7d699026d1f962ff86051dbe502c96b45f99d0e3b7a2bac507304d04162fc8d4f14f617e42ff86031cda587c08241e98bfe18040f441b982f63a8a082d5791d8e39a4758820f006a012c01f86010c0a3b0421f85752ada3b0c0dc8eb52b3e39cc07387e51052223474a81052446023cc21953f1d6632f4a2947e581ce0e5475187f3115e1fbc3f28ec48fdf17fc30195810812394c238808904ad1f96ab68ec30b9213d423884812bf6394a0dcd56d0e5a1c9c3c685750096180c302803f1d821f940728e53011e00bc0828e952ada3b0c7348eb115e23acc0d280ed1d8e10fc11291dd08863afc2a181b88fcb39a47588af11d66069407685752ada3b0c1ca8ec71d8210fc1078035009600fc34587350c0a180c3f28e53011e00bc0828e9502961fbc19f833b1d763adc15082251d220ba41c088358f8a0f223f2ceb3008e3b1c760843f1d62083c01a87e50fce20e441a8eb71d663b1c10785ff266e054c70594891d2920d6763843f1d62083c7598047006a1f943f3883901460694345822523ba110c75f94811c860a0c748953105c11f96ab68ec30296561a2bacec71d8210fc73f85751ca6039441a87e5029a053c75b90f31d851f967348eb115e23acc0d28ec7041e00d401f92ff15e23acc076804b012e568474a87ef067e1f9475d48359d8215d472980e51cfe3b1c21f8e691d62083c01a804b007e) (ReplayFast.packedGroup 6 0x28943ad97c48a9b07ac4d183030b264e7c49488611246456c291813f0a9a269a291c13f0dce4b744c08985074e602c72281df1c990c0e4d18ab303d601c401d803f00e60c0c29192dd0ce226041f994330b42402c183835d2225148e4d18303027e148c4c089a7293e248c8ad854da4962612291c303134600e401f86650a461532332c30303d62acc01d803f07e6168480586651053047c4fe466595660c0c99d892322b600ec01f81eb07e616848059433027e01c4039924b06ba277c18391128a9b04fc2a68a69293e248c8ad86648ce34b74948898a8ccb492c505463b8d821bb22a6c039007e26044f185238d72118c25b430383d62acc038806f007a00fc1818a010f9a27c40d18599263e42e43c2882886070c0c4d18d3503d6148c4d68b0714561d9436f8ab3027e1d6c1d39211127224dc47488613016077cb6a863d257229b2291cab300e201bc01d803f0a461f343c2878703463fe41a58a19023e2262291c74906061d9436f8601134634d40f58ab300e201bc01c8015002e00fc03980750c760d743c687cd0afa153421087390a220bfc25c835f0bb632f44c2898b13320d2c1f984eb221d0c0e4d18d3503d6181c559807100de00ec03980750cca0c0c4fc8aff023e1f3444d8ad48607268c09f8039007a0c0c4c08a01046a1adc2ed827b13c20afc1d080f68607390c09f8757134634d455981eb0e8600ec1818b0714961a4c32383a105e219c433a888f0c1a149c2919012860704fc363875713462acc0f587430bf601c401c803d00e60d741818647134e289411a86b71caa09ea181cab3027e1e4401d803d007e39748098ff1201a3ffc291834b0606245450383a10ce9397608f8ab29c87268c69a81eb156601c401d803f00e60d7c1ae8e5d0bb632f472189849cbb00ec01f8b071456390e323834b22363df488a4d35a5ba1f2c4d649a383d6268c69a81bb04922acc3e58fec9a6b268c0f581bb0bd22acc3a185fb027e1e44038803b007a00fc039835d144a1d6c1a593c91fd6149c8664a9ba2b6215a2f4c249156604fc3d5806f007600f401f80730dce0b2c17590c521823fa4298852f219643243d385e90fa1268e12481eb00de01cc4d18a011a6a0bac4fe82cb1c862a6a728c07100de1e9c0d1906c9c8727f4559806f007e01d423883f30f9a27c428984eb220134d64d187cb14012a6e69089e2934707ac5598743027e4e34491915b2f72277a0f5cab3027e00f401f81eb13ea056c30d874b0c4220cc50089fd0c8a260439f86c12a2107ae09f8039007a39440f5899d153608d436089a315da1adc13d82bf2b8228724d1c13f1c86527a0f5cab30e8e04fc01e803f02b61d2c31086230d62194c4198d351316268c4d685a1260a07aa728c13f1ca239740ad8e4f2b5228aa72ece5115da39747288aed1a42298c55985c700e201bc01d80390346047c0548f409cbb1f345674e5b827e00f401f815b0e96188472786451cb1394601e803f1c3a24ac47688e71ca239743a586230d62396a72ece51027e2bacad48a1c9cb71e541248ab3027e00f401f86bb1cb61d2c31085a10c8a39645344e51807e186c7288a1c9cb71a0433d8795049204fc037803d007e01cc17586bb0e96188432986451cb2491c57b839925ca246272cc6c1245120ce01e803f1065395e9f992cd22d91f765598a6d07e626b40378039007e1f740548a011ef20e4c17a97e723763d6a728c13f074e1a8c70e8741125249044308ae93016077c9694e4f807e2bb430d8b069a6b00f401f8a9b0c36188c35989a695672acc09f803d007e284c550861b0e962aac31086230c8a1acc4c986c1245248549254ab3942639445098e4f126e24d442d91751566264c72c8e57146d2ace69a979d156534d696f8d3503760bbc3a294649cb3176c9868ab29caf04fc01c803d25be264c11a92dd15561b0434997fb1566045c35b838b04f627b472ac2bf2b813946bdc813e9c9f248c8ad813f2f72284a726c9a725a6268a725d7c7027d34d64f68a371a6a4bea721c92322b6492c50e4a9b953626726a7d5c11455348635a8039007e348269ac9ed070e28da690c4630b5a12da679c7a71efd32f652385db134d32a615c91f305652f2e022934895e30e948be4a9ba5ba2baa54bc6910d361a54b078aea947b4ddc3ce49a99fc63d840bb904c92c30e7c842495b874a425a2fbd0452872408209fc13f0bed0fc639f83f089ef15f4839413f89ee01d4038806f033216d454d813f0f8a1f042e0858315562acc53b85110b3e13a4858413f89ee01c4037819912b601c401d8039002a16fc54b813f142604d499848fb8d2a4602414c03b007e21c22f8cfe52d76413a27bc0710b6a01d42df857d0f8a1f04038806f0dc616d40cd803b003201cc03a8829047e0f0c27b85bf0b820ae4288842305d60fd42f88a7d2bfa27c22f8c03b007e16642f8858310e3428cb3d8fe48be31b8c01d803912424bac39a85f12b7621c42d78fe4905301c4037819b007600e400a801302ea20a42cc92eb0be221c473f8fe50b5e5b741c9940090e305dc2978f60905300ec51e896102de17c4975472582de4e522fbc07100de00ec55c85f710525ac443898450e4a1f34571889b834622662cc8fe48e4b056c577807100de16ac2d681a30e4921c655c96b102b62bbc502807100de00ec01e81bb0f9a)))) (q (q (ReplayFast.packedGroup 6 0xf403986b904720ba413d45278e3a0eac29383050cca0fd417a97e706921e5c39f8a130c46264a3cbc3050d82440ca7989848ccb1f742d387dd0cca1d041828695007a5cd43cb92af12462884509915b2c76484450e871907e64e023eec30514b2282c3a9c73f2e551c7618281171376270c99d892322b6492c4db4527860a045c38e89bb138626e499d892322b6149a38ec3050e3a28dc4378a070e7e5f3a38ec3050d2a187a332c30513be27b439f97388c3f0edc44d4527aff226da182c88f007e186c30f8527060a045c33289b312fa272c0dd811712fa1e5401c803d072e3da2332c5270cca2674986892322b649144c246658c3e199438e89ed1c3a248c8ad924514391c7618280a9261a248c8ad92451256210c182822d0d4209540dd89de8c3f149c1828471022e019430f871d128225f238ec527060a11c4032861f0d421b3c38e899d148208b44a7471d8a4e0c1423880650c3e1a8439e871d261e261a38ec73d25164c34491915b248a281a032c065002a004c00c87528c3f199408b89c305ea5f9c1a483050c3e26748a880a90e1e45ca30fc3ab05ea5f9c1a4866525d20b044c94527807600f4293874d0c3e0e148c1461f8a4e00fc69583050d42045c30f89b914821b3c1d5873d2a821d6c503461f807e34ac18286a1022e4bc444d89cb2ff626da293c6650c3e149c3679309060a1a84aa0875b1425187e3a089ec8a4f199408b89c2860b199444c8305111e29644c98527022e0eac4e145278a4e045c01e803f0e3a1a6c4e18aa10c3e1f743228aa5247e24e4476931114251c764f6874113164e1438e498b822e1d5c4e18aa52a42180436995bb146d10763698f74860b22643328117007a00fc44785272972265c4dd8a6313160eac39e869b060a0e1420e8a32932f00f401f8527297200e44c989972cb6599cb654997870a265c33786670d36290443c8a1c932f045c4e18aa1262628da44dc23330012266332889b1131253e1db91f69283272c4dc89b70e7a5bea44dc74d14b2176c550873d022e270c16083ab25164ba451b834905ea5f9a44cc665022e270c4f686cf05825704509488f8cca2aaa38ec117007200fc9eb920f13761b34b6689be8ccb1c74332873f022e26dc1d58073002e07dc01f861b25a62874510869b262e1e5a427c03f0c361f3c986945b159d1c765128665822e1c7433289d28e3b199438e47dd807a00fcbb9471d8e7e045c039801703ee4b4c4e7803f0c36272c34d83a72481199692285e9926a1f6c634454d83ce602a293c6ab0d5a262a291c03f0c364b4c574430d909e5cd2181c3f30b42395a0f5c1750aad04fe575834d14d104768c8915b07721c6a08bc13f023a07ac96e83f5022e0c0c5158b071496492c49a9175225e25d2181c11d03d60fd496e874d156604fc39f8a970606291cac68a24860707ac96e811d0e9a2a5c09f83f5261600fc6958ab3060624ac49188a122b6492c908923f143a1d645108a17262e5b542de8a0b2d6a2832182c03b007a596c19482bf06924ba2181c73f2fe9045e0f5811d0716045a0f5c1eb023a2acc09f83030e861cfc2f283050bda1c2417a8e4f2fce0d243114305827e17941d3972d2b9a1b044818e4f1cb61f2c5754303823a04fc29382f5261607ac293852303d6149c176811d05ea1534181806f007600f401f80730f960bac33282cb0bd20c142f2830d065243bc3c3860b21f10c162a6815b023a2acc09f803b007a5cb43118a4106920ca469083048ccb04743e5813f0cca19c6b968a248a470bb408e82f50a9a2acc09f86c10d9a1b1c332871d0a46285c5128a0d25322882332c2f50f96291a291c523027d15361818ab3027e28ac52592c32e5a1c7436086cd0d8e2b245838a8d25322bfa293c13f03d60474bf383490e9a5bfc181830d0c460e9c3ad8039007e149c2a68b072d9a2a3436696f48c470e9c16592b12495176e01e803f0d62188a2a6c11d0e9a00f401f87dd15da1e1c3104527827e2acc08e874d2dfe0c0c18692a102b61c246908a41060b0c145194523a5be4a7449e88de861b2acc2f28a2b060a34845054305807200fc1f980a90b4633ca181c11d027e4e34497888506060c14bf3834926c2253a182c11d156604fc17682f5140e0e84b9143039c964e320f5c11d027e26140f589ad15661cfca81898705ea5f9c1a48d91128107ae09f811d130a1d6c559879100de00ec01f80750f2a056c384899d130e17ec3a182f31a6a269c349924b127224dc45089150a2e265c69085bd1316263428683f309ce5a042929008823b2acc0f589a306060c1408e8981135a01c4037803b007e34842d5898b03460fcc08f8fdc837f4ac43d9411d846a0c1418189a303d604fc0388039007a01cc1ae85230a9a24e449b8935127a23a442d8861110a047451586b70bb609ec50382bf07420f6208ed175023a28042ed89e1225e252208ec13f0eb61a4c3608ab30e8617ec3c88283007200f401f82ef0696602cbca830d0a4e0474866860d1ee606fc07195c08a474b742918b068a9b04fc9258a2b0a471e9c08b43058606164c4d18ab303d61d0c09f869b273e24a4491886122b6148c2a686652496277c182928514410c1618296d514150c169cf892911722acc3a185fb027e1e441f994332fa248743228a0d0842285c3ac85170a7a0c1448a4665827e) (q (ReplayFast.packedGroup 6 0x1a7c00b807322760f4c08b8017003200fc039807503f210944e790e10c4e44ca144c117007a00fc322860b2d210a16037853b022e01cc26182e50da201d434f84710a1a17b401f8485051203143a28285045a0b0478091011dfa590c4958308850b130c29d8305134e0a144d644858e1214ec2738796861300f403780750a761a7c238850d218e17b401d8ff706120c1424284830f3e25d23a2c117007600e400b803d1e8e3dac7b88307051a3db2144c06f0a76045c03984c305ca1b4422d80750d3e11c4286801301aa17b4182803b007200f401f8fc11e7e3ea47c182891f6e1314242824b061222949d089ac89871c2429d84c30e8a1e5e27285b515b51d1629d84c30bda01bc03a869f08e21434009811701aa01c401d80730f2e1d147c1830706ba3eea3a2c4c30a761d123cbc53b00de01d434f84710a1a004c08b80d5007a3ea43a2c0c512d9130e03780750a761a7c238850d0026045c06a8305007a139c14284c31f5203144ba44c38a76130c08b806f007601cc17482c51fed130e2f6853b022e01bc039830709860ba416290e88987130c29d8305022e01bc03982e9058a20cc57687870c164422261c53b022e01bc01f807305d20b1488042858d2e17b43c78741050a1e62144c039007e3f042418f3e850b139c34b86d108b601bc03a853b0d3e11c428687090026045c06a801700e624ac49188a911ce1bbc37586450512130c73b840d2e2a5a5c14281f91f5d0a262738697022e005c0398289051a5c540fb8ee88e13056c18287d48d3f17040ad853b0d3e16cc571469f860a171c3e84671831e406a2f6c15b140a1eec08b89b312920ea4009806f01a214ec4fe82c500e60ba40ad8a0500e23ed406289e720de16ec0d045e58722596a29dc15b0a761f14502453b860a056c29d87c5162914ee01f861b02b6045c038806f007201cc03a87c5019e276c9598ab90bca29c4355884f0a76248c4d791912b8a118c52791d10dee12ca2f2c15b00e601c40378075007e186c959869b022e276c0678741060616844d7879f1256248c45091910f9e57145718a4f2e2e493c548453b8e8260ca23cc1172f2e0b144be43d383ee3ff21d7c233075d0c163e08304861f00ec01c92f8860b1f34038806f007600e401e81a3061e0c147e98f4f02fa1f7482f430f82b61f34038806f0346045c4ed803b007226bcc1f82c11faa3d4c836817d0f4e41d2182c15b060a28143e5886e860b056c3e6807100de068c08b89db007600f403987cb161e0ba4162922f1faa293c18383d28527079c8ca415b8f2e1b3c1d5830f058a056c119889882b71e5c18782c50756045c037807305260ba44a786cf060a1eac01e803f02b61c2443785ed130e0f1c50390c321f64914305951282b71e5c18782c5022e01bc039829305d2253c367803d02b6596c917888f0d3d056e0ad8797061e0b1436789812b8226120adc30f0d321e5c11682c5022e01bc039829305d2253c3678791007200f401f853b21823dbc8778ef30f9a056c0dd860b2b32116423c89e30d6a394425b415b929e0c3c0ad830513ea56a42f2453b8f2e0c3c16283ab022e01bc039829305d2253c182869f0a7619c42f6469f8f2e0c3c16283ab022e01bc039829305d2253c4f0867180e201bc01d80390f4e1f340d1931b06d658e229dc30f0f2e0eacad3883d07bf456cbd7430f822e01bc039829305d2253c0ad87970d9e1e4401c803d007e2bac1878a470e1248bc4fe89a7045a1a7c0dd97971ece431486083df0f4e1e9423c8459096e29a2187c94f02b60a4c57587490f2e19c44fe87452b8a0bc443a887307ea23a445c885b0e321d54555882928460c3c1a4853b245a34845344671929e0a4c3cb86cf10de19c44d349938d260eac367927b242a48fa4c5c03d007e583c31086912b9d253e1828293160e1e5c16283ab07b221f4be68a2a87eb0bc49c54293860a1e5c1d583f5045a1b3c160894f2dee24e442582930f96077c9698aff03ce28aa4a7c3050eb61f2c515494185820eac62596f687eb1e5c36783050f9626b435683f5046621e451543f58f2e1b3c1828039007a292c11c83f504f6280415f8d4e9137047c7f24899a8f60f62447d5c1140d1e5e182811713ae1f2c3cb8117060a275c4e986c110de25f444c8387111d226608b830513ae1e5c437897d13a61b043a6803b007a460c447c9b72e5a26e2437c11700de01cc1c582e92cb51f763d390628f2f045c3cb89d3060a1f2c4eb4797822e270c373811713660c144eb815b139601bc01d803d007e01cc174879712fa06ec16590c521823fa43d3853121951e5e08b806f00e61b9c174830513ae1b0401c803d0d6e48bc13d89b9045621e44db453b8c8a182c3c685670a751c7601e803f2d11149e35c8695007200f401f82772cce0afc25b84b30b26138c3189734860b1c74293886f060a045c3cb89c3137226dc1d9972a8f2f1c7418286950f2e187c50347978a4e21bc3cb83048e3b149c43783050dce199438e87dd130a1e5e162879690df1cec39f873d0bb62a823eec3050e3a0b0c11685270d2a1b0401c803f0f2e0eac9c686332dc6490449584e30eaa2884a6393dc8f2f149c18286950d8200e401f9245077a24e495788e70b2658bc377471d860a1b9c29386650d82045c4e189b712fa1cfc3ad83a72dc5199608b806f0072) (ReplayFast.packedGroup 6 0x19c00d801f004201b41c491a12a664754201452380a2013451c85c508f3146423c450d8772495c49a917529b913464ac8a8f13d2184c3e58a89075a5ebc49a893d22ea22141ec82cb131e0e24bfb8a348987184c357874f003e0084035806d268a0444242c40303aa09bc8ea43d394fe17141e98a9c88f711eca4b8a3f113e266a23dc3870c2511e63b3856487a71464028804d0ece0f4c2b2441580ce006c8d043d380d2019c010806b00da105423c8a61080611ec95e83f30b460f4a23dc785268911e63a48067004201b435a84631b9e541c8ea8785095e4cf4088441580d2019c028804b15c216940cd980d1f490f4e028804b22723f0c25f9134869b137c26c868e865f0e4c1cb836f064f1d34197432396fe2ddc2cd8b86861f1d348c7430982ae5e32182d20309be18da144c8ab1219026626680d701a6144428580990db21e02004c7f9112e03240048414850b1a4c34a8d4682b700c406e87d8827f1344069413992625eba08bc7730efe045202bc15f00ad01d600996df29ad01ce36188e71152139c6814071851e0a3486f406f9f723ec41458fbe80cb1a6411682c3049d00fe11896d2807b1ae411d80ad04f500ee0a58138807313ac2738d6a803314fc3898536802f1b7cb0d953b2c750056353865b0c5d004e14480190e9a045c01e803f002626e44db8015139652e43108d2b0d4e0c244be89d325be194c43a89cf11ce1afc4c540158512045c00989b9136e04fc39e830f13a65fd44919191225e2512009c30f022e01bc1448071007600e400a8013078a005c4a9819902ea593a00bc017058a019200bc017027e006401f89a7144a34acaca8aea80cb0e7409f823300321d3454b8305261a1e6438a873f2ec621d44738aab15421b144c540178512005c1ce83a3140d005e03a8117027e0194144801700e6056c520873d03ee0c3c52386c52a2219147fe8284861f1f14032415b80ea08b4160813f022e005c039815b060a4c3457581f7143a0ebc29143058032248c4979191110a0d841ea82ed06925f9a0adc22d027e1a8c00c815b29e61e641a489232fce4644176836082b701d409f873f0e7a2a8203ac15b073a01d20adc03d007e00643a686210c8a52e435385db045a0b0409f86a305121e3c5238a330d8a262ca8889050e221f6c41f88fd08f61e7203ac03d007e0064a5c86a7027e01d40ad96a31449056e01e803f00321d34310864529721a9c38a976310ea194c4768a2526222bda03ac03d007e00643a686210c8a0b04187813e80cb0a2409f80190e9a056c08b803d007e276c527839d064611c403a89af05820c1457780650c422c3c322830f8d8a262ca8889050e2a5d9203ac15b003201c4037803f00e601d4695830e8647056c00c874d00e201bc039807514e2176c187d2b3060b04fc144815b149e045c4ed9595145d0a2609f80190e9a00ec01e9183070a056c14489af0d46045c4ed830514e2169c42c884312561e72182c30f05120c1401c803f2d9a0c9c3e8430f82b60a24548801300de045c06a801913b61d3401d803d23060e144d782c1307e01c44bc8199018a3e52184c1172f2e11e44d3428980321d3401d803d23060e141448117061225f43e2979686130a2400c874d007600f48c18385058a0b043e289a685131d8c00c806f00e21d3401d803d2306066408b8385307e00e47a98fd51d6a0c3c0be93ad0b0e41d209fc305064629b400c813f0e9a00ec01e9183070a26b4054811713ae0b04184807100de00e40cc8f52827f0a241828a4b145601cc08b801703ee275c0ad8b15075e2bfc7fe865325a604fc5834289860a045c4eb815b162a0b14144430980320d34182815b162a00fc6958308869b045cc1f4323860a056c58a80190e9a176c184c13f05131f14583413f860a045c4eb82c50dce045c037807305d20c145768693027e19141828a2b022e275cb378905121e45d444282890692511c4ba4289860a045c4eb801925c25f9a09fc305145601cc08b801703ee275c0ad8b151ffa2bfc32381e721b100661828117002e01cc29d8709003204fc3228289160e29b438e8aed0c8e0f4c57f428980320a2434f8a530a7629a408b89bb0d2a17b4a4f892b11ce592c2748a5f0f8e1c22144c13f0c8a045c29d87090d3e17b438e84850ade0a244d3897d131a527c49587c711ce5e944cc42898bda1d0408b853b0e121a7c14489d3137e1b0c31984e90f8e271a144c13f0c8a1c742f68289058608b434f949f1256550c4258a8127b22592144c485027e191438e811700de01cc29d82e90bda0c1401e8aeb2f2e0e5c191413f8a7600642f68289061229a424289a7108204fa184c289003217b4182830914da12144d68841069a2bb2242c11700de01cc29d82e9060a19942f243099a02527a144c1170a76006434f85ed060a275c4e989bf13761d04361951112fa19941c88526850b29143238a4080331a7c08b8019137e14ec54386c5060a2a3435085ed02b6527c162892b11ce1bbc2758a7d02d629da00cc285022e14ec4e986c30bda0c144eb874109ce0064319897c8033045c29d828513a6139c361830513ae1a8422d806f00ea1a7c238850d0e1217b400b803d00e600649f7892b1152239c26086eb081a1914144969703f2273c31390bc803317b401d803d007e43448048307221e1e1c3848117007e))) (q (ReplayFast.packedGroup 6 0x55d227bc68126dd134635995a289871afc93d4495aaba473a242c74d29d511ee3ac8cec882b1a64a7d4411ad1e41d2207c3a72b990fd601b937084cf013c6c241eb8b2e4e4a0f2c3252f1d0786133883083431b5c27c86ab08c616b42de96cf095e0fb408294cf2bae13848f3933729e202c430941338fb645d4178949d0cde0d82098c7470a71010600996df2501007e0258051003e07ac020813108d2138443d86d70dba04cc0d08adf13aa2b143eb83c10f6a24dc49a893d117221848ba87db110a078458580c32cf229241c49189135507861e0859f03c21c549fd88c083c34cfc53584af07da14d455741a1803e01040988051009604cc23484e10dba1af443d81e10342272456b891b126a1f6c0f28ae12e6a169454e41e5957e246c49c88ed0eb20794568847b0c2627cc1fa8a3f071232544cd41e5aa12286a0d0c1e1003e01040988051009611a40f5802100da0794942893512761f6c3ef840f082212bc0d08acb2fc22ad2208c04102620794942893b0fbe5d3c52e97e114b5079602081e1003e04c4028804b08d2138436e8ac32f3224d43ed81e51602103e2cf973483cb010400f8051009604c423484e10dba2b0cbcc893911ce21ec4e881eb004201b4a4c8a67095e06860d0874f080d078600f804100a2012c23484e10dba1cec38781e115ae23fc49a893b0fb61f7c0f28b0103425d3c53341e59b262a9a0f0c715003e01040988051009604cc234887b03c22afc4e4891b078224dc43093fb143507863878041026223fc49d87df03c20794ba78a5c83cb1c3c02088ff126a1f6c39d813103422b2c6c98a9883c31c3c028804b003e010447f893b0fbe11a443d81e12e9e553c4de41e18e1e007c02088ff12761f7c39d8131026611a40d0806900ce066c0f0816900a2013422a81e50b3e28b20f2d0ab2056150c2e741e180d2012cbf095b90b3e2ad20d0c01f00a2012c098846903d612d4020813310f601a4033801d00360134a8384150712066c0ba83cb098617da099c051009611a427086d710f607ac033801b12c6257c4a389710eb25e6449c893511ce1f6ca4c8957096a04cc4bb81a10e761c54a83938b12aa0e248d041a180a2012c23484e10dae25c4bcc893910f6251c473949912ae07ac25783ed126e22e44ae85990a6904ce6c9895c826316f400f40c38e921ea205ed2852826288a020c01f0b7a2b940208b170b3e007c24286e50dba01a4033804f0336078c834404180961214342804114e625ec0348067017a12540d095b8817b2b9405e85c9003e121436b8b130dca2774034806700d601b40d082e9058a13da05ec485003e1b5c58986e513ba01a4033806b03420ba416290708083007c24286dd160a1b5c58986e513ba24fc4bd8ae509d616f4566859d00a2013c020804b009a40e487191431f8e04c409981e503c2103c20880c30179121602580512672007a0f5c67b0cfe138200fc01f090a07ac5394485803e118c2ab8495162e1344242449580ce007400d87490d6a541c28691d4890b007c5498485092913462cf8ae4890b007c0288ae5152613a4589841d160a013c02585c5090a11e47e28fb10f0a189c7e441eb95261344572401f803e07ac231852687a70144025804d1f0a12fc81241eb8a460f4c0f5806900ce012c0cd8a5b0b3212147d24537831e409a293c06700360084036840707f1148e1e981eb003e00840368471080a139424a847100d2019cabf85230906068484f452380d2019c0d08f5e892b012c24a41eb803e0f4c010806d12b22a0c0f58a8f0a46101452a806900ce066cabf859d0a4b3d8c858847f88fe428a291c02100da118c35a93a68a1b5e4499e8175245e46820f5d7bb0a19007e1e9801f03d6256428689350fb6516c53c450da826283a0f5c01f07a6167c291850d07a607ac00f804b0b8a125428c85ff00a213a429289e513fe373c3b689ef02d227ec39f8757250a24d43ed934d13065ba422389b48a4b13a4028852714d61db42928a668a4f146435891d51b9e028c0b4939727b5148e1e981eb003e01a4028801d129604a44ae85970b8a148c27489710eda25ac292d4512509148e4a5811f201d14361e9801f0096166c27284959f8e1216034806700a212120f5c3d3003e013c02681eb0b3612544ac84e52072438c2e289510676445c3c48478890b0684c0641eb890a007400d849512ae118c0f5449587a6121400f859f0929130e1df83b9141112560348067003a006c025804d033605d498c448585ea17fc2e2874d0ece535a00fc3d3003e12145478495098629bc268c4e500d2019c0cd859d2161130e033801b0d6247549a791a0892b007c2428977149a0ee4547806900ce014402581a10792408a242c06700361abca4b91a123aa1abc309874d0bfe00842e2876729ae0c5c30e401f803e25dc2e28051009a14643b385650f0a130a00fc3d309a217fc00f86130e96121458584e90a1a1254028804f0eb21d5c5658b010ca6224a286c5670b8a11e6028804d08f11216501879100d2019c028804f003a012c02692d3160206842fe8757250a24d449d87df0b8a14643b385650e7204a455a856705da3f7c3a385cf0a4a244a00fc4d10a1a007c010806b00da1f44353861b090a0052286c3d300a201342938523023a143446b87cb13fe13a42e985c50ace11e2293c6af0e9e) (q (ReplayFast.packedGroup 6 0x5394623453985ea131e1c3837d2a6a14e21edc955189230043ad83a7242224dc43086e717de602c1a583db098e2f8c17182c521cd131e0ef8c3912aa31243ad83a7242224f4442893911521b04373823f12d23074274910b294e588c15984c701de538c88643db98022554624875b074e484449b886117de602c0ef834b187224f4442893911521b04373878707b608fc4b48c1d122e13a4898935f098f077c15982b501761b7c263862718850f6e4aa8c49074e1d6c908834b127a22145f182c507b525a611f86e516565a7c15a495592aa16d461c49658a325c0a4aac7c10f8a311c62294050b823074274859f1289253e4a789350fb6516c612495385e20d824a7d7b91801252642d943718011c7e236871e928b1744492879c926324c42cc85d111ae456c49fd413180124c627485bd1839157e2af97f892375bac63449178896529c288835d80ee0d72488c60308563c6a486cd531a2e13ac6a1486f845a537a23bc6c104620b2c1d095c310de51e4481847692030e9c3ad82f3081e469c491879c91fb08c4a3848e380fe4f0245bc69709d65daa352c6a52419113e22788a587ca101a02fd5d700bd227e022891f08664d1a2b9c14b0866150c2b946798d2e239c23b867891330e9c97b97b8901717fc3a587388fdf45748c440c7842a5f22003c6b30c5d0016102880b0fee031c00280070fdd225e0af9606912708fc15b488f9a6e4a64691486f84621b0416596fd2bc5217638a97f490b3575c05a484f87b24a2448b4841874a0f6240cc2c32c89204e05b80b90046506a3e4c77100ad185e3a0885c8c231a54a2497988bdb196c9f3453d86b24772253c09102e91226110835c849b0e84907893522ea1f6c3cd871522c905fe24484a70a7a16942d38a5702fe16d455b417f8c222a7c00c85b1152a00dc082846b243e191449c893510861f6c0bf89c1049a26449f396e913d6527c554424d806200d412682cb0bd905fe0bf8a108a7b16942d98a74894f1224253853d0bdb1f3c554453d806200cc34a879d125a205c0c344a7806200cc0c38819125e31a2244c7cd0b661222246c743094d122600c8a8b0b622b1c5148ab1091205ac1d393028913145c209875d126e230c2a4813512e511ae8a79225243d0fde09a846b23310946ba1887a834347acb1b417f877a17b200cc17f15fa00643e68ad2803300642cc8aa2803305fc57e81a1150a006440c88e30f962bd40c0c4e90ba100660c08ac100322a8a0c0c17f15fa122453285ad006200cc28c81811b9d00660d08a8504a22c0c01b80330ad200641fb88b6834305fc57e848914ca09445818037006616f45608759154615a400c88b722b623fc0d08af4830305a40c0448984a22c0c0bf8afd091224e43e58af52496287a244c17f15fa00c401b88a1091213ac3e58af484a305fc3e08afc82ff05fc4d086a3006200d442787991256210c12a822d139a08c45c1892322b622843088ae704a22a1401b810510b2123453286b108c64984b708a1f15ea492c581417f82fe2b4c01880330b3e061c40c892f28b62a8a0bfc17f17061844573934f13ee1d042d88ac1154631a42d2851726fe5a2a0bfc61115ce05fc4e6853d13ee4f9c322839d0466094454286d1102624ac49188e70f5e185c58187c915e9204e6348aa28a7b00d401987412b8a0bc4a39417f8a7a2e0c0bf89688c231a6c98692cd0c2105fe1cf8031006605bc0bf88131032464449791588a7b09445428031006614f44fb838505ea577cb50896902d22c0c9c88935102a05fa29ec0350e8214f4494885b28ce287a29ec741006e04143cc97f50d422bd4b748a64891b00c401b965084a314f453286a104a22bd401b8105006200d423485b315a6166c437892b124622844219191091a19dc12a89a1249e56245c18841139921be29e936d14c914f601b803310b22a8c39f886f0a7a21ca437c25115ea1b5c01b810510de1a8c4d091c3139a493c4208b8290df2a8c39f8859006e00cc3cf89290a7b22e429e85bd158121662d28aa28c2300d401b873d0c2109461288a650d2a00c401b85a70f3a24ac450848909d616cc5694251806e04141288b830d2a21644d094cd139a187c2e08b0290b300c401a823104aa210c495945f15450946128892b109e5fd2128c84f108623a422f8695006e041401a861115ce1ac49d589cd04a226848e886e11606287c1de973684a300c401a8250909f1cfc5514841a5ea287a009c0132a151c7e009871e801f004c00744678026119a41fc0132d0520f600996c49067004c81b482980264992402c0132b951ff600995be8ff3004c3fe44ff802613fa3eec01310091f6600995148fab004ca3a451b8026146a3dac013251d1e5e009932e8143004c0504781802624020cfc013033d1db600992a48e8b004c8d7473b802648c2232c01308c900be009802e8107004c041471d8b6a0f22388c5b5033917b60f3869e885f10bc2f647098daa37d234fd195244a4c0a332c7330e5e1ca44624633af6e5fd230ec01308a24a7a09bc149026d17b601a97de8bcb1a74b59430b8e820c2a2edc73f2655148e36b852289871a4c26141318b3204c2101c69b2ff508061d38200827f03bc09f4061840601822b7c6c1192114fe3a693bc8a771d349d6432b8e9a0caa29cc74d28d1149e04f91ca8a47117c488450d8d56) (ReplayFast.packedGroup 6 0x7e602385df0f12464c3dd8cd92ada1a0c34587350cfa1b9c98e81f90be616bcacf826504ce0c9c020827e857b16bc94040478bbe011a10ac04513810566226963c809301240229024808f464c3b8877d008e056413a948f0f7256ec1384159808e1eec3dc81590b8208d48c99341281209ac8e441598f721df43b8804702b21ae42c6873906de09c20acc7c923264c743c487c10f0a1b9c2f9808105d21eec0ac40478f72464c51b87b9008d056e3739193302a1dc43c4878500ae05662d7815a808f011c8c986e702b21ae40fcc4630b82605425941598f8216bc0ac416384d64a5a0acc0470f0a1e243b8877d0f821eec8c986e702b2020402b8a530e6e058c135825b05d21a3c0fc8a572b6e0af20fcd37513d5058e50e859082b326e4040825f0b1626844fd4089940242c2023c78523261e243b8877d02c6225c22688270afa05645318007266e5a5c088802d01021184a5681f9008e0f9435c86e705d2051423882490f76373c24d91a513ce08545088089010e41f405589f7258d298e231825e904f1134b358403000e0f8c12f47ffa07e411c820904904220fd2005c7ff001506f64fa8a132115002e4138121001603fc0de901694bf089c4b64a299452422a52ecf5f02fa42c252dd02b2136062c827407180e201ba512d4b5131d056e0ad931a87f341d45128fd4815b02b405783f8945328a48484a53864e294a52cc32504f5295e10c81b094a738341c84a4f84ba09b43474a4b9b4637946d184e71b8909f633e868b04f9291e1fc80b2948b41b4374908a94833d5cb158fd8946f09d413195d70d1e118c0594a338fea41440bc90b884e30454b8e425f84be09c2517c235273928ae35c84b494531ba4b1c415b8fea41f40ad8a0107a228960be8f52944705f47b241ab8356076a510c20116c20e845ba4a1f85960b145eb42739a8213a469140bf84e602fa50ec67f2d352866162884e93eb27d47ec49fbac2e52344fd49c1809227020a3c1471f9605247eb4a1793ca2e42509c6e72e0e13a466349e793ce039c0718f5e942300cc01a80311e85283e78a984307b528367d3902d031e4272505cfcb1fb6063c7c04a098d025f52503c60325c528160c5904294070b2c5944a01a0ea1ba485c49f9808a27e24ebc6e9212120ae16297e4808f011402345f78bee20ac7c8818f20291fd63fa8fe0866f0cdc80c49cb9396275a4ffc3670e7127f6105821120b9272e07389ca835b06b40ed89fb8c0a1ce23facfd50dd23f9a0add06b0dd2420a065c15b0fea032a023c049008e40ba4fcc04700863e1a4f7c04513dd182e305906093ef138c852843f0862524485649f5a0f20c1c82f49f180863e3a4f6c9ed1f9d27be0218f84828f05340a3901c92db012c4b649ed9f9606247c041a5834a070a4f5c4d72d2d27a619d835693cf3d4c072907093c73e5406e8f5293c3278c4f049e589d613a45c545378a6e3e824f1c0e501c23cf24f0cf5f01ba3e8229bc537212d277e3138c8c93b7012c074808293af46747f78fb68de7087c11283268de31bcc33386f093a725cc90749d1a61a1cf495a49cf8dbe5a724e6c241189e0ada4e5c0df1f41271e21891469387092c1ed49c180863e324dfc0df01c63cf24dec14f028e40a24bfc2cb058a25fa4ddc6ab2f0926e6359874b22e1058e0b19606936f1e1438649b58cfa1a242594215842a26d4109820521b526d610a90d3041243aa10ac207042a084486c46658aba19921fbc75907ed26ce7cc90430312407a4d7d2ed1fb120ae2fb818d03163e12002c28d00091786155939c81133d447a08f491eaa3d3c0a3833b040e0c1c41540878112021c7c84483890614a42f08b8d026a342a3f1c23125be1f8c20a46d183ce104c36849ad862a471a4d3c2310d4646e41b046eb85962f72243c69711ce228424397670dd5268e11a85ff0d661a3a4d0c74d2e01267e36f9406933b4f8c92246d1818a1b4493f95d310c619dc6444999843e09941754997829e05447eb498f8d121a0c270498dab661374b08498b88a6520a4c3c43f09e126163a68d12909f0e7442749838dbe586a4c0d2a907ad25f6a6e9177240125ee28b876127d525a60128968836306c40fd497997fe04d46164975a13e120c7af49738eb61d5c3ac8d3292db03b404147258b3a1c924b4c02305fd06b60d681da8c1f1d0c3074955807250746c44039807235742748d568bab1a0433d85d4929f1d94329977e8c1742743059092929341ec83083071fb50206040807d0af924fe305843b28c524c615584cd0d1d0f6e1ed8169126230e44aa8c490b622cac6178455180116ae3a682f5070e37ba1edc9311872253c60683db07322554624899f184a24fc62385ab0b661cec60e838724ae2fbc4a48936927f24fc6124931984a24c4623893f965617a449f49318b320f6c1cc895518922cac9dc8c2f12621f2c622493f92aa24fc624494f92aa0d7c1e483da922f42143e6819c898f0bdc0eb43db98020f6c62284c717de0bbc1a5895518920e9c3ad8c252d5a569442b44c7922e0bd43e7894f098e311a4a7cc3912aa253c624491792aa312460687cb188e24042cf87cf18710f6e60083db188e255462483a70ea6309229cd175225d0f6e3e68c0107b63034179895518921d6c360971b16550f6e61c8955189230043ad83a7242224d43ed83db0a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2842b38e351c8e384c7078d6c942f45dcb8749e397ce2d2c94d8c6c8b431a6c1ed45519af235b46c4454b972613945cf40719ace35640388d74896f16842cb8dca88c32e5c1818bc8843f365c1dc8bd08143087c56480a10af22a5c23086e70bfe180493e981d2a4616f408283ed0bfe3b0478a8a4a88c304141f686890cfa1e9c257444d8676344218bccaf16dd087e2de85bf1562154454b8ac90142015ca91821f04d609a41c48265062e1df48579373096d0c5e25a84b90efa1e141f1844d0221087e54b8ab1159202842bc8749215e1e943c2821f2416118450b80a115922a5c558855100ae15e43d287850e9242bc10f920b08c2548c2a59373062e4ff425b431780ae17c210fc21f062d12de98d89e3096e0e8401c446188c254e4bee80272ad2591a561d3290535118623084b493ff27fc1c844b7958612dc2748da888c31184b394ad38d2a4864a74429985320a8c3474acfa29a5ceca164ac98dce028422885bd2aa118c634a863129d12b1e36086bf179d028655880a0958713ac25b4ac19f3e40940c4904885570aac1a64abf822a05d41b794d695730da41e74ab78f4e16ba559c4a92c110ebe16283ae95631e9c54b4aab820a0fb4a58849b0a112a963589656954714646e74139875a04e2319c6c10c652a8610c922a93a31a6c4e849118c02244240cc699103111de34b8476953f025cbe04a918d2a5db2535c11314d505563418154943b1cbc02b41cf8cbe073a3fec6c527b91d3e3a793c4820300cc08046718e9a1ff225bcded09ce372a125d05d04963d52148d06f0ce23e52050c767014257d450e40a18dce2a5425b877d0f0a152c5488e390ece0a4454f80a119b2575254fc739022a29aa548c4b70f0a06740444a8d87460e745b04a8b875a3aea02cc3a900b112de3738579096e16f4a584a65abae299225bc6e7096e55b424d8a90896f2a3454586e70efa1e143b38579152e2a443d283872cbe146423189a1022212da545c6e715222a343be8767151604542a590af27fa4d5254bc6e7152b16fc3e84a8d8dce2a34548c5bd0a112a362a58dce951755b424d4a8983a20e3a543cf4902fa3f2a542cf3d02fa3e02541cf5904964182532ca65234129d653a8b950b462eba538c6e52e3221ea4fec9fd20b6083483541d780f2075a4bad47d2b3a57ec9d1845f2e7518ee90892150c7514962928a7112e92a0681f90510dd2412a16ac2c505962f7a169c2d505a6020a533cfd914ce423a2f9c0670be6007a53ec375079124364868a7108fd243648683a1074e33da486c90d0736359252ec4a71481295e4188a40894b129452b447f88fe3d8a2f8c5f114ba3d2c0be8fce94bb05ec0bc8f4093c729747f0408987f2278c37480890fea05f47af42918522209a0e7c1cf000d294e0bc8a5294470e4c1c8826f064d278e85c8a231fcd26fe4df89e294ef2d2459c85a1167929d62d385a5171929c6240847d1eb529be17d802e94db2e9c5e185a117211b461dd86d094d702441b7817494d3160c5204a6782f2410a0d7c1af03ed299635c82630d1d298e22f887a94af575c8d04a5382fa3d32522cfa720a2062481642a18542480a413c827216128de110938294671364c014a2984be4e0a50ed28100ad209e4138fe0942f09a48194a11858a0a52500d03f1f2a062480d41bda04e3e840c4904a80e31cf4967406f80e201bc0de90fe93f75b241c94317862e4e0a4fbc53b034127ae7cc9087212210ec06549d7a056063c7d249c1964e4ea45924897a12e409c0c5904a857b41bc0c5903e84e34a54a6c40478b82011a0fcc6b123a9056e1658b24800b052400240a1aada1f1a023c0a12bea056c05085df0f821df43c487b90f6e011c3739193302a020420d858309720af4ab6858d0a7609c41c986b103f10af61cb919308364c74520415b814257d42ef87c10142011c3c487b7232609fc98e841b0b5e056c1c98397065e163402089a082b716bc52040a18bbe1f043be87850dce464cc0a87b90f6e1eec023815b0142057c44b87c903f7049c3bb89b48143464c373808105d6028406b80d3004e009412095ff056a5a5c0fd40a1a3264c7413f82bd0afe4f3c05091a1095a024caeb96c907263ae2050c9af01425b1c1c942bda3264c74373808105d6605413f8dcf0fb20e4c514415b8bbe464c02380b90f824c74373808105d61eec15e815a8f8f19f434484ae898f0f44836449b8cfa1a2425b41f983f2475a194ca4521210a46b1c86e9146507e6263832882ab1a2c0aa41bd8522435a023c5c103f206f43e387890f0a011c3dd80af263a1b9c0408eb9302a126cb6e91fe8937291424d482782f2412a30ec7f923ad126e83e89d720ed06f62e0804703f206f40af84fb0f761f1c8c9931d0dce17cca9e947d0bee099c84541bd8dce1f1c8c985f30f821e240fc80470f72464ca4785c123264f0c2d780b32502025413e80bf037909fe03680690af909f68eb83290e6a02fa133c9e5142e139c5ce4005867600120fcc0470dce177c3dd87b901021e243e081f90cfa1cd434586892ada09f4a0c826723ae057c30e84b302be13ec15e41f98f92177c8c98047263a07e42c189ae83f3177c8c9931d1482011e37380470f0a07e413485df23264c74acf85df08a21704a5841f9808e55b4344867d0bbe07e40af857d08a212ccafa8cd90579) (ReplayFast.packedGroup 6 0x2c401085af072e118c12d82652b76549400a9569298d0a5e08e8396807f003c0058767152a1d241c482e30a32535c9fe83670b7a1e9c41e403d8ece146429d8396801f16fc01e87cb007a002c15f857b0af200fca91839305ba0b5c16f8265023a25b400783cb002a013451c841d07420a5c8b581690bee251c98a8966852f03dc580403f807a002c2bd8579052e548c01f82dd05ae0b7c08e896d2bde57c41e595f9009a05d42fb403f857e1d9c1c7874d29ae0bb42e685970e7e5034491892f232222142f98adb13c60b6416d80832bf200fc4d845f39712210468345cd9b36314caa68d548aa30b6416d8082896f0e4c08ec2dd05be020a01ec00b057e028401e80a10ece002c08e87492a46535c25b85670f4e2b5225bc2ed1b322f4c1cf872526e616646e9821f8b5a426a08ec00b057e028408e803d9c2635e45d683ad00790476050800b057e04742b385970e7e292c2a89503118104767238d9717a2087c01ec11d24bd002e2df85f30f9600f428c85f30ece159c005853b096e381c70285eb174e335c3a08799260e248c700915b2532153e9c88dd6896f1d9c28c853b072e493c2a784b7075a17342cf8af48bd3167c9ed45cd875a376c24993912dd224ec64b87df10420314bd844b7975e2d542cf84b68a9f385466e8e0f096f24942e744939bb636d49c884e50925002e01e85190be61d9c0058e071ae6381454e85eb0c3e324c1c883930e3e5622005c03d0a3217cc2bd876701420a5c0ce805707220e4c180874d134217b412494d707925e3418881472aae153c25b89fd04523f6cb35800b0f0a182c479864f2139153e5bd8baf16ce080c5d444b7875a14643558afd0a9e456c08e841d14850a5e28c8767157a0e441c985ed0e3e562457442878d42166c2728944807b17cc3e5803c839f0e841d58b3682b32a0c837403d8a3217cc3b381cf007a16f40ac853b050e0a5c25b83ad18d224a4491886122b64e4491f8cd11bce4b4c0ef980b1a3912de1438767039e00f40ac85190a760a5c39f84b7074e2daa25bcb910d4216f45ce86cd2a821d6c5b542979b92339c2d7819d00ae168c44d42878ece14640ac853b007a16f40e785f31c6e2f146f68dcb19d21e3c39f84b70d42116c3cf892b12462284425888f0a9e10747189677052e3104ac485af033a329c2ab9075050e5afa14bc303284238ac65386a724c1056601e85bd039e14642f9866d14520eb40ac873f0bd22b9c6b541598ece15e46e48d8b1bd61b3414b8ca50d3a38bc2fe923f127223a4b8f8c3f0d5a562411a81590b9a186cab28e292e7a09ea34ec54f08390a5e22d86cd0466031414b8e2f0bfa48fca3b89350d3a45d471489ff2ec50a5e969841d03be103414b9769099128a65bf8bc314da24045b5466d807a16f40e785f31c6e2f146f68dcb1b1a1cfc25b86a1073e19b43cf892b12462284b938ca7111e5624620929b1a85223e6e581590b9a186c27185e51c5500f60e785190be61d9c2318ae3111e00f429d8d8700ae0e5c64595bb0da628a41d68a97157e17a62f49390957f379c3ab891a952f067429d8ce7023e2afa514cbc3177e2d043ab85a52dc900f644785f315c6073c28c87670aa6153c20e8a29033a0e441c9874d13425ba41e4803c94532dfc5e18bbf0742466c39f85fd1c8a2bb45de89ff85da202a447c5f308c6073c28c8767178a223c29d8d8719d2067402b8ca7023e2be2447c1cf0be62b8c6f68d8d178a0e4cb748e17194d073e2f985670a82073c2de89ff15ee28a446b915b28264e44942888f1be128a62b3974a93ff27fc2de81cf0be61d9c2b38a97172a2e842ca916911ba235c450915b2e2e4a145e392bf179927fe0e785190be61d9c2b384630d562b8c51483ad15ee2bac6c38c8f13fe1eca575c3ad15d62bf257bc3ad15ed2bf6231856710fa235c1eb85cf0ba60d242c984e31b9e12d4afa8a6b14452bae8ad811d272235c2514c519145214ec1cb95bb0da62a5c5e6859915d528a6514945b1246456c8c88a212f721c6c5b04a29970e2e841d0925713ff24ec3ef974a839f14643b381cf0a7628a470785af033a41d43be878913fe5a3c8404a298be6073c51487670a32159c2318e0f033a361c6b680570a76604c6588af987522afe7ed877d13fd28a65ea945b1252216c3b385190a7626de5af943716e9073e28c85f30ece159c57c8abf0b7a2a5c0e745cd8cfe1a144db41cf8ace37546fb859509ca173446e88a1115217949908e3f1962005430d880b0db2073c4d0815914512afe57c85f30a3215ec3b38ae307220e4c0ce874d13425ba41e4978d007b00f406c8abf0bed2be65ea8597281a24b43ef933495ef165c57ac5cf0fbe507a577c74119ad249649293da95db1e443ab936925092bae9da928495d335ec70a97811a5d2b9ea818d1c95c71e14544c6ab2de1073e0e78a8895b70e74bb14ac986b2020a2f9c7670efa1f443d38ac90a32535c9fe961505f60bf4551846f08da17cc0174ac98fa21d9c3be87a70142159ca6b85bd05da2b245718ad51b122f0456d8de895c72eb46bc8dd915b70eb40b78ce327212b562de819d15aa0e842cc96c095ab35bc5c285990b9e2be49c84ac99c6a384c6cc8bd30b320e7c0b783632f66173a558c34b11311c967098599073e1c940b7836318a221dc1c5881728512a5e2cb8d6c9497)) (q (ReplayFast.packedGroup 6 0x1ce2249c0f5291d1216ba48c048907426484d85c9212d10d621a914088ef42cc85c85c9216d0e3e0a4902885a725cc3d842558d4616820d7c3b9077e34120a2c21b035d027e75c8255013e0e3c39d817302e20b4c06186b52baa290406186b52baa1a0433d87cb02d2184cabd81270bde121403b814511c645348ec83cd21160adc06984bb090611dc620448393ce41b484682cb058e10f456c8add09e511de6168b2908aa2ffa1c7c255013e184c16980c30f9619fc35a838f0b2214841528a671026049c471914d0a4a41b460a82cb1b8d0e3e04f861305a61f2c06186b52baa29040838153024e01fc471840b21160f244869123206a3ddc892848322390b4e3a4977084ab027c12a86b50185095612a873b02e2027c1c7849305a6126c23b812685a705c4169849b8a7e1dcc2c6853a85a7049c47182d32169124e06186b7096d0e3e12a873b013e1aa44c2957b071e5754520447791c6422c2e4908e87e740ac855854321690b76169908e84ab027c249825507e6360c16e8bba87e7030c35a86b709fa2df45db8b8f08ee2c9a12ac0c30d6a09541f98a212e150fce16e8d7b1aca15a42ca90b484ab1d6406186b50d6e1a4433f86130e92133c27e8a210f620fcc49c893702d2210c45c859109361cdc3978331036e09548bf8b7684ab08c420a825501522e4a27ec3ad2e15133e25b85910e5e5a1453344b7abaa55ec52043f38eb21ec449b8935117245d424d93bb16f62e045bb83f322a5126e59283db26962c821f9cb7b17020fcc5bb44938f96027e04f87d087c31a5436088fc84b716746e0409f8b8a423c234809f04b61cec249849b02e205cc0b487d51c1e169c1f08b911a1e11546dc43e18dae1aacb6789bb0a46474c9d183e12bca13fa24dce37187e2f0c1d690850b8a0ddc3c195d522ae3722249c38f04b50b6634d951c8393072400a425b84b6027c16c8c0b1afa36346c58b7f250e24d43ed945f1ae50b6612d809f05b20b745948bc517660e84933893508f745d43ed89a685bb0f244b042d99c3238dc61f847b1785096e356809f0b8a0b7423486d7052e56243b6822b02d2096c16c8d8d16fe0eb484242d98d5a11a436b876d02d25c245e280592109096e70c8d8b1c6e2f0c6528759142e0d92123c35b1591027e847809f0e7605c412d858f0b8a1b5c16984f909fa140438586ff2baa1ed4842906d07a241e4520853d26b5051e821817b1ead027e12d85c5097611a436b82d30e161c1437f807109f213f426784d5013e1644533872f1976536a04fc42d05a60b6404f971d0052041c0868117048e100c10a814705063d5c8f189ea84b7096c1c7d24f0b89096e12d908e85bb1714b9283ca841f083c49f4237846e00ba12dc6ad0b8a11a436b82972b121db41e5816904b613e416e425b8b8a11a4ac483cb210a0164191825b230e29da16fc1072e390b7634386ad23aa097441d87872116172488c909885b750b49ae42d981ea2162169d08d0b92422a038c6f700e10a5e356924284b72f542cb8bb083f7084c1058205217d07362089080813303bc04c40718dfe1a3a01ecf9d0ffe0fd47cf81892049003e83a80e31ec5002e2bc857b0016003c01e85bf0b7a01c43e58aab003d01c600e81270036019c66c91a1263a00fe2c19300807b003c0058cd90af21cd42ff86010c0602840ce803d0f964a0402085bd0b7e1e143c487d72bea0e34212832723b2382a01ec7a7001f002c08285ff0c022a5401f800f15c22a745688ad70e7e1a6c1f985a50f3e29844918a3b22b629fc36485bf12c6033c8cc8a1a801f00fc54a85790016557408287350af600f494080412bea1e143c4819d001e288c24d83fb1c0a14c473f403d952a15e4005955d0d061a2434587350cfa1c9c2bd87670b5e1e143c4819d007a01d4038981d052e1c2c08e952b03f60c9a038c5af0d0617fc33e870d09464c04a278325070a283a01fc5790016557434485ff0c02180c2df819d019e00fc94085bd084a01c400d801d009e019c00f81752b5a0dac8d6878515163b1c4b38a7b12d501c6005803f250257d40b485bd152a16fc06785792aba1cd42ff857b0ace01043c28789001e288c24d859914ea0eb4249916b00e100fe00585bf019e067430085670b2600fc026804b0b0632bc4ae896b12ee1cfc3ab9388807f16bc2c9800b152a16fc06785792aba1a0c344868b0e6a19f430087270af61d9c2b387850f1200f403a85bd07060e6401f85cb09c61c344da981d052e0474a958cef064d00fe46c88d70fb6456c942917b24ae37c201ec393072212dc38684a30a0e09ec0e68082801f1a0c33e84b70e1a17d4762400b807a1f2c3b3803d0e92535c28c800f0016028401f838927fa0d9c17185bd2c7e20f201fc03d001e028456f8e030ece1d24a6b82ed001615ec2bc8d89007e0e2c1698ce51946047c3a38775069634fa01fc03f0b7e38d201fcd89187a08c415f83a12a960d8201ec519001e002c2bd87670af22a542df803f0a76548c01e82dd05ae493c08e896d1392015c4b18a9d13e629fc0629804807b16fc01e803f8af215ec005800f152a0e4c16b8265023a272400a8ae114722b9498a8ad0801f00fc3e5803f001e002c2bd87670af2146429d829700ce16fc12d85bd003e142c37d8dcf06e2470212dc5790af6002c01f8767001e146429d82970036) (q (ReplayFast.packedGroup 6 0xae422b8391015e58d429282470516251a02ac6830d1619f42e287d10e1a015413489fa922300fc6c747c79222179c3e785d90bbe178c3e38d8f189e06e23e3c10507da1f1cabf8040922317649408c510bce041401b83ed0d1218043018de10122160c5c58011186616c42d985b5049251f421580cf1d3e1f3c2ef85e310b21f1c52380f3304e3ad47928ec70426567c412946305060eac6d283cf1cea3c7425f891098a3179c62885d90373394c0dc8ec498a3179c2c18d8f0f9e177c627c4fb2c4a556419642518dca0942626c06d00ce144a3d4ca8d0f51312608684a6988f00740348126988b03d4251849e8eeb00c47a745258eea3aea002c68b0d060ad41c98525188a56743458683056a160c0024c458b063112292c393020a0fb434487350cfa12bc292957f24f2288a002ccaf0ffe3c2474e8ee51dee001473a4c458d1619f413d832526011496345867d04f60c946c7444d8cfa1a2408283ed095e17fc75b8e951e2a14942268eb2987301ec05c40f981f23aea415c8c10c0218140ff8c391d0520366e797048077203401d454b90563162133c54b04cd29c6159863914e10a3e14784829887135428443b587760ed467e4c3998724f3446042df8d0e1a0416f4c3991825ddc5c24c33820a0fb4aea96330f8d30be3dd9084984b2a8c2e24c01ada22ffa19bcc0106720cda600cc01204130760a481512051305693585c4857b0af480d4c0d89aa4c8a486c90d0e021a3a543d57b1b1d29b6536859d0b3e2e52542ca852636063c5438522950b2a147d24a05a10a281480f4c018676419a233c0250036008c11d846697e30634821447da6323e7423e81bc97df1be40b14be78b5a2af25f1ca69135d0a2e145828f1f252be657c90b497af128cab24a539f7a40d40c49054938f294c7a2817b1fa1140621f843d138d0e3e280838f20fd2efe30084692875099e1338bc09717041c2534a138142011a146c28d14252dde69783a319312ce611c939891cb55244724b2b82f23e42590c17920912c565f38c0703ce3132587c0f300a63fd23bbc12d025601dc3bb408b8436022a02fc0f500bd2bae39b8564851b0a2c575420ba1ba43b41468fbc840b082c108820521752c1e13182750d1d05de7bd817720ad2bf6809914b0a5e44fa472c23515fa09ea3dac26911ca1ed4bc44147828e423a57ccf6102f6413257ad04502f23f6a546c6b70d6a57524deca8d07f115562aa92e690b326f442c814b1f9510ee57c8af5229210ec89b44f58dd213d257cc43d15f12bf6a0491f10565265e4cb8afc960703cc1518ff495ff10f43f54afda0fe05347f14af9886e10fc89e4af58872110489d4aef9a7a34fc4c98d3a95db01140218f8895d70a3c7d54ae99c4e04b4a27956b2d0903e61d080f895cf086c8f94a8d87a22a3250fca1f17e1126624c9706942754dc7d944998b8e284c9ff405381e6014c24c417782ee401a568c59915a10d7603c835c82cb05942be4ae3858a48ca56fd19125b52b762cf85991a59096e2cf825a95b3019c71e4ad587360d2ca554ad1826215a4b294ac989d2342255fcabf1b3e13ac6f14abf89d248e255ed57b025614846e7465d858618c2200c74b0cba1002552d215243d2a6e822817b1eb12a5e81f907502f63d4a545d0811516410254ad041210205e47eb4a8daf0e4202545c17b1ea92a0e1608c3294f717c41b5931a885301fc21444c9882622a447684c9225a465253bc8f926d63042525c3ab2311290e36f96a694731d64aa046298eba18a232cc7591a6d07c63b2865903e257720f9c1f30cb2530a508c233073a28421a3c2f327a24adc1a340f9875603e2514c6dd1705285e2f3908492c3194c4b093f4941f0afc90349b987da19144dc42958742239c4258233058a592cba884bd052927fe0e99810920f241cb3749eb875e38024f2c6dd2985278ebcd88a3243507260e4861b07fe00ba4ebcd0f09ce34724e1d24b136b2a6ca1b499f921e2214b304585a92e1d944cf89cf0b0a1c7a039c69700e5268627186f092db1cfc5774961a3fa26e249fc7650e9653da492c0b92342129424c84970d560254257490d847e43d2459c76105e62452327c43f0c9e22cc27a48fd8be21e9c4d748f38712513246cc3892ee1235e1d08ce30f6523163ed94e89137103c1a594a88197010c065400581be0012066d1f301991c0e38190ec911f407480d83d1204121664de8fe2908353a4a068bac907b1d3446247518ea23f6a419c10507da26d23ffca8d166e0e6c59a47dd87520e7c1d28c5c8faf1f642c841d5844207523dac2270f191dd6751818d1cd91d467c0818d1f9d1d1e9bd93de8a9727942a54725a09a42640c590288e074bbc86789c31eed1bee84c904d031a3e8a34ec4cd0e061bec3a8466d880e2a949c746138cfe1a1438642a780b228820a7c14b029e3f3209fc13f004e0a9a305c0c30fa117f650a8135153117d634086870e19131e84284c720f117ce0ab94d28bdf59fc08495288b9b1c2c3e845cb89be03b43808a328b430ce409b453d88362902283c5072255148e4eb909a896b20cc35887dd09690fee1fd8dc90b463812283d0050a5214b4801450182961402252c0f5094a4392280c151203912de83a84b720e1113e22794da89fb1b944d144f38b3e166464b44cf8b3e166470844b78b9241ca24dc77b0ede) (ReplayFast.packedGroup 6 0xc160028304822f001408b4497800a125a1a6c00506991f1e00293aa8f0700146c34099800a02623bbc0051439015e0028056893f001424f475d800a535a198c00506611d16002978c8e73001491d4735800a5a12399c00522bd1cb600292608e4f0014b704721800a5b7231bc0050c6d1c3600288288e0b0014a66468f800a59d2345c00523811a2600295888d070014927467d800a56ea334c0051975198e00287828a77001429d4661800a57ca316c0052bad0a6e002829a8c0b0014af54603800a4b1208ac0050229180600295ec863f001418f4313800a0c4a2ffc00529a917e600295e88b9b0014a6845b7800a533a2bec005295915de00294948aeb00148d24533800a1d12293c00523d51496002916689eb001490944b3800a4742249c0050a4d123e002868e891b001439c4457acaa53a2217d2270c8e1234485842f0c1d11463ac8c94889b00149cd94cd07990486afd812088931b64baf4427806620921fac3bf29790e563908080838f1ab40e3432d8d4e1c320e3d39b0e12071a18bc6ad046a0b5c52c91da824304842fb42e18d825edca7442d3800a14ec9a8428ba40609fe00280ed1585091e17195df05b50876491915b11fe5e643ad8b68819b02e481980790199083e05790ce83ff2eb45ad9437118107ce00282f52a5214fa0f4d24b16c9061e00281868373485cb3640cdabf602dc05c82b3004a03320c3d03304da2c0a0b2c3ad2f5d057e22492a682ab09b4819412382d62ec2090c1411d4a050a082c3c90bed03f621f84f481f30e8c9f2405b8292016a02ac6c500a903d636f81f280270bd400940cf8f76223a057c035041d02160a5889e81031d74316406394ae299a02dc20713d101561ce91f880830ee44be403f9b5e39146d8400b8aee002a01bc06d00ce142a008c5292591001602a8eb9000a00dc0af801108a21f1c005857c806f3ae400880371b1e1ccc01f8cd92c66203201fc0050f8e0044228800b006e059439a8d8f04fe01045114037807e1f1c0428011800a1f1c0318eb9000a00dc02d944f020a0fb4344867d096654f43c480110f8e18043028325156e06e41ca8a250b8a1eec0aa81ff0899016e0028789006e057c00887c700b657d409380812326008c67795df1d723364a9e86830d1619f4058870d0fa2011c3dd85c12ace584c4154037800a1f1c488803700c7002c75c4037800a1f1c08283ed0d1200dc04880630b0600de3998eb9006e33643d3880c806f3ae4002878900221f1c12385c5144a56749d180370fa1018e8c98a4680b7513c00240118f0a001602a8011000a016c031832d015e160c08387350bfe18145438c47024e0cac03f807d2fe607a4a6440af80c60cb40088e49000a016c083868b0cfa18143018c47024e00bc03f955903d21f2c13d81730725018e00896250009016e6238ce0800b018c00281b91d721e9c19687c70b5e20cc2ba9839015d00169408063065a004439a85ff0c0a001466c87a72fe60cac3bb40059d72018c19680050946123a002c0a3019e018c19687270e5a00443e3868b0e6a054c02d87c50f761ed41c1821d0009016e196872d0e661f443308663084e15942e2898f00b6048c4ed40cf8b261cb4031832d002204643e387330d161cd43008603231e0e441c183990f7633ac067866101ea24d446f928505a6159421284dd062d03d640a818680c70044345867d02ba55f494080631d720c743d3839726ba09ea031c0110d061a2c39a86010c0a018c66c87a70f821f2c9d183810eee033c1ac953f2f120adc1e680f880c70044abe87c70d1619f4c2b8063094632ac13c870b29ea1732031c68b0e6a1f1c008878730ae0e0408283ed0d061a2433e86010c0a054c71385af06b254fc03180e92a5632bc15b87ff078a3c42031c15d024e008cabe810507da1a2c300860319de57c4335845700c616fc2e0842a80c71a2c39a83810fa20f2416b82a71e21004600880558f8e067201bc6830cfa5d6a008c72d0e4e03d43c6860100c601546c792811bc216dc73d88591d861f1c14587c50b822aac0368c5b01fa39f474f8011020a10e401b85f9089649bc18088031cfe14bc090428b9bc216dc2498c3319b204143e383ed0fa226ec2e240f580aa363c940806301ea30cc66c87c70e0a02be4c580ad8b821f42031c0551b1e4a040488de1020a0fb439686890e66291c03d8063084e1592031c0551b1e4a04619810507da02443448a47015a55fc0798eb500f652141248de110b200447618439006e1cb439a86010c0a1c9c9998e9f015e1e3476385f92b3e018c41288d505061934b1a8e0a815f03cc03c8cd90e6a1e1ca648171144501563e38055007e021667a8cd9195501562c187c70e5a1c9c9808eb90f4e16bc02a85bf0b7a51f4042832d015e1c1c3da40af865a3ae498086830d16087415b868b0e6a592451140859d8239b40708043020a10dc75c93010f8e00dc341868b0cfa1e1c3e8870d016203cc13482250046021417089fb05060a749b287e510b232bc334405588e23ae498087c70c02180c02a832d2c3a02bc123c68b0e6a1eec1c18a22815f265c0828ec11d724c041f685c5131e4e8c299826f1d6a039c4fe8e7f1d7e557c1fa40559d721e1c98087c7020a0fb439686830d161cd430086050c061c9c02a87c50b821eec3da842b28fa0e0c4fd8ebb1d6a)))) (q (q (ReplayFast.packedGroup 6 0x1cb21fad6b926310ee64b995408767002cbd041a9912206a48f996a687631c2c17441558d96079c315405392fa014c0aa424f8d464e34422824e86c74d94b52431390161d2c31095452d4a0c4c51b43438b9a050a03ac3631c0e1f0403a8c93068635cc70283b318460ee49cd8cd70762380c5d39655293d0ee61b187bb1c0d0ece1d8807504920b8c64982c106c6381c3dd807519262e9c0ce83a920dd0ec65818363974e0d1e1a3923700ea324c1e083431ae617aca708aab184624d43ed8799261a25b49a78dfe868f380c03a954f192501d603a8cd7068e381c5d383631c0a0ec46d693ef1246456c2a7807519ae0d8c70283b11b5a4fbc491915b174e0d1c70385bd250e37e21d8c3631c0a01d45d383471c0e335c1a18d73047e242c701949f1246456c1fa8d2486c701d45d383471c0e335c692834b0f96380c1d9924a868f2e9c03a8cd71a4a1f043e28e052942380a03ac07518460d1c3e087cb1c0e34947018ba70eb632521a3c3471c0e0d0c6b98e0500ea308c17a874d047e2adc6fc8ba70eb24a1c64a89351c061f6c48583fb11f10d1e1a18d7305ea1d3454e83c32d4224843b187d9109101d61a18d731a4a0bd41c296a11c0e2e9caef81690e9a2a7422a8df90ece01d21a1cd250686381c56d8e03249624d48ba834725ea324a1a3cd250686381c56d8e03249624d48ba92df184624e447386c11586335c3a685eb046a0d8c702838b068e539c37286df1bfe375c70086472cda541c6d6436386860ee470343479a4a0d0c7038adb1c06492c49a917525be308c11a893911ce23b43608ac319ae17ac1c5940729ce37fc1a38df908d216146eb97a91c010d1e5618cd7153a1d9c28c871e86872e9c0b787c11c0a2e9c69285bf1bf204d43b08adb1c06011c3b183b105e62b0c66b874d0bd60d8c1a3937910ea21cc0ef873d11ce21846ff834313d6260c1a486e31c021e343f186bf0c8a375c9148a8718451f8e56d8e03253a24bc5328dff10ea239c5618cd70bd61b0c3f1864524525a1c5078c228fc7349456d8e031586335c43a929d11ce24bc9868dff27ce308c3f1979b036e1fc46d64adb95b62c0e3e28e0695b748dc1dcc3b9174d2b0e5618e0707422e9cbfb929d127a2aaa561cba72fee21cc4308d2524aa16fc6fc4ab78ece1d72555d2571bae16f4a2c8df887730ee45558923156e4a7449e9391250e375c2de8df8956f05bc8ac4aab881e3492543c46909f927ae6498d2521fa27aa532c73d2fe9105634c82cb1086239c20a485d8d2e59b240ac76705ea1d72304c60912291fbe1e6837e81b31fbc6e087cd01b11fbe12d8dc30a7316d406c44ed877e1d6c3a0834b2ab61e64333920f07675f4c49e425b84b636fc3e780d884b72e3c68683f5126a1f6c12d949f1995096e5c78d0d07ea24d43ed875b04b6356c64a930d10ba304a12dcb8f1a1a0fd429c893483071b041d0823128f6598206ccdb90306370c3e28dbf0f82370412d869501b225120c1cb8f075a060c60983b31b7e5ebc8ae966087672e3c0c18c13033a2a1c2c98d0d282624d43ed88f90f963702166c3ad0fde503a0c1cdb903060b341d98d5a859b1ab43d58185847227320c1c19d150e164c5c783ad1b7236fcbd78139126a2afc3ed94e91b821adc0a68d5b2a9e32042c087c6829b0eb4bd7893d110a24ec4108935102a45d409c84e909da05bcb3c818514ca0f5c0c98183059a05340654a87971e0eb454387490f9636fcbd78935127a45d444296611826525cbb88ccb07125fdc6ad4a87971e0eb46dc87ab1b82096c8bc893305c2426c6ad8dbf06d227346d586910e7e55c4686485da69e36ea217d1750fb6217456d40d98b822afa04dd39d013603621d9cd0d0766304c5438dc1265a09c6351827087671d6c1d982f3234e103c491842f29b23702217c40f10fa0ecc2179497230a332a217c5931b5624046e08a87182610bc665840f10ae50da543d7410f9636fa217c301120237043ad83b305e609241c587cb1b7e492c49c8935127a23a44769175110a4bd464083d907ae469c11a8585059e0d442688dbd085e36ea532c3d910fe21f48ba915b0e3529662cf88f88e9f0e9c58e4415882a06dc3a74a57a71a0b2c929423b926e504a11bc23b046d002607084bf0011293e2c98dcf14e928ce5a582c517a5289610d962c861b1cfc1864a1da71e202a4fec6ad096527de34484cd2559228e3a586530d664df232ec6c50cb9146e3b3851b0a75026e04d848e8dd70b143754191a6ae0642245c69709151a960b493a4891702a435288a30915200e7ab903320d90aae1588802800b00141554467800a119a4f4c0051889017e002805e939b001460a49bb800a505a16fc00505bd263e0028bee921b0014486498b800a5b5a2aac0050aa9014e002805292fb00145874965800a2c1a2f9c0050be524c60029350924b00144fb4911800a249234ec0050d39172e00285ca907b001441e423d800a08f2485c0052881126e002849a91ff001452744a5800a1292038c00500e1237e002926c852f001414b48d5800a54a22f7c0050bdd227e002971c8533001414c488f800a2992424c00527f9058e002816290670014519482b800a212205fc005017d097e002825e905300148e4480d800a2732401c00512611f960028964834300140d047c9800a1f22184c0050611) (q (ReplayFast.packedGroup 6 0x2f43e2806900ce0144027801d0036012c035806d04b628ec3558505152605d4afc85b10b52118c56691d50f0661244ee867d018a1b4c582841303c63eb212dc7c5009602f4034806b00ce01b4afc85d514e6169c026825b068f160c291425b8f8a02f400e801b02ea175453985a706d6160c84740bd8f8a096c05e87cf15c9096e05e834704b6286a1a3c04b009a02f44a585f707321754028825b083a2b5c91f89350fb60d1c530880b0b4e23e44cd4347817a096c4a5804d009617dc1cc8051083a2b5c91f893522ea44bc51f87c51476171428c8767188e0d1c29d89ed023e27ca12dc94b121e013402585d5004201b42d985d72632169412d97d91466101c31f8aa684b71754025804d1296175c98c85a70b4a16c42d9890f00a2096c52a8413083a2a9a2ebc04d009616c4033801b004201b42eb85a9188e100c05989ed1f3a26a429785fd266125462ec931890171f1440583cc929717544a8894b12cf16944ae494b8baa252c4a197c711f1252e2ea82491016251c92289350fb64f6c9cf894a817b02f431285d50b3e1f14034806700960134035806d12ce57e4518890f146e078c313880b0db229144d8865b15e61cf494d8a51047e1c1c9934967934a0e6405e85d50b3e1f14025804d0eae1b1ca2b920f126a1f6c2f488f91296243c51b83cd0c4e202c522865b07b5252e4b3894b0bda250a4d2c0bd0baa167c3e2806900ce012c026806b00da17dcafc9285126a1f6c2f4939f1296259c2f688f9128502f6028804b009a02f42fb841d12d502f63e285d500a21074582896b017a24d43ed83cd101629644d24a498afe311c2f84a338b622a642098a788bab1f2c02887cf083a2c042ea8583145a1f144bb83a515c22c5c00f86c709c6334c2cc8ab48bab28cc028841d00961f2c3e78977009a2b644878b01146e189c52285f7009e1c242ea823f0e0e0ada51bc04f009601344d54a338f9625dc3e78ad9003a006c025804d149a05d42fb96bd0726202c1e249d9988e23f236ac6d5091d275634997a68a1f143c3d649aba0323e4c0c4903c93130b043e38a4905962622160c97f13560b044ea480b846a0b5c36c932681830f0c060463f80a2013c328863e8e4f052440545d593b22c040f38a2c818303042ea8726941f1724bf14a0395f613a456b49e380a201343988aea87a701341e9902692af25c451d8956939f570c4818e58929f1d944e7491d80d2019c0cc490f80a2012c0268ac0920f50ac171486f8d865d62401c11314de05d20bec0c502f91d7e5418c9c8c835994695448b8c8a0eca1eec45f07b9116e97a928915c510563a687f909190f7635c848e8513167c92994e882ab1d7c162931102aa4814337890683e31d8c21080470f19077612181b483b7523424d41bb915201cc48e8b82835b16549dc417da4c60a24361845b09ce131207acb3116be1b9c165874907ba2f240dd87cd033a58c45e7876501ea41b482d83332a3e06b40ed94f903ba19041f481f1076657fca6d40f58eca1d24171914d258203d4498905f1fa65e243d38f4f02fa418a1eecbd307ba1af44a78ac687bb2d7c5e98b3105961f340ce836109161a6420a8ba309d21bbc487888507ba0d2c5ba448b96be41b45d8914d023e04b47ec441597a62cc43e68361033a122c22f86af071a1f1c5a5822d082a220cb02966089171abc59882cb172e13ac2ce80a910de278c4018b4b17460e3437287c7129e1164563848a93d70eb468349838f76425a4b9c4eb0271213e5198b4b16be213c5c449638b92225a406c09b101a034a44ec3a507362e1201bc037003d21ce1768ab6903b05bc897881d15e11dae4c5889e8bcb0e1ca2a45598ed617321f8c6030ab24f3a1b0c36116d6258c1f88b7f09fa2d64177834b0f822f0c5b8807489fb1d8c29d87bb0fb10fc61b08b6b0b7e2ecc3e0807507e22f0a1b0cb6b12e62f143609249126e216c4398bc516d617945bf84fd0b8a1d9c4b986c1249224d48ba83a727a2146496f8b2902d20bcc3ad89630e3e155c2c9890117860e2c6a5836100e913f62f28b6b12e62f143609249126a45d45bf929304564bd45a092df16521a3c23484fd0d6e2ef41018bc28bcb2dac4b98bc50d82492449e8885074e179450183d88cc31d3433097a08bcb2dac4b98bc50d82492449b885b0bca21ce5ac943700e917962f28b4116d625cc5e286c1249224d43ed874d05ea577c55b858f0b8a5cec2268bc314da53a22f2c973178a1b045b58283058a260c1e695c110e5121e2df804686c325cc908893522ea24e45c885a30d6e1b0437394fd271622745a082350d1e0d845ce82670cee17942438bbc930725cc37382cb04920b8c3e88bc516820eacad483cd16b20e1c8764973830a2f143e28bc0830b2f044b986ad0f5627ac0c287cb17862dfc4c18b590bda2ef41018b6a93d71f2c5e187670a3227ac2f6853b177a2dac1018b7e93d71f2c5e18b5900ea31a4494885b286e2daa4c1cb7f17861d04a818b6a92e725cc5e0497d847e242a4b9cb2900ea1f2c5e1945f1246456cbdc8b6a92db0e84b30487396524e6c5ac4845887a52fa289c06700da144c00f480b840e0cec5e547e3887a05443f3462b863212322f5c15d0911026626a809888cf04349d84307864232aca598bd70d5a119a07fc0ff29260c1cbc542c3845a0b0c3fe454f8d52) (ReplayFast.packedGroup 6 0x1d6427e838b033a4242288cdb30e922e34360816f10e6235a14ac3a10c8a0a546d887570d8e14446d98647242236bc49e88852cc230449f384fc8a230a5428285110a271f2c6da4511874200fa14ac5111b5e0a546d987cb0a250a562888daf052a144e6da82038406342a14ac5111b5e1a4c2fd87650c8a0e8414a8c7f0dbe18f468581df0eb65fe449b893d10c222141a096611992161460842958eca0e8411982c51a165fe449c87fd052a1b746ce45118eca19143a585111b6a1abc9be45118a0a36cc3b283e111463042282c505126a0e8491f8db10eca4afa282c3a122ea1f6c3e58db50266269c66485ed182113461c584d089fb3324178971b1719074632f81d10c5d10be1cf83d7026621fa1cec39d058a10bc43f83d889eb10f4220914489970f3447944b580ce15f223cc5b506c11196293935a8037006c401441580361052223c01b09f908de00d823687eb006c28d41c78036071a0e4c01b03910f4e00d87d6879f006c25a437780365cca04fc01b013d0c3600d8550823b006c08e42e980361872009c01b00250b9600d871e8583006c41f425180361c320cfc01b1009066e00d86708323006c3fc412980361f62082c01b24e1030600d87968143006c3c040838036067a036c01b0ed901ae00d853280d3006c39d406780361192017c01b005d014600d8082809b17247d0404b8e9a1f9201bc7bd0919008600d87d4803f0e741cd8c60803b13a44a2401b80421f04010806900ce01340cd801d0036007c3d385830b5a311c05989ae804300844bb80510096008402683610b3e257c01b897100d2019c035806d0c2257e2028c04b004201341b0803712e201a4033819b12be0074028876912d617044ac84e90826429a026c02100d2019c035806d009a16d4afc404d8042012c4af803712e225743e689772f32259c186404b8b6200841b0803712e22b6400e8479014216f44ac84e9211500762f18021006e3134033806d0a22117c06086b5003a1f1c4a3897100d201ac026954f2bf1007601b806900ce01b40608c4d0d6a144422f819b003a006c0ba804b1a96373c269888f1491013601b806700da16d402640c18bc600dc033806d0a22170401b87d0809f1eec3e8404b80360c844ec4021806e019c0368021009e012c026c5c10a21012e082804f018201a40338021033600dc025804d00d604a4172819105820a420c8c7bb009d04a602787bb020a08e4027806900ce00840cd801d0036012c02685f72736163c2c1812907ea291cabf87b9092d013e082806900ce00840cd803700960134035806d0322160c00f85130a22134c33e82eb04a2013c4bf829106d641b2027c04f0096224a128c02100ce01b401b81910b06007c28885bd02d22c4c5628455144d0646010810506be01a4033819b006e012c026806d0fa21d241748a010322333c00f85132896144426586b51311064603480670042066c025804d0bee0f3401b8021009601a4033819b009a1f443a482e9140206440de86e9148a1e1400f8ceb020a01440278251274a278c2e242e980d2019c010819b009601342fb8105006e007403582eb05d22364aef82a30252014c47e4191820a008401b806700da144426984cb189a13d435a87c712fd0416082806900ce00840cd804b009a007400d81750bee00dc3dd8ceb032202cc1bb4191803a006c0ba819100d2019c010819b146d064603480670042066c025804d003a006c0ba85f70f7600dc0828ceb03220dde09389ae8323007400d8175009a01a403380210336012c2fb87bb079e013403480670042066c00e801b02ea012c082803700da52cc0de85f70f7633ac4878051129e298c2e284790b5a1e140c88a030c4e42420c8c02114fe2a4c51a9179151d041603480670042066c025804d003a006c0ba85f700d601b462385f114ce55fcc24827504c61eec00f8c2509a6017a010c01d0036012c026891d0b6a04142ec8191123a01a4033801d003614142f185d903222474034801d0b1e111c0348067004201ac036957f30921e8446c410582ea04120c8c5df0bc616ac2da891d032216cc549837707a506462d585d9123a0144026819107e5111e09383f5803a006c2f885a902e906462d58759088e1b043d6893b10422474028804b009a311c1fa85f713da0e640bc819087eb05a428e83f51429111e2ec85ab123a0144026844707e516ae48e804b009a16ac4a8801d003605d448e85ab009601342c181e28b571f342d88acb0b4a2a622d4c04b009a143e2f88a4106d62a12282d44b0b56468409485f0888f00dc55785a516150fd62d28a2c806f247401b4377826a28c212dc05723ad078e1fa8522806f1f3c2ea80370b3e02f62d28074806f02f42c7858303c600dc1bb825b00a210743e286e7003e25ac4ab84e30eae1b1c2e2850f0ace11e21bbc03700a2107405e858f03c605a4373801d00362b5c530875702ea061451d878314fe111c4e4403788e202f42c1858f03c6175412d8051083a1f1400e801b02ea00dc4b586830eae1b1c173894284b702f43e2801d0036012c026852302ea007c1bb807083c702f43e285d500ce007400d81e315ca167c12d80b314e605d42c180371ec61a0c05489b084b71f1451d8a930baa078c572859f017a01a4033801d0036012c035806d02ea57e4231878313ba03142c18fa483c7))) (q (ReplayFast.packedGroup 6 0x16122c4c36102de2adc81081351af91616b2697f106fa07dc748833720f515f667e8383047e08e4600455f866e33f2256c731063224c2090c36102de06741b085b70aee17dc0e7855f021e543c0a08143210a048403b8023235a118c256888f064e1a1c1c18949198515de0a9958b0bed157e1b085bf0aa206742af83610bee154c37d81cf210a1d443d380750b5e14bc25490928abf0674b2685bf06c215461d6854f874a350a2a6c16f12a914e632288468a6714ec1e443958da204d4209839483731a5c0dc933a8a3b1464184856486ab0d541eb451b8ece607a1efc3df1205144e1d082312dcd144637087388027496c009450582e600ba27ec29d2985132616b82352e2101360268fa286e70a8c1e6432d88be1f1a060c373018106ee32d832c819f033c0dd87c50f82365a0ddc7b70992033c37184eb0b7e17043e08d811ae206ec46e974c899316d406787c11b15033e2da84c9019e5be2264c5c10b7e033c1438d68819f1a842da8471019e166c3e289450b822552067c5b50f8a36241b085a729d224a44978861110a033c661925519f9033e0ce83610ec6150441e8cfd074a04d4b4a83d906920afc0674059899231f402c84fd18e25f0c28287cd24ae24e449d88e70fbe1f2c63b8c7909d21744946859317b6525c10f859d18dd14162648c7d09fa016463d85110f9e31c492b89350fb61412288c4fd18e2132463e805924ae24d43ed8c7718f6516c6394505938a31e227ecb37099231f42de8c750eb201642d98c770f6224dc4618c7327a63172264c3c50b6a31dc2df8c7509921f1463c80470e2242642b48c7289a3364c2cb97aa89931f7459b421f8f9a067437384c90792087c26884fd1a0e350c1cf976f0b3234ba27ec4c904021f3410f83c9033a5dbc27e8d8d0b3235ea27ec4c907921f340ce821f04025dbc37384d102de2b54674859919b913461e4819d16ea2d7c5c48a2115aa421442781690f4e1c14612421f8d8213243e6821f09a213f467d8cb505e205bc46b44fd8f9a132410f84d1075a492c49a893d22ea2214264912f07ae0d2c66044d18f9a132410f8b5516f6288444d8b66843f0f240ce84d106c228842cc821e89a306741d6821f0b32134408f8be71fb513466618cb702de157a264c7490712541a217c26329750f8e131857686cb5dbc84c82958a5a3f6a0e7caf52135016602c81ce838f0454253418182de0d941cf954a81f300fc0c08c7f058a071c6db829518221a641d582031b6a1b043e68075085e24e442588e711d6396443781df0c8a36744f280f91b610a560e38db7007e1b041f182951ab2080c6da82390d6e071c6db818118fe00fc16286e71272239c2648daf2a8e264c6d887cd00ea21bc5df8d9c899324dc43082951ab24d3c664818118fe071c6db8d0b0a9a36c43b288a2852b071c6db818118fe0eac01f82c5040636d436086e7052a147428886ed1822551c27e8daf0ca636c40aa8d0a8303080c6da803f038e36dc3738505099219bcaa386991b5e304411a81811ab20e8427e86531b6248fc49a917512a613446644181807e141426486991822071c6db8d0b249624ec3ef81808a0b00fc0e3851d1b6d132601f81c71b6e10bc49d87df1a161d6c2648181182232545c64181840636d43e68075040636d41c486b7007e030c2c9850503023672282c23f0d1d13260e38db7085e24f444282031b6a00fc6ac829512da5d5460886b7046a1f3403a84e90d1e3672217c03f038e146c6db4203807e071c6db86c104063324a4f892322b60f8e9248d0a8407342c0e38db70406356401f875b249624ec4108b8d0a6636ac64a8c112d2653ba149c2f50e9a2ada0e3c1c70f8236d20e3c1c7171a1d8c1498d59073e171c3ca819d0b5e167cbed4293971a00fc1498cc90a760ee463f82c507520a221dcc3c302510a4e5c6803f0b7e36aca4f842f1251071e2da8074807f0f8c6d88d0b038e31fc01f83b91b3a0a4c2df853885270e8c0f38293082623bc47888ab0fc2465c5c643b98b8200fe1f18db1038e31fc3658db70eae0eac907893710c213241f181c718fe36dc1dc8db5040635641d58505007e3042282c3e3038e31fc6db8db10d961d5c1d5920f1272212c07cc0f91a1500fe9a7803e899333242a68d0a87731f2c6d941c7877236d46d981c70f8636da0e3c1c70a2510be43092551a150ee60e38cc90a0a0f8c6d88db30e82342c2178c110d461f146db86c7074e0ee2217cdb30db214146d581c71992342c2178d5907c636c411a88df0d12367422c86c9171a495427688631b6e0f0c264442f869610bc5c641c7971a071c6ac85051a1620746d541c79b661f140e38db50d5226142a785890bc9071e6d987c51b6e14146d58b8d075a0f8c6d886c7240224d43ed81c714ee1f3ca4545059b6614143e58db50a671d342df8ab71b6e0bd41018d588a0b1414289ccc91b662e3468584ed0a250f8e1f18db28a0b16fc6db43e387c61f146db43e38f9636d420e83e31ab2342c1d3875b2c12186c6d7869b0e7a141460886831b3a1b34aa04505874e1d6c9fb938c87c71f2c6da820387c636cc28282031b5d0f8e1f189350a350f8e1d091750fb604cc8ac89a7261a33240b48c111b5e1904b2e85ed1a560f8c6d9972f29d11476481915b0a37492c68545118d82273a27ec7cd1b661b0414a85111b56) (q (ReplayFast.packedGroup 6 0x7dc16a458990e214a42988fe28b0b2bf42c2913d0a6240422c2c52d0a5240322bec3610b32167c5d745758b6a61522b9c5e70be10a362e08b64819f033c02c420b851a082a2afc6e32411156e0008fa48ab310f444644f78e9a18aa188c74d0622123212dc7710f12096a251c86f12125db2226c9af0946422a0a6c46f005d04e609c8d4516da1f3c0a68d470ab213dc6984285924646448ad92da829b2db40a68cff089a34ec14291791a910a162ac8284829b2db42268d3b0ab234c409c8d451a4e165ca2d8923125a456c3ef85bf1a92503c0a68c6712fa34420a6c5591a62462c0a645599a4e15642ad93a91a8d156e09c87cb1a89156669d844d82721f3c6a24139827235243e081391a9216d469d85bf1a62351c2688d26850b16fc69841398272351c142873f1a4d04e609c87cd1a750a16142844d12450a16a4f97351972167c69d85b11a6215646a382852f3224d43ed945d1a4d1566a1e83db1a621d6464a8b6c827304e4226d15b02ca2db20a6c5bd1a3d04e62ac892310fa1eaca748d4716da0eb44b9814d027259846888cff09d20f6c68f844d043d13de69d84f70ab3166469344f78b7e35241d6819d0ece1d2428c8ab72ede1d241e483670a661f2c65c8ae921ee349a27ac6f50dfa123a01bc2f50e9a0df42bf803684fb1334077872d04f913be9bd823f2c5906660b0819889b324a445c813089af1c2c4cc44af8f76155a256c5c90a5a01d2205ca1d08151286a5d8a2b2441122615988ad05690cfe8769031067e435223fc0791449119e0b0848888c317643e841db844614ec0ed43f587ea027a219c5af013d10c68e3935b02120df2208c04513e10ec62d385a501f10d36094853a809b01347d2433b8c8e18ea19bc6b70712030a182d0992042150c84a42d58c86560c31e42b18796073a155cc6316ed0aa62d880d8830308c40c042a1aaaa029214fc701053109fe2308b3084fb035c36b857484ab09543ce427782d24eea113c7931165086616a875e82ab0e8c0aa4149875a334a07fc14901fd085e53d8a40826f137c09b42078e52089a0f7c72b095907961cf93be8353085c0d440fd81ce03f20e1c7771249069e0419154834b10cc27a41778d5a1cca09fc2770e0504eea068a76826f03b4419411b92ca09f2085c6ab095d0216233808482072dcc2d28b6681d74e64488408586fa0bf49d84061938e05da007c13d0ab20502000c5b7040e03ac000904e800b01dc0964001840e09fc0a398570002001409b820702a6003c28c8564801f156c2c895b705ca01dc3024001800209fc0308005026e42d410381532056003c2fc807f00ee56dc0428543131a42aa042c0850b224e3c08187bb1849040e1f2866c810b42c425c847f01b1003e04c807f0bf1001603080010e5e1ef43b385c509b21642000c27f1516051c0308207000a19fc2d982a1152e0004858800f0eee1642007c7bb04220a8400781532056011485a87a5010a418c01a87e31072042c1e640858cfe19ec192825f072d000613f806105422a5c108800f040e054c8158149020603bc99180d305060ab401390690676177485a8001215604fc30a85410c4a04ec41b81ee8003021448f80012d31042e14182ad034a41a2002c0610f76018400282ab1819001613f8a8b000a018410381532162177c85a843d2056040c150800f0bc20f3415682b120d22034247807b02361c9c085854109ad046e0188f628217040c1f98726800b09fc0a380610b76001455c834c80c3081c0a9810b00c2081c13f8137216a069c08d8f62834f086c74841378f92081a08dc20700c2042c13f8a8b023640ac0818a5b213616844038149008a211485880ef026e086414f83b0826f09fc0e6411b841a084483181e5152d042e10380eb028d018610380eb040e01840a3831d15160c94831820d0602054c52d902b066e040c08d4061840e042c03b80610255042e096820680c3081c084810b004609fc8c7811901a20a0c46a902b0206296c834814715160cdc09b8b4d101e20e403081c320c6069c30b8b7308221f2c4cc427f81d6081a113c72f0c01081ea4385f083330d740cc4009886200220acc2f906550416113810482431bcc17540e3814a06740718f59171655ec9cd94c10835038e0528153033a4084022803106c24214aec822920f60524afa909901c60394130926f026a21a4abd830106ad0396106820720c1038e06e80e51f36222484b40a5833a41141b08121033a59340a98a05014a615c83d40a586c20674090964d02a617dc7ac817b2136038c1148a050b1200c481080450afa05b40b78149014a418410685850fce1fa446788390fe622bc13f906f02b2095c1828283034a209483386e705521e9c1c180cf0fa10c1681083610bee035c06884dd00464254ada85730e4909fe1b085f704fe225c2509203060a12ec26e84f704d613bc1c180a91815128696a829f0abd038e07180e520de425c13fc69d1886303426a84a104fd029681081491eb200c42fb964d064a513c39282070b52038c052906f03ca099419b8bfe8b5308a402282610a82150c096812b212a01fc01595b2840f0844103906f03ca419a2c4d64d0e561cc418c87348b0b4084a4990608afb0674090964d00ee15f439885f88afb0d840ce81212c9a054c2fb80ed20de01dc8f2807902de15f42c48383047e) (ReplayFast.packedGroup 6 0x1f340ce80cd00565dbc1b3815982b2060e3a48ab682b31f342e240f581fe0e241c380f50f962f4a07fc7cb0f9a0d84066802b01fe0e2c0ac8b79170a05bc58f415981fe0e2c3e68361019a00ac0ac8bd317462cc40b7c6c309d2267c946415981fe1f340ce80cd03420e2c0ac87cd06c216640c18b2482b31f34066802b173e2cb436685130f662e4c49a85ad08c645d413b855681ff03341c680ff02b22d6c5e9889b1181056601580cd01fe05645d18b5311362d920acc7cd033a0d84066802b09d20f2484b821f0a1103fe5a78b8915622d82066c0cd0f82045a066c7c1019a1e9c066839902521d243e6802b0b8a1d9c4248ab705fa0e1c095819d0712373cb8288fc819b00ac3e680cd0f82171408b85e50ece066a066c02b019a352c3e687cb0a12067407f908b135e099c4ba8bf11f3103fe3a483990e6a5c843b18116819b1f342c1819d0e921ea4abd8be280832274460402b80821e9c06687cd033a170423487cb005655ec096812b1c4e2b3c08493a501fd00ae02085830b8211a4015973b09960f2c1538916805700ac06687730cd100ae06687cb0f9a00ac093819d08d22b3c2e085e501ff0f24263402b8f9a01040ce85ad0f96170401580290a420be40ac945507921e8c24d80ff03a24d14201807b05d6131a07fc7cd033a606c263405fa8de017a066c5bd0f9a01040ce85c10b5a11a407f973b019a0f243d187c6819b03345f140ff81fe17043e683cd0f960674171816f210906ae2c185f682df170402085d5054d03fe2e087cd079a01040ce85ad122e0a9ca9780ff2a0a02cc9cd813186ba131a07fc7cd033a2f8a061c5170e86089a020c7cd033a04c42e084690e92030c2c8872f008203fca4b973b0e6a0ac2020c4690186164439b8131008217043e6819d0b7a0a9c0b782010f4a06aa100c4690dca0b0207fc5c10f9a030c098819d07920a84822909b039e05ec3e48f590906134c25240c38b8204c4061949701fe045e1008a21073e27aa07fc5bd249a1f342e08131079205a43a487cb033a11a481080ff0dca045c54680cd2746129c252862d2a721a3c2708115141229c48f341178f9a067498d8107210a1e9444f40ff85c641bc2a5962104321154b3e85a8818704c402085c10f9a06742de846902de030c1c687a52e760f2c11684db09be134c7cd909701c203fc8c7952d060a120c66f40ff8f9a0674114874926363f6c62484a704de408408b811520c241ec3b8836501fd08b6247896505be4c6a0d5c7cd035504c63e583370f9a06742e085bd02621f341c382f50357096c04f4131808216f42e087cd033a1d240d5813106c233946748bed08a2337a0d5c469047e1f1c3d281a70f52510c520413185c6287c83a859919ba2fac5aa82cd18a901063e5804081ef0ea4b0240418b82010407b85bd1c461f3471a8e13026222e446d41a187925dba07bc04115622302020c5c1060211a43e6819d045a0684b9d83cb054e127484d85bd043e06ac36080f71432226c62f859d06c2010464d40f7a10a0164162906f01ee28a40b141ab835628646c6859d1ac906ae6428ca6834308b43e6819d0b821b9c180838d018606ac17183cb20da0cd484240c38e921f342de80c3013e1dc40d08a41151a299a0d5c6e50e920c0411687cd071a541c0ce86e708d21e8c347823d035604b439a8acf11c61dbc19441ab90560c043e6838d0e92067447e965f113e580c08b81ab13e908b63e6819d0b820c04234822d0f8e1e8c23487cd0b7a1e9404f81a72a5a2a34520422d845a170423486e70f9a0b8c0ce8301079a0b0c155811f067655ec3d383d286770f3437382e31faa3f6c19ac2cb0b425882155c6e705c61bac155906e85870c04b90906d21ee1baa116c7cd033a170418084692e76132c1c4957b21ee0f34155891682df16245af839f1989007e00f8059074633e2053c877026a05bca7640a38eae0cea046c08d0b8e0a0c3d586e704920b8c1d582cb033a0f34837408d814602344a0875b0dce1f3457740a38bfa029c22e808d0f9a1e9c3d2842112821d541ef822d07561a6436087911086239c38b82c32f264a3422c86dd0146138c6d0408d8dce0a0c3d58461014e17f41ef824905c6264c1d582cb0d321b0419a8d4d24961d6c49c863b11ce4a3464a808c866b0f7c1d586c10eca105c19a86dd222224e4924865924210cd61ef83ab0bf60b2c34c86c10f22348cad4924b0eb65cb43118cd5127224dc31d89271ae20cd429d88430a2a1824032441787560b2c34c84171a4656a43ad862319aa18ec1a4874d091511762fe85fb05961b043c880c90843220c5254417a47a14e421040c9845a210c33c9792814f1b9c14187ab04920b8c1d582cb079a43b2046c64b045a1b043c8884b0e2e5eb4070808d01921fdc3fd8887116a5aac238845d08ea11cc20b9107014e44121efc3ab0d3212f41ef964a897b0eac3c884bd12725eba25ec22d109647d425e97ac8bfb04e42eec2cb24960e9c62545d78a6e120c50785228bab08e435b87cd0b06171434784ca8b9314643e6819d0b7a236410b9705184a0dbca8345bb8c8e48b447089d48b5740747cb818f20f5056e0ad8bac8b53230409a854a83030b2c0c04589874216222d0c3ad0e9d16261d68b4e85ab162443890a10a5a3f720fbd3531f360dac7cc407d8282050c03e802b0052))))) (q (q (q (ReplayFast.packedGroup 6 0x1a48e3801906ba1dcc3bf811501421e1c0a2823f018254d49ac84ef08fe00bc8b18ca91486107c9a04145a0b201a48dd87730efe04540509535005e147c46a8379029902e6015800700320d74050877f0bb211848cf858328561eec1848419048e0dfca2685f7028a152c19f4007805600641ae80a10f0e02e409f95352e6200bc9b2851f11aa001c2ec8461233e170406981aa800f00acb989535005e11b428f936511820d742c88379135a46ec0a6822505b60bac003813917c642442db80b30c8e148cb6a8d290b4a35320a6d5f7148104fe00c80c1805a030205cc0b90183008446a40b980560bb41a48b73169a2dc45b3402d80560bf417d80a1005e11b41ba802c814300ac237952f02e600b60d387bb08c100a639b85210a3e496c0ee802e8013150c004401981821f143b9877f0f0e0d7400c80a10bea184c01480b9022a0244afb841b291e00b40e483cd2a6a558a05cc5f506ba0dfc38480b881ab10fc2208434817317d4345883b017102d6109888a81430d7437c8225121a163c2c0806880530d743e78029238e467c5f140458b060b72014c787018217d400c835d0f9e0e0417e919f26b626ba00cc77300321dfc3c380c10f121f143e781b30a4e04542e6802906ba467c4d7402986ba00a437c868b093d00a6011802906ba1b9c3098003005a0f1c1539121224e448c81a9001087a039c109814f008a00cca3186072ac619aa016c90b0d1202d200cc1b306ba03043c380190db2242c016802501425d7c05a40a1906a00b400c86d9036603543808829014103568ed890b0db203040dd94cb056a547c10d81b101a90286225835d06ee02844d740d580561f3c3e287730efe1e243ae81b52c020584219402d8366006448586d908961f143b9878705fe2354205851f029a186c017848f2ac61c041e492ab011e045c09f40198366112c06087c50dce1dcc3bf87890f0e0f1c1539121224e448c21e824521da039c109802d05fe23543ae851f0be640d4022814b00321a2c41d81bb080a0754107911c80331b9c36b86d315ce4a9c86e911f0c4e0064445402da24e4484225835d005a00940e282790dae1b4c06a81fd084a3ef486e820b223e12fc4ef42798d1606ec05a84052a3e04fa0e2c025224e43b4109912101ce448c21e844b06ba1b9c12486ad1076237c13c81c50da6035423385eb1122613c57688592002082c21342458f8a0f1c153844b014242120d9c0c10f0e17d422580a10f8a06cc121c3c7054e42120d9c68d0d020a640d140c18f9e1f14c2580c10225068e08b9084818300ac3e7878901821f14c25809f0b261dfc3b985f30dfe1bdc0d1848f0e160d24259872d048a090c13e81d5079a051400a9731041600bc28f88d505da0de45028b3316862c641858b4881830d7437f86f70346123c3e787c50ee61dfc55b984b01822ce4089c1172e150306c2581b3022603041bc8431135d044e17f8109022626ba0d1c1a30f9e11a4231835d0a15068e3bf87730f9e1f143c484450a3a00ac3c4807b00fe1f44281802b034610ca049c02b016209a404989fa829b0fac290814c84ef154c9e7403b89b2516a006c02b09550026004800d007505ee80a817b1e91099e015839684a702ec41384bf16423f7a11ecf9102f63cf2116cb2b1f0107bea3e80d726a64e740a385f100ee07bc1c1422780024c6207bc3ab01ed05260158c05029216945fd4149844e2fe40a485b317fd089e0158c05044e301c58e82532721089e0a485b517fd0526113802b180a167c0158c0702922fd460282850459052658e802b047a2ff428c8c05029224d43ed85e917d21d9c29d4149805608f45fe8c07180a503c5ec823f0b7a2fe40a48c0312160a1c5fb423d8a8208f2113c7c5180617041134253926a1f6c116423d980e2ff45fd802b03d63012116c8f9281a2fea0a4cc0709d21b0c0a4802b0b3e3012113c02b17f213a460292cb00565394602421f826a0d5a10cc02b17aa04d46aa4201805630d461b8c311aee5e7a0e8ce1f1942079c69c41a1a0763d3c0bd90628307239c4d08252825f312c3d8412b89d2131426084a3025d03fe37083dc81eb0f240e740cd889a299a015c7cd0056060c3e680ff0e92067407a80cd156e04ac842820103420dbc0e84201825603fc3b38749156e146407a80cd0342281c4b4801b03a31d9c3a487cd033a17dc39a89752c9906863e6819d02a61e9c98d8a6b039d04ae2df83c90f9a03fc3a48ab70342067407a802b06ce0dd417e95070f9601a40958509199e422c24c84eb21ee03e20d0c7cb03421f3401581d10a121d240ce80ff0ece080439a8075211643dc24c42018402160c3e68749156e033410c8367014908663e685bf07920a82100c7cd0ece1d2455b85bf033a03fc06682010e6a073c2e483c884031d2455b87670a3203fc089884926a907463e6874901fe00ac35a85ad08c61f04a83855702d2068428c8ab70ece21241768113071a1dac10f86bd1b12235c71a41a180561f340c1c7c10b8903fe3e6802b0f82171428c876705ca14cc0c182f905ea1f2c07a80cd033a03fc2c884a702b3421427b931a81ff00ac3e685ad0b061424822854d212d03d63e080f50f9a067401587490f96541c2848267211503d601580ff01ea16b4231961502b103d63e6836101ea03fc1c381a10b3a2d445588b628343) (ReplayFast.packedGroup 6 0x125c52182150a020abc0bf81fb0fd2590445780fd2172094c116419988e2171cbeb843b1cde161434886e901fa084c32788af0e8622543f4864d12de2c449838198854b16342d9947d0bb20a94b1c82d501f211f40ad41118c421fc461c811085d71dcc00394870bb20d6c2fc82eb0a7616342f842eb8bb216d41e48117263503063bf8773000e521c2ec87cf06b20d6c3c383fb05d6588cbc4807b0bf2030494184b90d62101c452853b0859030652082e306220c6c16e858b271e188409480c105310fee00387890efe1dcca4385d90f9e16d41f5939b022e0d6c2fc90850f6a4c6a1f5c3c90a660e1401043df8b160b92015c02b0af90f76015846087a700ac28d43cb8056293a0d7c02b035d0eae0158a6c874700ac67a439780562b721c9c02b30790e460158484871b00ac267438b80560fea1c4c02b09e50e1e015970c86ef00ac53a43658056288a1aec02b13f509ce0158272867f00ac706432f80560cba191c02b06450cee0158e0e866f00acbde433580565dea189c02b2cb10c2e0158ffa860f00acaf3430380562f9217fc02b0fa10b760158392859b00ac6a642c38056341215cc02b1a6d0ad60158bb8856700ac64f42b180562e82155c02b16910a860158b72850f00ac71942858056360213fc02b19e109e60158e1484df00ac5d7424780563502122c02b1c6d08960158bd4844300ac635421b8056348a107c02b1c31082e0158b8683fb00ac5e641ed805637aa0eec02b194907660158bd083ab00ac71241c9805638820e3c02b1aa107160158e3a837f00ac6f941b5805632b20d9c02b1ba906c60158e46835700ac6cb41a7805639020ccc02b161106160158b5c82c300ac2d741578056369a0a7c02b190505360158b94828b00ac68a413f8056358a081c02b1ba103de0158b2e81a700ac61f40c180561aea057c02b178d02860158dcc811700ac696404f8056384200cc02b1bf900260158dda800f001c3b9877f015e022c3bf8309015e00640038787014200242da87c50b7e1eec3dc812900de23542c0835d08960db4027919f0bee106406b8027056a56cc10d96970361002601580a10efe02bc00387730f0e03041b388d50eba147c2bf858b0b8a178c06980f7072e09bc00497be81ef00ac25040d381ee02843bf8773015e001c06083670eba17142f3846511aa15fc00c80d328fa15ca069c0f908ca15fc18481e313da14c40698f9c81ef02843bf8773015e001c06083670eba17142f185e708ca23542bf8309003211c42b9947d08fa034e225840a818300ac050877f061202bc00c800700de16042ec846106ba467c2fb80d70d120e5a050c02b015e001c2d980a0815f00ac1c88006815b00ac1c840198056001c00c8390812700ac5bd8b87170a2de447d8b7c80331dfc18480070ee61dfc00c808b8b1a2122016c02b020500660038787003208fc1ae844b005a1f1403585bf12420f0c37185c10cfe013c15c82b50832086c0d880270846290a027c16326bd00b601580070032112c3c3802d0fa2118409185b10b6601bcb9f839906ce23549538a4313a624d43ed804f175a2d54a4f8bae809f00ac6348b7317a2270c5ae402d8056001c00c844b06ba08fc3b987870f9e242c1b08a75005a142c2248266805b00ac11f890b0db216f4341868f0d221a9c016808b009e2e945ab8bb901b22c9c1818bb4811700ac49c893511d21f6c3ce8b2f172a2d745e381ed175d013e3ac97b9250a2d9c5b1813911762dba00cc02b009e2cf45a4873f00322d2c04586e70f9e0614a2d892322b65ee459a408b80562d2c5a487d108c22d1c2d885b300de15bc34a8b3f073228e200cc02b009e2d2459e85b50f8a16fc1b08019168e2cfc47d8b3a809f0d2402783610b6a1f3c091802b07561b3c93a81bf126a0b147fd87db18d22eb2037c0832fe20f4c1c1846d08de00be17e802e809f00ac00385c700de022c3e28019009d022e2e3802b000e1f443bf877308ca1e241ae83cd01ee467c09488d506da0e5c35689cd0a3a593455981ce80df00ac2e3877f0ee6119400387890f0e01bc55b85bf0a3216f41b382fb0fa20c4c1ae844b01ee1b9cab1919f01ae2164b2681cf13de3e6c849909d20c2024c183919d015d01be01585c7000e02b406087d1009f013cbf887b90252293c1ae82db01ae0e5c015808b0cfa16bc037404f8056171c02740c18b8e02e63e285c4815b00ac2e38007014300643418396805b00ac5d88b5f04fe2f5200cc02b015900262258110800f00243bf877308ca00642da8007033a006e53381c71481002600c85b5157600ac00c85b50b5e1dfc3b98465000e1e2400d807f00ee055c2df85830afe1eec2e088d5140e2814211896901a603348468f99203e0024844401b8afe001c00c877f0ee623541ae8a0712d258049ae874500361eec20c8a05056600a63ff90848033066401587730efe00a408a801908c2001c2328a5c805300ac00c84610efe1dcc232802b0fa2179c533400780560064003802908c200b4a6287bb289a0752016c58300531dfc003806911ea1dcc08a8221003202843c3835d08ce04fca9a802f03b2585c1ff80b31481001e00c835d000e02e40608145005a2a8401488d4828b08941ae82eb05b601a48e391bb014205145f19085016609b41d387210246182a0a2c35d23760e9484240c18172)) (q (ReplayFast.packedGroup 6 0x2f841d485bf185a25e40ce87630292306c8d9815b018a207c61d81f710c21b6c03e9255203e02d45f641d18b6a2f841b0819d0752421209fc5b506c206740a485bf074a04fc3b183c3069a099c842413f985a04d460582dd2d7a493480f40c98d8a0322069c0350ee902d605a807501a6169439f874d05ea2adc0ce95df027e14ec3aa87630aa21714052846906d20f340e885910f8e198c3488ccf27f2295c62040d3816a1d3417a8ab72bbe034c10781d5124217040ee81ed2842091cbf5884c83ab083c2a885c5048a11a43ac8c95050e07443318369014907460ce838b02c204fc2c840b583aa167c05a874d05ea2adc0ce95df027e14ec3b187650b8a11a42c8816104320e0c11f97792c16419c58a81d1284a4ea464c42198b8a11a407e82fe827f1cbc094857f0b160da4113950f0c061e343dd813e83ab02d43a682f5156e067410c806f0f760cec13c81d5044e15a413b90b4833316740cc42198b2615fc29d87550ec609e40ea8219117d02d63a682f5156e577c12a87ab0b8a0bfc15b80b50b2616742cc80830cc603e215bc7590eb60ae205ac6d7016a11a41d6812f276e1ec415f856712761f7c2e884e303760adc0b080830b2213d4a6d42b7951214342bf849a84ab167c3d582f52bbe1d341d682e1056e0b1c6148ab718421d64933812f126a0afc3ed813b04aa196c54485c4858f31a4491915b2f72052215bc59f284e1f7c95185cf087a159c1d682e10f560bd43a6830114b2248c497915b110a5ee491f926727221ec41eb83d90eaa0d240a882c705921d741ab886910da1e3445888d305fe191432d865509e215c4be88e1a818717ec06142338d9e08cc12689230e1e1e6a154c2d70db21dbc41d42a589d218c2129c19d211d04ce09989350e364a548bd423384660edc36787ae803b1a5400e41ff8f8a024e2df85b500560d843b18093069a06940ff884103b209bc15a818509d22b420ffc929125a216c3ef85d109d207fa0d2c2b117324ea45cd40938b6a00ac1b08093054a0694129839b05622e641f78b9a854b23040ec8bad176e01041f742538b6a06740158361034a13a41cd90852fb6260c05685830afe0e8c121c4f72c9906965b38b6516d223ec15040d58a0203540d29148848340fc837818d1f2907ee3bf830883cf072446081d9036a06fc0ad81a6818303049a98382827f13d417f411199ee04446b2813f03ce357cbe3930c83cf04446b2813f03ce32fc3a083a72e6e358400a81b728ce215c42d915b125207ea0f3c13f03ce27fc60486a3022235942ee8d610f9e3574bdc89350fb653620f3c1e7022235943ad813f1706090c12093e70bda19146b08695133a5ffc31d805903be0afc37282351d15090e0888d6517063024c0489350fb6090c2ee8d60848704fc3e78a591ab9090608883a71ac907ee3cc86672491079e0888d650eb6355c0f38b8303f6358412087cf1ab909060888d650d9a04fc2cf928505ce24d460487db27b64e7c65f85ed1abd07ee0888d650eb6365409f86950481079e6ab81111aca04fc0f38d6103f63574925859f118a24d20fdc13f0d2a07ec49a87db0483517407c41fb8222359490f82a883cf04446b28d570d9a1d6c09f81e70ca2357c39e82d883cf04446b281e70eb604446b28d57027e1b3420e840d0f9e35742cf87ad05ce24e460488a90d12112422c936283cf04446b28059077a079c6b081111aca04fc3a980f883cf04446b28059077a355c366875b027e1b4c3e78d5d241e24d43ed80f90e7e165c716934d1abe601c604415b83ce1b2c1ca41118b6a35742df80d9027e1f146b084d101f10406014878c817f000405f85f0818308fc9ce40bf82a64c62014c7730efe001ca4380b5061202fc2c1857f2bbe2354188831501821eec3dc85c1135e51f402985f7281200a2060d5df022502fe00380c10b1a02fca43835b0ee617e42f840c1817e001c1ad87730bf2521c1888a40817f1dcc00383df016a030405f853b11aa164417c84a6817f0f7c39b85190a42147c11b80bf0cf61ee44e682fe817f259405f833080270bd400940b5816a15fc2f78773000e0c4429d85830182521c1ad878702c2044408083dd0486242c12085f5082a54e41fe830c82031e1c003835b290e02d42c1857f0ee60c442f780c102c20444180877f0f121ee43a28fd9208626bc0669091211a12a49d1805323c2421c83689ef1fde084c29781008223138c06640fd87921e0c1e640b58f121dfc3b98007290e030407e87c502b61b9c3c381110a760d3428c851f0b1a162c010830901060c6c42c8071002a0f3425787090f060a7c2048e6f087617c49d1852510f60adc4e591bf0c4a07ec1b0837708ee12dc20880b483f7078c23e838b0333166407c415b863a149c2ff8519013d04463c48773000e521c06080fd0f8a0b7404f85190a66068a07ec0c1290e001c1ad87730efe0bfc2fc87bb069a03f2060c00701821dfc3b994870bb216d41ad83eb2736045c2fc801b039e163418840c18bc6001ca43877f0ee617641ad85f9018203f616e801a8183521c06080070f1216cc175877f0ee616c42f985d906b617e43e785b50f0e14ec094851f0b1a00841e6831b02220a94041947d139621642e39639104e03f421d8e6f0332056c0f189ed045a05e48268a45239a010c3f540fd904e11c442c85c723fa) (q (ReplayFast.packedGroup 6 0x258487e801707860d320eac1d911820e940e4804f037e1d0c2fd81d9118204d428b81df0102069c3b081d524fe217c4328913118e1e449e981b10b6a0a1a040c4130d9202020eac8c105de09fc3a682ed009e1d0c30385fb03be07640e481bf0a2e04d43b0819703aa103431c91bd0a92123446483e910ce57fc1a283490f19075646082ef04fe1d3417681d5036246c40ec85b50042163405a41d591820bbc13f874d05da07640e481bf009e145c3d586cd07ee15a414387652d4e12341a18657114a17641a6858d0bce0f341568f9d0a524c620cbc1d90a2e230409a87610d0e1b7c36d8337036250441e080c50f2224d449d891310420bb40cb81692c9107460ec88c1009e07249e982870b6606fc43093d503be230c09a87610a2e25ec0618549034e0714206980e836720740d5419381f2036428b814503660fdc06c40698bb201a20a8c2f50655019e033878281a3008c0684137868e17da07fc137051502ee0d985a304f1024e4f38889137d0196001822480ab453c05c40038b6a064c3a587630f8a024c185815111ce076415586c506c25d5c0a686b100ca000c05c84e90de2191431793e7030a09bc0ce8ae9023e43dc1328fd4800701943e280930616054447381d905561b14bab814d032623b442586e108be144407f820b00aa28440ef80bb2c3607f400186450de2138c27085c3081a18a415a40038d621d2c317917104b2097c1ff8003046d01960c987c501260c2c0a888e703b20aac3629757029a1ac442180f71032191431781b700c9064e3e2809306160544473884b03b20aac36280af0d26130c37686ef03fa19147fe81df00aa082c2da83612eae13a40a680b90a2203dc18388f682a311e43e281d902a213a409f415191ba17442e3802a81271f140a883c30b82024a0a8c2a1041616fc3b1826f05e61e4c0c9814d0dc61f140ec82b5008e1d8428b85b506c215a43f680af0e960404322865303fa229c45b80b9120a11a48ba89a302a1064e0c983c3034b17040ff41938e42082c07b87c503b2598c1504151a5be03da09fc5c10171015e90f8056817302e40a88ba281730ac409f836101722e646c9892322b607a20a8c5bf027e06941b040b9856202e409d815081732e7c09f80b882a316fc5d1413f97322d9415887cf173e1cfcbfa892322b6492c2da8ba2827716c409d85bd06c200ac09f892d0fbe248c8ad92852f7249d42e88b6f166a2d9427484e5047e1b7c460868b16c504fea2d930d17524f6c47c884116aa17b4592413b86c204ec49a91750fb6516c5bd83a122b205a428c83cb12022d9a09dc7ab1442495c09d873f0b7a2de4a818b64827716f45cc40c7a1320a5484d4057a4962da201bc00703da0eb402b803707ad015e00381ed075a21fc43e87db22b645ea01bc1f7000e07b41d6813f006e0f6c986892b124624bc474915b103622140639257250e0f640ea97af2826503c02b8151027615c446888cb10a6201c16880df032623340ca413b888210e44e84057a61a24b43ef81d10ba6039c1688855116a13c44c3843713a100de0fb813b006e08042b3805684031d2c100810080af04ec3a581f7027e00dc03a81d10406083c005878505fe5c4c1ff819d00ae24cca308be2841f07dc09f807503da001c61087590b3e4eda100c65b05fd07de00381ed0b62171c1d6813f03ee14544c8899518421d64943812f126e24d449e88c30fb62214986979f07ae26041ed8203042216cc3e78401182e30a495382cf27ea309c23584130c921fac2a241f7800e07b42d8813b027e014c10c8169040104ee3988037027607dc0ce8767041e1a9408942198bb235fcb8285e7028d07de0038037027617640f685b1075a083c0b480690792285a09dc7550e5e001c0f683ad03ee08646bf87b1126a1f6c1d8813a843307dc2d88169041f001c0f6813f0403052422a8c2083ef0b7400381ed006e07dc0b4837105fe1d9c3b285c50292198c22a820101b107de13382dd016a001a0f6c13f006e30aa0e8c6a10b3628f209fcc69006e248c49691910fbe07440f68597238a30dc3b38519000e171c01b819d00a604fc5f997f721ee303ca2187352e420c3cabd85bd0bc226ca09fc19d027d07b60e88037188205ac0e8c92322b6001c1d69257250e07440ea85b10b6630620eac1ed185907461d6892f110a24b43ef89231036456c49488b90e7e165c57b8165281e07541eb83d90ada15ac3d880e704221c64168968b10a2074441241ed8b7a306a0eac5970ba107464468043032904fe29d811280a7014c16e4131a8560f0c2af849102624d02029c53b04cd001e0a480371662001c1b0875b074e16cc59186cd12362c92003c5c70292014c58d834b033a099c0034053966205243a6859f12022c7c17a8ab7138100de01b813f0b8e067416e89330b7e17043dd87b70b06014c41e8a0503fd014e3dd87b90f8a00a42638053229a04b45f1415b8bd24944bf64037827e171c0ce80370602099c0a4834b000f001c83c4037827e00dc58d874d05ea1f944e04037827e171c0ce85c1006e099c49987bb0b06001c3e28907098d00de09f85c7033a1d8c29d83b9006e4ea45ee859f075215fcbed40378ec614ec1dc82f50e9a1f9409f85c7033a30645ef80c50b3e0ea40fb855b016a00da09fc13f02b60b741e281d082b704fc2da85c106c2) (ReplayFast.packedGroup 6 0x21e4003822b01f607640d281df1122246413d864501d2023ca3e81ed01650656032875b05e64e2c1558195053e4a8407b429f84aa0a52006c1a70019005eba28016801f1b9c007406780ce005a14bc2a9002d042e085801681fb03f400b42958892005a147c6e707b90a2e27a8016850f1b5400b427d84fa005a13fc6e707a509e69c3801684cb0a7c00b41218dce04820ddc1bb002d097e264801684b327f400b425593ee005a122c317002d090e4f480168483273400b423b931e005a11bc6e7157d03ae0758016844b172c00b42198bea005a107c90b002d01c603880168407237c00b41f7852e005a08ec11d002d07b6544801683d31b9c4cc4015802a005a0f3c709002d07763c1801683b7107400b41d9ae8e005a0bbc177002d0756396801683a35b3c00b41c9961a005a0e3c6e72bc10716373830a833f067c00b41bf8d12005a0dac683002d06ce41d801683631b9c87841ab8c36005a0d3d2d3002d069695680168333196c00b41978dce0bfa0cac655002d063e3e2801683171f3c00b415b8e0e005a0a7c701002d050e37e8016827b1be400b41318dee005a097c6d9002d048e36b8016823f1b4c00b40fb8d5a005a06bc6ab002d02f6353801681471b9c171406b8dce453201bc2d7002d00be27c801680430bec017400f801e1d8c3dd8037025201ac029400f81ae003c05e80210146005c34a85c10b7e53a449689450fbe13a464385ce814716d40078021017a005c03a94e91252216c2238c57286e3192010c00f004216d40ee4021817a171c010867d0f7e028a010c19d0f5601943b182e3060641d4836805304ce161c01040bd801e035c2da8389017a077206bc76307861c841dc8053006d03464b18724814701ac3dc867c80fb06641c5406b8f7200dc2da819d0b824e6c00b85bf03fe00a4035807d0146343ca508ccc814701f428480170b4e028c24c84e729423472051d07d216216040b1407d8a12091c1c3895a80d716d42e08509001e005c03e84eb0d2e425c83e859d074a09ac4a2806b044101f62da8509002e003c06c80a3029e05140ab807d026a13a481340a381b24ea407c4037834a16d40ce85c1006e16fc9268029098e4d0ca8c4085831e407a01bc1a5285651341718085002e0c0c1658036810b0dfc343868120a643b4836818b031a02144dd8f88801f003c14194a3285a0b8c2da8017278e0344aef82db014603ec1b040a38506003c17180d12bbe0b6c2da93c7294650b415f80170d8a1d8c3d587bb289a0cfc06b8a130e5601942cf80a281f71eec06bd5df289a0cfc06b8a1314be5a9206bc33f0bee0bf409e40d18f76003c14182e301a208e413580d681bf0d8403282a50171035e3dc882881a3003c141942d0ec60b8c9cd86050b6a4f1c3dc858f11fe29a2007c017058a003a062c28f0099029e1be80b5067d003e14180a7001e1eec3888291057a17049a9400f8f76029c3888283001e09042df924c801f03142e180c101ae1cac03b800e818b05040a1807701a1029e2da800306c2005c36287630b3e03140ce80a705121cac83a83990b060cfa062c003002e1b143b1874d014f16d41b0859f002e06740518a1320d9028ea748ad3125e1914442925d0f1900863b1853b016a0082040c6930145018e3b781da809f16d40914013870a004a020c5b50725001e00380f6807f03ec26b4017810223040278041014e37ec09a8761009e2aa45568017074a018c2e38575018a499c44c8455025e5ff466d893506a20d3c0b488230fb6577c2d981952f3e4c340988dd901be00fc704938d0d9a35fc200871307ee179c2f192a723be1faa031c04f074a005c03a82ff033a056c2cf876319b6018cbed853b0b0e02d2062c04f002e13b42da8e12814f013c5d64041809e35e446080410102013c6fd8bad014e44ba040c5bf0189013e08f8017009e165c420892301022f4c2df93a9176d047e02785c705fe1eec00b804f0b2e1cfc3cd892d0fbe173c2b385c70ba250bc271819d210a120c17f87b9199e16042bf85830ec602b416e89650485013e027811f002d04c601b8016809f05ac027411f98d2248c040d15b2f722302027c361002e013c69f8c1f225d013e02780811b120674031838519ca047c6678fe52af6463c1134063999e094a027c017187a517c491915b2322065c6518361009e38d4bdc8d3e809f30f43b1819d034e36241dc804f0b8214ec0298ccf2af6018c09841a784625b6a0cbc361002e30f435185db1b120a0c040819d05c65b0c6679074809f0f0c02740818b4a005e0408017018b16c417f40818b7e005a027cccf00dd005e0e381d9039206cc00b81b10b6a072409a804f078601f41d297ee80fb043c9268920809f01f402781e680fb06d41dd80170362072409a85c10db606d43b181bf00fa03143dd8ccf1f164d4c037404f802e17040d84017802e06ac11d88c303a1005e0e481350ec2005c0278287071a22fa00bd4130392013c28b81350ec224dc46185490b661eac0e481bf002e104c0d34017837e06c49f689371186013c3b281c9026a06fc3b08517002e152420693f50c8607142fd8743032d005e0ec81c9037e013c28b88c1026a1d840ef8081034e07540e2801703620efc9f686cd126e0fdc4308567068a0d2449f401783aa07140e481d9118204d40278517037e077c04081a70ec6)))) (q (q (ReplayFast.packedGroup 6 0xbd4001818b0d2a013c360802d000e577c9a78385275e05c41cc80130eaa550448d873d175100b6017800303160094014804f0e9a0924165803f0bce00b429f804b00d641b201fc0290bbe0152016c2f5005e000c0c58025005200b419382cb0492013c231817302e20dac1b8803f0362073483785a52f9500fe1fc80a300d600fc1e794af038d00b6001818b0596092401780250052013c3a687c900960154035836b039a41bc1d3802c80ab1a540378dcf0732536c32286330e1e18ea025c60109f64582012c0250b6602e42d8800303160ec4a74892322b6015c0274025802e000c01783ab033a0d844998385000e23e449688171256228417a874d032e00a455b804524ee02a4a2280b91ec6046409184a5016e40cc0758327004a06ec0eb404580062e5c06c81eb01f100be3a68045102a00bc0228003001a04ec5c4402f808a164c006800300960bdc17c8b61031e53a4497888515c6033c02c81110dc612d4017800707325982022c5d90b26000c1b0819d008a015400382dd0d4623e4089892b11ce063c046c2cb010321bc09f4055801a011402a8065031e0a0c1b08003058a1ffc1444065819e0164390811080ab00340228b7d06c2000c5c481eb16f501160ce836105ea005c02a95df070a4ebc0b9858704b607cc1e6828f008a0c841224055832e000c003836100aa2eec9d48bb080ab000c2c988f929c224b43ef892322b60d842c985cf2f7205842318b6703ba15a459f4017801e063a006c35f001a005c02a839b0b6a02b40ce8c2e802f01541cd8003002e5bcc43f9503001a46145af4055801a0d7c0018b4d00aa045c0998b7480ab063c02a8b690b720d840068b4d05e2253400b80030d2a527c2e0839d1256248c49780b903fe22a44739191110a1b0c1cc886f26f2254c167867706aa04aa02ac00d169a000c0c78695293e17044958923017222a447391910d86571459a81ff0dc60e644a986770b6a0d84bb684e90c8a130420684132d4e2dba006c055010200342df8b68801b02341b08003002e00340038055010200b43cd892911722d9c29a83ed1a5604e49a58b630e42019459a408d8b6a020602a8017001a001c1af8003022e2dd409d8b690eb25bb407d802d000608cc1268b350d9a08d40e940558736000c00b9503001a001c1af805507922ec4b9485a5177646dc2d885191696065c0464055802e000cb7989050b6a0d8402a85c1031e191454880b880ab1d342df87630202011c0c7401780061cfc3a08b55000600340038081002e1c54387835f022e469c33a92050c3e0152046c255037e0a5c172405580061cfc39e8ba902762cf435993e713fe2e9411a868f0c8a01545d5408180061cfc3a0873d001a001c5b38ba916aa063c4ff8bab075e2cf437187212869005e001873f176100360018231001a0d8400b808116ea09c49494081800600341b083a101021c3c38a94fd12462962040c003074211ec49a938d15be248a032c39d031d00be2e181fe802f063c001800d06c2005c2c988f91246464496f86a3059624ac473886f0519005e006836104920d7c00182dd033a24ca006c00303160f840274003801a000c0c5400d8542023c00680af0bf6000c1378743002e0ad4017814d00ca0e9c0d68360805f145c03283a70eb61e4406b81a7127224dc47688c3122a062c1b0856923f6151c206833d03b607f434f891901721914091802f08be0cb40f6863709c1005e0478293032a0a82001c26f054201943ad83a72422000c4da818480070194150875b074e484449c88e711d200340578693011e09bc00b808d03fa000c3228e590101023634995010c8e0206003860f245a06dc8d1814c8007000c04782f50e9a0194150800d0eca1b7c04094c32bbe03dc8ec862306920c9c3c685272b69000e006808f000601941e682ab2736023407b40818eca1d3408a82f5091a1b7c52194c307d207d42824017811e0bd43a6800300ca0a843ad83a7242224e4473800d015e1a4c36082bf010218ec0fe86450eca00549cd80a3047e57441284015879a0a8c27e400d854200340e280f70bba0192006c1c501ee023c1508065074e02f406181850e9a0bd40d3893d110a06ac00a8199039600340ea83d70692005c40081a9127e18e4221855507ce102a00bc1c50542023c05e81a7002a03dc00681d5025e08fc49e888500ca0e9c1ec82bf0376133400b400d80ca0a843ad82ab0f16003449341d38d1e02e20d3c065074e1d6c92493d70d9a0aac05c846903a9030e07b8065074e1d6c1a591510556069c0ef834110c2030a0d3c12f047e02f403281a703fa1b1cae082bf002e09f40dd41c5811e0a849a78195830a0d2c061885b286e09ba061c065074e2202047c003054201941d3875b04160f240479211127224f4476888512da001c0ca82bf038a08d413f80c3015e1acc05693e713fe074c32281fd04f624640ef84888187000c04782a1041601943ad83a7242224dc0cb82a10b62030a13fc003011e065415f83c90052065c2f384c6832b0a84047820b000601943ad83a7242224f4442896d000e24dc36082f3234e0f54ae0863b06920614322874d27ce09fc05780c3856a030c137408f8542082c03283a7081e21f404783d881d316dc13d408f80ca0a843ad820b05e6000c9c582ab074e19d490283c9057e06540fe86c72e5a) (q (ReplayFast.packedGroup 6 0xe42c1965f094e022625c81f92c3d00e60ce818f001e00943b1883d000600b42e08dcf0b2600e416e86b90e421ee4027809b026d00e60ce8003009e2812016c5c1005a063c0078039000616fc4eb881d011100b60c785bf046e000c275800f0072207401640899bbe036201ac035208a05b42fb90210b6e15647ac87f304ad021624d85b705020222020c383021e17da009c0130315009e444801380320ca2004c0130bc6176432285e7000616c42da85b3004e03e40208009075a0b82020d6b71bb9009e0098003004e1a5439f879f1246456c0b2816a804f010400985d90bce000c2d8808b017e089ca9e951b010a02cc03f802708060b52045c76f000616d42c6808b02e6024401281af0a660562045c77b0ede04542c68003003205d41d68849210900662c685b514fa126a009c0030b6216d42d980130d8219141d880090b4600a40458192801303e400c8009154a2172045c6c1066a168c294852b0eb2055c3d6846b1272040c474893f0626183405040858b620502041d5ff02be536a039c3d10495018e03181e3141612b429b401d831e003c00e8024805b2b24687401d831e121c3b1874d020219142e0818f005a16d4007800300e60e5c041801d05da34643ae93a91a3501ce0078cfd00e61f4c0c08c650e420522041c6950b3e536400e892319f246440f240739a3a01d40dc8d0e805b16d40c7800f0586063c2e08003073e086c139824702de052401687211c2e0882016c08b0ec6051434b817d0b2a08848c586e311ba228447380730c6a5db44dc802c8103067caea4063afc64262030c5ab071e08547ac8031150a03947cd822921320c1406e826080b329ac2464037806e01360078196806f01640c5818f0472080c01b800b0b8900de11c820300b200dc0c5819d06d6063c001804d0b8a01842c1858f0a4601c42eb838a809b03ec11c804d026220a2026c583031601640ce802902a6265c11c8203006e0dac0d2836f031e09242e2855d0ac2163c24d80d50476272c03184b7009a031423b80430712084c2138fe480c7054c01b836b034a01d439180c680b3163c02c810d04ee08e4145825906c6079c1bd4059831606740c780590ee21e243be80630af215ec3ae811d06ea131a031c23901f6090202cc18b031e03ec11c824104720164030c76702e205cc231851900e2160c2b284ff021501663b3818b031e03ec11c8ff3005214640cd820100c605dcb5294fe806f0dac1b7838501f608e413e85b700b21a1401b820326a500de01b825f03b206ec199405f80064bcc2db8a8a80b308e40fb81bf0181015e0488003016229ac9d9849b00ab14dc14886e914190146001947d171617da027c7bb032d00b609c82cd028a16ec0454025a90e00b4056802500a2013c8e384c680a300b40568025000601442e09343009e42147cc918f010901460568112809f000c5f19085189201162db9517203d00fe22980511012088c417403b845a3e92016c0ad005900be2298098805b521c0018025140a463c4d79085208606342db8f9880570a2cb5240258f760f2200bd2bb00c1004e1d880ba801b1eec9d9400794ce17c41f1827500bd000e006802f0006001c00b4003805e00b4006800303160d840098b5503d62d5a003c02f005a0034001818b06c2009423181dd0056001ca708b3d03d62cfa015c00d004a118c0ee800303160d842f4892322b600bc33e811f250a49d45a24025800600340c583610bd224b43ef802b005a00940098161008a094c8c68267036a02e2017c02d004a004c006800303160d845af8bb100762eea016c003001a062c1b0802502762ec4a2d892910b6004c4db4025831e00360018013001a003c0128b5f293e24a442d8b75286e2ec2012c003002604ec012821d2fe9009600187410e7e2d52006c025032e00340178006801b00340168064805f003401283610006004c5a7949f1256239c34a808c805b00340018013169e527c49588e7004a0d841628695010100960018013001a2d3ca4f892322b62d8492585b51711004e0068013005a2e240128003007e2e04986892b11ce00bc08880cf0d8a0b14bab8478805f000c0068013007e2e04986892b11ce00b45c480250d2a00bc003804f2cde0192027c00d002600b45c487630e9a19140808025001a004c0168487171100be001800d002600fc5c0802d17120094017804f0c8a11e40068013005a2e2401f8b81004a000c986892b11ce54045c182cb0d2a1d3443780b9005207c2027c2cb261a24ac39e81830ce6544201fc00d00262d840168b89004a1d3400185b506c200fc32293e7000e0b2c02784012d1a1fc45bd83ff036e1cfc2cb824f045619cc06f86e10929013e1b0800d002600b45c4802500060c8c08880cf09d6197201fc361001a004c0168b89004a00bc001878f007e2e0c32989ff000e0b2c0278323022253a479c80cf019224aa027c0250596003400980030fe22dec0db873f2a2219cc127403f801a004c0168b89004a000c35f815500b21b8c5bd873f0b2e51acc1282bf240e001a016c7ab004a004c006800316c2045cb9b873f16f500960068013031e2e2400bc0171246456c00697b916c1005e001818b06c20034a2d8b7a802700bc0018025002e118c0098361033a24cc2cf81970052035c0168dcf010607242ab402d86d6262c09e81cc8027) (ReplayFast.packedGroup 6 0x3c0a9800d0bc6000c00c81bd002a615c2ec801b00be099c3a685df071e16c411384710b8e373c025851f010601fc0358407042a3fbc5008f9d04220174467803d0022169416583912051007600685b50032000c009800f02a617dc1e685e3037a0054c2b85d900360b7402f826706320c943a683010bbe0e3cbeb832d063e08546e7846300960b041f2829900fe1b7c15784071fde28040bf89ab0c0e081485487e710d620b402d81c1202d006e00781530026000c00c800d0bb216d400d85f70792577c55e401b802a00342f185d9085e1ae40078abd001e005419280ff01d100662f3800c802b00342f38013001a17640a385b7001e054c00185f700d21c72009c00d0bce00342da800f020e007400a84a70bc600641e68013030e0a8c33e88308033003c00a8029020e129c00e801903c20544abd4019803a00a42634015803a003400785d9003e00542d99343004e4d040f7807723d2049200ac01d0036493480f801d001a17642da801b249a178c845802f0032424421f8013002a0f3414e89f9050627842c785df00663d8c006817f0b8e006c92689f9001e041c2ec8fa5216a41a40a5820904c2032c1f984bb0852049a019c00d0b6a00540bf85d92116424421f83cd053a278400185c70072120484690650296082413087eb026a150c2d28033211100e64f080391ec1006600c800c8073052c00685d9211610f42da83cd053a3d4400185c721220054104817f045e1fac09a85430b4a168c7ae803389620512017c01b00064934a8c401f803a00342da8112803b003c00f8b8b0039007e00f800d0b6a006c9d9800f000649341b785b30b1a178c24d805529824d0200fd791003a00342da93b3001e55ec9cd806b09f5007600685b50b8e006c9d9800f020e576c001924d0bb2009454f81172cbe1d3418c85df0b661634030801f0919006e2d8800c801f00342f38029001a003c2d8924d0bbe178c01f85b502ce006c00e802f0836523c59c979104da5f5c24b810506e65a949d7402f803a003c00685b1249a000c01f85d91482143c0f480ff04d60cba00ec00f001a17642da83c90039006e007800d0bb216d400d802f003b045c00e931a805f003400785b1249a178c00185d90b6a00bc01980390a1d00ce007800d007e16cc9a0402f801e00342d8924d0bc6000c2ec8a410b6e00ba00dc00d0bc616d49d98012801f000c01f800d0bb2171c53385f10b62177c2f18827009e00ec02180e1001e2ce40208367003658e4026800d0bb2178c413803f14ce17c42d8804f001e2ce40208367003658e4374803b01c2010c2ef85c70cca07ec24d8a95132e42e410880330fe901060208002801f00342ec85b5001d013e00685d90b6e17c201fc03f0bc6003201fc00d0bce00fc03b800d0bb217c49348003148216d49d98a852636025c076811706de1634042403f81b601dc03c807b001a17642e380f101e6276c01f88272c72000c01d85b10bbe010c0a0804d90b2089c4f6817915021e1c0198211152900fe03d807900ee276c07980f1001a16d40019269005e00e62c68056805f00340099518803b0244012965f03220d94174401b81e609a40908266801f045c07a400d801a00e4001801b033a065c0078a130f7600943a6804d0bee296c2db85f102f600fc18e94db00be00bc06880a506720072026c7630b7e0d0a00dc19d003615fc026803f8072009427b8763032d006e0068003007216040148197009e003c3b18a130f72006c2df85c1004a0b7441e896502c61d342fb8167112e1e340778a2f007d003600687ab032d00360cb85bf032e0144926819d0006003c00e83a5001a0a1409a804f20410036001803902d2003c00e83a50ec6284c012874d0202191408a801b05ba129cbd188bd08b621d443b88e710421bc48be82bf05660034472405180721a5402894d90b3e248c8c88197001e0b7400781690006007422b88bd00c9014601c836100a201b40cb869502d2003c00d801d2252019417993790e7e01d2036c54f001e0ed41cf806480a3013416e404782ba479402387670ef2027a023c20705a500e60cb819d000600741d2804f210900d60b0802b94ce00ac0664033806605e4826852d15fd00b613380b505b900ae0158583033a118c00d802d004a513c001803504ce26bc9d18277136500d60cb82390d720774120800b0fdd00b600d84e3033a00ac0cb857f0e9a160c3c287710f9214ec016800307e2045c2fb85b72c9900b623183c7041e099410c402b833a00d42c1846308e2006c0148039008e014408b909920f6068c16e823b20de0844016964d04c600ac1b2402d81ce000c0a983250059014600180b528a9011e012833f2d4a0a2c0ad836d098d00e601a8463003603f201ac01b032d00b601a9060803f1d94215401b8b7e00b42e0818f001e00e4394872f0b1a15fc028801f0f76006a00fc4e3005a00e42bf851f0e521cbc0c78047003e0404044805100ea562c28384e3005a00e42bf851f0e521cbc0c7804702020224ac5873700a2003c30c91a9004901460c7857f0b1a118c00787b905ba1ae4036401f807215fc0c7804709c600b42e084e900a206743dd8483031e003c16e8721003d01460c780390afe163439787290b82003c3dd819d0037006c0a3953d00a100e60c78047005a003c27180250e9a1d8c080848d05f2))) (q (ReplayFast.packedGroup 5 0x1401b8007073200042c18081042d00460018a41008a4212007d57b000d00362c180068013045c16e9084800f00040c5819d0022001caef874d0002063c07d800f00120f2408b8241210a073c3b3800b0029001e000818f002203ec0078025000609043b380130016001c1e6800d00de005608085810515001e0128001002203ec0c7800f0482004400081bf025e002428c846f08da1604010800709360a52009c0250002063c008800f02ee1fba008c001031600440048015001e000400b943f01ae586404a828700464ec49d1800300264fa407e811714a5005e0048a670bb200d2009c0090026005600b89ae80270004012800f07020bf4a62837f0f761fbc03381e700064e8ca1f80eb2a1a26ca007c0090d021a1ca43800f0026299c4d785d9005620aa009c00f0002062c008c02d0005003ea43868d0d0e000412c81bf001e098c0c78009078e0a9cb26400f80021a343438259004a521c0048a67135e097408d82430f0e06ca004c00f0bb20022007c0090002000c0c787c9001e0f240f383cd047e1604014828b04b25a9401693a4801f06740a9800f000617dc000818f0ece1dbc2e2812309aa08940d9821906ba2812007c009033a003c00181530afe13dc502400f833a054c00185f700021f24012833f021204b49ad80772d4a56dc3a3836d05150036395874d014e0092004c00d05760022006c00103160044004800d001e54f400080032b6215dc113858b01fa01f2008c5b70011003e0018153044e2a8c03e400d8002063a004c00100120744006800104f10036000818f18490026002807d000a054c001819d044d00160c580018006004400d8013001a176400785df000200a400494db0b220014adb4001803e00342da801507920e14009800d0bb2004400d95fb0032005400f85b507920d9c1e692d5152e16c4007815300020ec400e401f801a004c008801b2bf6176400080190b6a01bc08b8a9a803700342f180190026003c00685b50006054c2fb83c9001a0064009800f02a6000c2ef81bd0022005400f8267003609a450086e900120064009800f02a62914001401b802a099c124800d0026177c2d8800f02a6006400181bd0bb2089c0088af913c2006c11e81891e9600a4018808709024bcc05580d90fe604d42ac83531965007e00a8385001e0c74192830100220064009800d0bb2171c0018153037a4bcc2ef8c1d10262be44f0801b13de0684069843d041a524c1308869043d006e00c8013001e054c00685d9000605ec1134011801e0054c2b800d0026178c2ef85d9003600449d184b91b9e07e4227401d85960e440bd4011801a16cc00e86b10026) (q (ReplayFast.packedGroup 3 0x1c0098005001a003c00b801106e200dc00180010a1e58ccaea806301ae002c1204017800a00340078013000e00dc934924d0252158c03b80530a79005600380011022053c14d400f80060014009801702a6001c01b80010b1e0034007837104ce5764192807105161d341d9834d048217143b880d7029e575404984830bae47848f183a909ba005200bc0030aa2038a00ac38f0002120c25b804901a601cc412400f800a001c0008047001e1cac398837903860a2c3c6400faa6a0014003837b001e027412d83f480270014003800106d60dd40f38013020e160c24980470286003c12d8661013d004e00081e7000e) (ReplayFast.packedGroup 2 0x14870002063c00183c90006001c00582df1716009400280010b06163408b800901f600340ac400b800600943a68007000a00042c1858d0016045c842931b05ba098c02c80fb001b1d9c120400b8792000e003800f001a000c2c780290b6e00544de82168007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38355 : (runProg 6 (evenMask 217) (s38355,get4 s38355 0) p38355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h124 h128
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
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38355 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R Z7128 u30 30),(R u1 Z6 1)⟩,⟨Z970,Z4306,Z970,Z970⟩,⟨Z1750,(R Z5096 u91 91),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5769 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3616,(R Z7440 u16 16),(R u68 Z173 68)⟩,⟨Z1128,Z4530,Z1128,Z1128⟩,⟨Z1939,Z5249,Z1939,Z1939⟩,⟨(R u117 Z2741 117),Z6114,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3823,Z7661,(R u1 Z392 1)⟩,⟨Z1288,Z4704,Z1288,Z1288⟩,⟨Z2066,(R Z5426 u91 91),Z2066,Z2066⟩,⟨(R u128 Z2900 128),Z6471,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),Z4126,(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R Z1498 u125 125),(R Z4973 u79 79),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z5557,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R u124 Z3092 124),(R Z6886 u16 16),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7193 u16 16),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4350 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1808,(R Z5148 u106 106),Z1808,Z1808⟩,⟨Z2610,Z5812,Z2610,Z2610⟩⟩,⟨⟨Z225,Z3675,(R Z7463 u16 16),Z225⟩,⟨Z1163,(R Z4566 u106 106),Z1163,Z1163⟩,⟨Z1964,Z5284,Z1964,Z1964⟩,⟨(R u53 Z2761 53),Z6210,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z3868,(R Z7735 u30 30),Z464⟩,⟨Z1329,(R Z4909 u79 79),Z1329,Z1329⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5460 u91 91),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2928 57),Z6594,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4169,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1557 32),(R Z5010 u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2365,Z5656,Z2365,Z2365⟩,⟨(R u128 Z3196 128),(R Z6940 u16 16),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨Z88,Z3530,(R Z7296 u16 16),Z88⟩,⟨(R u117 Z1065 117),Z4398,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1838 4),Z5177,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,Z5864,Z2663,Z2663⟩⟩,⟨⟨Z291,Z3718,(R Z7502 u30 30),Z291⟩,⟨(R u32 Z1184 32),Z4601,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1998 u47 47),(R Z5330 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2808 53),(R Z6326 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4050 u79 79),Z7818,(R (R Z544 u79 79) u91 91)⟩,⟨Z1363,(R Z4930 u79 79),Z1363,Z1363⟩,⟨Z2189,(R Z5492 u91 91),Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R Z6733 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z888,(R Z4213 u106 106),Z888,Z888⟩,⟨Z1573,(R Z5038 u79 79),Z1573,Z1573⟩,⟨(R u111 (R u109 Z2441 109) 111),Z5678,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7010,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3575,(R Z7402 u16 16),(R u4 Z157 4)⟩,⟨Z1108,Z4488,Z1108,Z1108⟩,⟨(R u117 Z1903 117),(R Z5211 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2709 124),Z6002,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z341 4),Z3763,Z7606,(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),Z4668,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2026,Z5397,Z2026,Z2026⟩,⟨(R u117 Z2846 117),Z6406,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4094 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u30 30),(R (R Z4952 u79 79) u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u111 Z2233 111),Z5528,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3015 57),(R Z6788 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z924,Z4258,Z924,Z924⟩,⟨(R u65 Z1689 65),Z5066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2487 111),Z5720,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3339,(R Z7076 u16 16),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,Z7146,(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R Z4316 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),Z5103,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2575,(R Z5775 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z180 1),Z3632,(R (R Z7446 u16 16) u30 30),(R u1 Z180 1)⟩,⟨Z1132,Z4540,Z1132,Z1132⟩,⟨Z1946,Z5259,Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z6134,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3829,Z7676,(R u65 Z421 65)⟩,⟨Z1308,Z4715,Z1308,Z1308⟩,⟨Z2077,(R Z5443 u91 91),Z2077,Z2077⟩,⟨Z2904,Z6498,Z2904,Z2904⟩⟩,⟨⟨Z716,Z4136,Z716,Z716⟩,⟨Z1535,(R Z4978 u79 79),Z1535,Z1535⟩,⟨(R u109 Z2330 109),Z5568,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6907 u30 30),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R Z7197 u16 16),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4361 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1816,(R Z5153 u106 106),Z1816,Z1816⟩,⟨Z2634,Z5841,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z248 14),Z3684,(R Z7469 u16 16),(R u14 Z248 14)⟩,⟨Z1167,(R Z4573 u106 106),Z1167,Z1167⟩,⟨Z1968,Z5302,Z1968,Z1968⟩,⟨(R u117 Z2781 117),Z6246,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3876,(R Z7743 u30 30),(R Z490 u106 106)⟩,⟨Z1335,(R Z4914 u79 79),Z1335,Z1335⟩,⟨Z2147,(R (R Z5468 u91 91) u106 106),Z2147,Z2147⟩,⟨(R u121 Z2933 121),Z6614,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4175,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1561 32),(R (R Z5015 u79 79) u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u109 Z2376 109),Z5662,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3209 u125 125),Z6953,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,(R Z7300 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z4408,Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,Z5935,Z2672,Z2672⟩⟩,⟨⟨Z303,Z3724,Z7507,Z303⟩,⟨(R u32 Z1196 32),Z4614,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2003 u47 47),(R Z5353 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2818 53),Z6350,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4058 u79 79),Z7835,(R u4 Z554 4)⟩,⟨Z1394,(R Z4935 u79 79),Z1394,Z1394⟩,⟨(R Z2215 u47 47),(R Z5498 u91 91),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6749 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨Z897,Z4228,Z897,Z897⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5046 u79 79),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2465,Z5691,Z2465,Z2465⟩,⟨(R u128 Z3298 128),Z7032,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3585,(R Z7419 u16 16),(R u68 Z161 68)⟩,⟨Z1116,Z4498,Z1116,Z1116⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5218 u91 91),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2722 53),Z6022,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3780,Z7637,(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),Z4674,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2038,Z5402,Z2038,Z2038⟩,⟨Z2878,Z6425,Z2878,Z2878⟩⟩,⟨⟨Z599,(R Z4101 u79 79),Z599,Z599⟩,⟨Z1475,(R (R Z4957 u79 79) u91 91),Z1475,Z1475⟩,⟨Z2243,Z5533,Z2243,Z2243⟩,⟨(R u121 Z3036 121),(R Z6796 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z938,Z4272,Z938,Z938⟩,⟨(R u65 Z1700 65),(R Z5073 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2492 128),Z5734,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3353,Z7083,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7165,(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R (R Z4329 u91 91) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1779,(R Z5128 u106 106),Z1779,Z1779⟩,⟨Z2585,(R Z5784 u106 106),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z206 65),Z3642,(R (R Z7451 u16 16) u30 30),(R u65 Z206 65)⟩,⟨Z1146,Z4550,Z1146,Z1146⟩,⟨Z1951,Z5267,Z1951,Z1951⟩,⟨Z2753,Z6162,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3833,Z7707,(R u65 Z428 65)⟩,⟨Z1315,Z4719,Z1315,Z1315⟩,⟨Z2081,(R Z5448 u91 91),Z2081,Z2081⟩,⟨(R u57 Z2916 57),(R Z6534 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4149 u106 106),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4995 u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5577,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6917 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,(R Z7228 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4368 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),Z5160,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z5846,Z2647,Z2647⟩⟩,⟨⟨(R Z275 u78 78),Z3692,(R Z7475 u16 16),(R Z275 u78 78)⟩,⟨Z1175,(R Z4581 u106 106),Z1175,Z1175⟩,⟨Z1972,Z5312,Z1972,Z1972⟩,⟨(R u117 Z2785 117),(R Z6294 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z500,Z3880,Z7785,Z500⟩,⟨Z1339,(R Z4920 u79 79),Z1339,Z1339⟩,⟨Z2154,(R Z5475 u91 91),Z2154,Z2154⟩,⟨(R u121 Z2938 121),Z6658,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4188,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1565,(R (R Z5020 u79 79) u106 106),Z1565,Z1565⟩,⟨(R u111 (R u109 Z2428 109) 111),(R Z5667 u106 106),(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6967,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3547,(R Z7305 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1099,Z4420,Z1099,Z1099⟩,⟨(R u68 Z1862 68),Z5189,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z5966,Z2693,Z2693⟩⟩,⟨⟨(R Z328 u79 79),Z3730,Z7540,(R Z328 u79 79)⟩,⟨Z1205,Z4652,Z1205,Z1205⟩,⟨Z2010,Z5366,Z2010,Z2010⟩,⟨(R u53 Z2822 53),Z6366,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4064 u79 79) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1400 32),(R Z4940 u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2221 111),(R Z5504 u91 91),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2979 121),(R Z6780 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z905,Z4236,Z905,Z905⟩,⟨(R u32 Z1611 32),(R Z5052 u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),Z5700,(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨(R u128 (R Z3314 u96 96) 128),(R Z7058 u30 30),(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,(R Z7428 u16 16),(R u68 Z165 68)⟩,⟨Z1120,Z4510,Z1120,Z1120⟩,⟨Z1924,Z5224,Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6054,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3792,(R Z7645 u30 30),(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z4691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z5413,Z2053,Z2053⟩,⟨(R Z2884 u64 64),Z6450,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4108 u79 79),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1481,(R (R Z4962 u79 79) u91 91),Z1481,Z1481⟩,⟨(R Z2266 u60 60),Z5540,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6823,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z947,Z4286,Z947,Z947⟩,⟨Z1723,Z5084,Z1723,Z1723⟩,⟨(R u128 Z2496 128),Z5745,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3373,Z7093,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R Z7189 u16 16),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4342 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,Z5139,Z1789,Z1789⟩,⟨Z2602,Z5800,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3649,(R Z7456 u16 16),(R u65 Z213 65)⟩,⟨Z1157,(R Z4556 u106 106),Z1157,Z1157⟩,⟨Z1959,(R Z5276 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2757 53),Z6190,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3841,Z7723,Z440⟩,⟨Z1320,(R Z4904 u79 79),Z1320,Z1320⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5454 u91 91) u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2921 57),Z6570,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4162,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1553,(R (R Z5002 u79 79) u106 106),Z1553,Z1553⟩,⟨(R u14 Z2361 14),Z5583,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6936 u16 16) u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,Z7279,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4384 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1833 4),Z5172,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,Z5856,Z2659,Z2659⟩⟩,⟨⟨(R Z280 u78 78),Z3710,(R Z7484 u16 16),(R Z280 u78 78)⟩,⟨Z1179,(R Z4586 u106 106),Z1179,Z1179⟩,⟨Z1976,(R Z5321 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2789 117),(R (R Z6310 u16 16) u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z3884,Z7804,Z515⟩,⟨Z1347,(R Z4925 u79 79),Z1347,Z1347⟩,⟨Z2159,(R Z5480 u91 91),Z2159,Z2159⟩,⟨(R (R u121 Z2945 121) u125 125),Z6693,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z879,Z4198,Z879,Z879⟩,⟨Z1569,(R Z5027 u79 79),Z1569,Z1569⟩,⟨(R u111 Z2433 111),Z5673,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u128 (R u111 Z3245 111) 128),Z6978,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3564,(R Z7398 u16 16),(R u4 Z153 4)⟩,⟨Z1103,(R Z4474 u106 106),Z1103,Z1103⟩,⟨Z1871,Z5204,Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z5982,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z333 u79 79),Z3759,Z7576,(R Z333 u79 79)⟩,⟨Z1215,Z4657,Z1215,Z1215⟩,⟨(R u111 Z2018 111),(R Z5376 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2836 117),Z6382,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4080 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),(R Z4945 u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2225,(R Z5522 u106 106),Z2225,Z2225⟩,⟨(R u57 Z3011 57),(R Z6784 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z914,Z4248,Z914,Z914⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5058 u91 91),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u128 (R u111 Z2483 111) 128),(R Z5713 u106 106),(R u128 (R u111 Z2483 111) 128),(R u128 (R u111 Z2483 111) 128)⟩,⟨Z3327,(R (R Z7072 u16 16) u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R (R Z7434 u16 16) u30 30),(R u68 Z169 68)⟩,⟨Z1124,(R Z4516 u106 106),Z1124,Z1124⟩,⟨Z1931,Z5231,Z1931,Z1931⟩,⟨(R u53 Z2736 53),Z6078,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3800,(R Z7650 u30 30),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z4695,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,(R Z5420 u91 91),Z2059,Z2059⟩,⟨(R u128 Z2894 128),Z6462,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4118 u79 79),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1490,(R Z4968 u79 79),Z1490,Z1490⟩,⟨(R u124 Z2276 124),(R Z5547 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3088 124),(R Z6840 u30 30),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z966,Z4294,Z966,Z966⟩,⟨Z1736,(R Z5091 u91 91),Z1736,Z1736⟩,⟨(R u128 Z2500 128),(R Z5754 u106 106),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3386,Z7120,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R Z7129 u30 30),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z4308,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),(R Z5098 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5770 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3617,(R Z7442 u16 16),(R u68 Z174 68)⟩,⟨Z1129,Z4532,Z1129,Z1129⟩,⟨Z1942,Z5256,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z6118,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,Z7662,(R u1 Z398 1)⟩,⟨Z1290,Z4705,Z1290,Z1290⟩,⟨Z2068,(R Z5427 u91 91),Z2068,Z2068⟩,⟨Z2901,Z6474,Z2901,Z2901⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4128,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R Z1499 u125 125),(R Z4974 u79 79),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z5558,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u124 Z3093 124),Z6895,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R Z7194 u16 16),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4352 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R Z5150 u106 106),Z1813,Z1813⟩,⟨Z2611,Z5813,Z2611,Z2611⟩⟩,⟨⟨Z228,Z3677,(R Z7464 u16 16),Z228⟩,⟨Z1164,(R Z4569 u106 106),Z1164,Z1164⟩,⟨Z1965,Z5294,Z1965,Z1965⟩,⟨(R u53 Z2762 53),(R Z6234 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z469,Z3873,(R Z7736 u30 30),Z469⟩,⟨Z1330,(R Z4910 u79 79),Z1330,Z1330⟩,⟨Z2141,(R Z5462 u91 91),Z2141,Z2141⟩,⟨(R u57 Z2929 57),Z6602,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4170,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1558 32),(R Z5011 u79 79),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u14 Z2366 14),Z5657,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u128 Z3198 128),(R Z6941 u16 16),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,(R (R Z7297 u16 16) u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4400,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1848 68),Z5178,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,Z5865,Z2665,Z2665⟩⟩,⟨⟨Z295,Z3719,Z7503,Z295⟩,⟨Z1186,Z4604,Z1186,Z1186⟩,⟨Z2000,Z5333,Z2000,Z2000⟩,⟨(R u53 Z2809 53),(R Z6330 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4052 u79 79),Z7819,(R (R Z545 u79 79) u91 91)⟩,⟨Z1364,(R Z4931 u79 79),Z1364,Z1364⟩,⟨Z2198,(R Z5493 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6734,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z890,(R Z4214 u106 106),Z890,Z890⟩,⟨Z1594,(R Z5040 u79 79),Z1594,Z1594⟩,⟨(R u111 Z2444 111),Z5679,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u128 Z3292 128),Z7012,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3577,(R Z7407 u16 16),(R u4 Z158 4)⟩,⟨Z1110,Z4490,Z1110,Z1110⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5212 u91 91) u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u124 Z2710 124),Z6006,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3764,Z7619,(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),Z4670,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2030,Z5398,Z2030,Z2030⟩,⟨(R u117 Z2847 117),(R Z6410 u30 30),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4096 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u30 30),(R (R Z4954 u79 79) u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u111 Z2234 111),Z5530,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6789 u16 16),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z926,Z4266,Z926,Z926⟩,⟨(R u65 Z1692 65),Z5067,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 (R u111 Z2488 111) 128),Z5721,(R u128 (R u111 Z2488 111) 128),(R u128 (R u111 Z2488 111) 128)⟩,⟨Z3341,(R Z7077 u16 16),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,Z7148,(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z4322 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z5108,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2576,(R Z5778 u106 106),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z186 1),Z3633,(R (R Z7447 u16 16) u30 30),(R u1 Z186 1)⟩,⟨Z1134,Z4545,Z1134,Z1134⟩,⟨Z1948,Z5261,Z1948,Z1948⟩,⟨(R u117 Z2748 117),Z6138,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3830,Z7699,(R u65 Z422 65)⟩,⟨(R Z1310 u30 30),Z4716,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2078,(R (R Z5444 u91 91) u106 106),Z2078,Z2078⟩,⟨(R u128 Z2905 128),Z6506,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z717,Z4142,Z717,Z717⟩,⟨Z1544,(R Z4991 u79 79),Z1544,Z1544⟩,⟨(R u111 (R u109 Z2332 109) 111),Z5570,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨(R u124 Z3098 124),Z6908,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R Z7198 u16 16),(R u65 Z32 65)⟩,⟨Z1023,(R Z4362 u91 91),Z1023,Z1023⟩,⟨Z1817,(R Z5156 u106 106),Z1817,Z1817⟩,⟨Z2635,Z5842,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3686,(R Z7470 u16 16),Z251⟩,⟨Z1169,(R Z4574 u106 106),Z1169,Z1169⟩,⟨Z1969,Z5306,Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z6250,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3877,(R Z7744 u30 30),(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,(R Z4915 u79 79),Z1336,Z1336⟩,⟨Z2148,(R (R Z5469 u91 91) u106 106),Z2148,Z2148⟩,⟨(R u121 Z2934 121),Z6622,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4176,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1562 32),(R (R Z5016 u79 79) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u109 Z2377 109),(R Z5663 u106 106),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3211,(R Z6961 u30 30),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,(R Z7301 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z4414,Z1088,Z1088⟩,⟨(R u68 Z1857 68),Z5183,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2678,Z5954,Z2678,Z2678⟩⟩,⟨⟨Z304,Z3725,Z7508,Z304⟩,⟨(R u32 Z1197 32),Z4616,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u111 Z2005 111),Z5354,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2819 53),Z6354,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4060 u79 79),Z7844,(R u4 Z555 4)⟩,⟨(R u32 Z1395 32),(R Z4936 u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2216 111),(R Z5499 u91 91),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6764 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨Z899,Z4230,Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5047 u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z5692,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7038 u16 16),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3586,(R Z7423 u16 16),(R u68 Z162 68)⟩,⟨Z1117,Z4500,Z1117,Z1117⟩,⟨(R u117 Z1913 117),(R Z5220 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2723 53),Z6034,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,Z7641,(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),Z4678,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2044,Z5407,Z2044,Z2044⟩,⟨(R Z2880 u64 64),Z6426,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z600 14),(R Z4104 u79 79),(R u14 Z600 14),(R u14 Z600 14)⟩,⟨Z1476,(R (R Z4959 u79 79) u91 91),Z1476,Z1476⟩,⟨Z2253,Z5535,Z2253,Z2253⟩,⟨(R u121 Z3037 121),Z6800,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z940,(R Z4273 u106 106),Z940,Z940⟩,⟨(R u65 Z1703 65),(R Z5078 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z5736,Z2493,Z2493⟩,⟨Z3355,Z7084,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,Z7168,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R (R Z4330 u91 91) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,Z5129,Z1782,Z1782⟩,⟨Z2599,(R Z5785 u106 106),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z207 65),Z3644,(R Z7453 u16 16),(R u65 Z207 65)⟩,⟨Z1151,Z4552,Z1151,Z1151⟩,⟨Z1954,(R Z5270 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z6170,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3835,Z7708,(R u65 Z430 65)⟩,⟨Z1316,Z4720,Z1316,Z1316⟩,⟨Z2082,(R Z5450 u91 91),Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R Z6538 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z4150 u106 106),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4998 u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2348,Z5579,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6933 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3500,Z7234,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z4374,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5161,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z5848,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3694,(R Z7477 u16 16),(R Z276 u78 78)⟩,⟨Z1176,(R Z4582 u106 106),Z1176,Z1176⟩,⟨Z1973,(R Z5315 u91 91),Z1973,Z1973⟩,⟨(R u117 Z2786 117),(R Z6298 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z506,Z3881,Z7797,Z506⟩,⟨Z1340,(R Z4921 u79 79),Z1340,Z1340⟩,⟨Z2156,(R Z5476 u91 91),Z2156,Z2156⟩,⟨(R u121 Z2942 121),Z6666,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4190,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1566,(R Z5022 u79 79),Z1566,Z1566⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z5668 u106 106),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6972 u30 30),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3550,(R Z7333 u30 30),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),Z4470,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u68 Z1863 68),Z5192,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2694 124),(R Z5970 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z329 u79 79),Z3732,Z7567,(R Z329 u79 79)⟩,⟨Z1209,Z4653,Z1209,Z1209⟩,⟨(R u111 Z2011 111),Z5369,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2833 117),Z6370,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4066 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1405 32),(R Z4941 u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u111 Z2222 111),(R Z5505 u91 91),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2981 121),(R Z6781 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z908,Z4238,Z908,Z908⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5053 u79 79),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z5704,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3317,(R Z7068 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,(R Z7429 u16 16),(R u68 Z166 68)⟩,⟨Z1121,Z4512,Z1121,Z1121⟩,⟨Z1925,(R Z5225 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2729 53),Z6058,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3794,(R Z7646 u30 30),(R u68 Z372 68)⟩,⟨(R u57 Z1248 57),Z4692,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z5414,Z2055,Z2055⟩,⟨(R Z2885 u64 64),(R Z6453 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4113 u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1484,(R (R Z4964 u79 79) u91 91),Z1484,Z1484⟩,⟨(R Z2267 u60 60),(R Z5544 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6831,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z950,Z4288,Z950,Z950⟩,⟨Z1729,Z5087,Z1729,Z1729⟩,⟨(R u128 Z2497 128),Z5748,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3375,(R Z7108 u30 30),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R Z7190 u16 16),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4344 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1790,Z5141,Z1790,Z1790⟩,⟨Z2607,Z5802,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z214 65),Z3651,(R Z7457 u16 16),(R u65 Z214 65)⟩,⟨Z1158,(R Z4562 u106 106),Z1158,Z1158⟩,⟨Z1961,Z5278,Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R Z6194 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u14 Z453 14),Z3854,Z7728,(R u14 Z453 14)⟩,⟨Z1325,(R Z4905 u79 79),Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R Z5455 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),Z6574,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4164,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1554 32),(R Z5003 u79 79),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2362,Z5586,Z2362,Z2362⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z6937 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3506,(R Z7293 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z4388,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1834 4),Z5173,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z5858,Z2660,Z2660⟩⟩,⟨⟨Z281,Z3712,Z7490,Z281⟩,⟨Z1180,(R Z4587 u106 106),Z1180,Z1180⟩,⟨Z1977,(R Z5323 u91 91),Z1977,Z1977⟩,⟨Z2805,(R Z6314 u16 16),Z2805,Z2805⟩⟩,⟨⟨Z517,Z3885,Z7806,Z517⟩,⟨Z1349,(R Z4926 u79 79),Z1349,Z1349⟩,⟨Z2160,(R Z5488 u91 91),Z2160,Z2160⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z882,Z4206,Z882,Z882⟩,⟨Z1570,(R Z5028 u79 79),Z1570,Z1570⟩,⟨(R u111 Z2435 111),Z5674,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R u128 (R u111 Z3247 111) 128),Z6986,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3566,(R Z7399 u16 16),(R u4 Z154 4)⟩,⟨Z1104,(R Z4476 u106 106),Z1104,Z1104⟩,⟨(R u53 Z1874 53),Z5207,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z2703 124),Z5986,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z334,Z3760,Z7586,Z334⟩,⟨Z1218,Z4658,Z1218,Z1218⟩,⟨(R u111 Z2020 111),(R Z5378 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2843 117),Z6386,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4082 u79 79) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),(R Z4948 u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u111 Z2226 111),Z5523,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z3012 57),(R Z6785 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z915,Z4250,Z915,Z915⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5059,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u111 Z2484 111),(R Z5715 u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3331,(R Z7073 u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3613,(R Z7435 u16 16),(R u68 Z170 68)⟩,⟨Z1125,Z4520,Z1125,Z1125⟩,⟨Z1933,Z5233,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6082,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3801,Z7652,(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z4696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,(R (R Z5421 u91 91) u106 106),Z2060,Z2060⟩,⟨Z2895,Z6466,Z2895,Z2895⟩⟩,⟨⟨(R u14 Z661 14),(R Z4120 u79 79),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R Z1495 u125 125),(R (R Z4969 u79 79) u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2278 124),(R Z5550 u106 106),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6844 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4296,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1738,(R (R Z5092 u91 91) u106 106),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5757 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z7132 u30 30),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z4310,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1761,(R Z5100 u91 91),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5772 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z175,Z3619,(R (R Z7444 u16 16) u30 30),Z175⟩,⟨Z1130,Z4533,Z1130,Z1130⟩,⟨Z1943,Z5257,Z1943,Z1943⟩,⟨(R u117 Z2744 117),Z6122,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3827,Z7663,(R u65 Z415 65)⟩,⟨Z1296,Z4708,Z1296,Z1296⟩,⟨Z2070,(R Z5429 u91 91),Z2070,Z2070⟩,⟨(R u128 Z2902 128),Z6486,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4130 u91 91),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1531,(R Z4975 u79 79),Z1531,Z1531⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6902 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R Z7195 u16 16),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R Z4354 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1814,(R Z5151 u106 106),Z1814,Z1814⟩,⟨Z2613,Z5816,Z2613,Z2613⟩⟩,⟨⟨(R u14 Z242 14),Z3682,(R Z7466 u16 16),(R u14 Z242 14)⟩,⟨Z1165,(R Z4570 u106 106),Z1165,Z1165⟩,⟨Z1966,Z5296,Z1966,Z1966⟩,⟨(R u53 Z2763 53),Z6238,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3874,(R Z7737 u30 30),(R Z487 u78 78)⟩,⟨Z1331,(R (R Z4911 u79 79) u106 106),Z1331,Z1331⟩,⟨Z2143,(R (R Z5466 u91 91) u106 106),Z2143,Z2143⟩,⟨(R u121 Z2930 121),Z6606,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4172,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1559 32),(R (R Z5012 u79 79) u106 106),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u14 Z2367 14),Z5659,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u128 Z3199 128),(R Z6942 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R Z7298 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4402,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1851 68),Z5179,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z5868,Z2666,Z2666⟩⟩,⟨⟨Z301,Z3721,Z7504,Z301⟩,⟨(R u32 Z1191 32),Z4608,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2001 u47 47),Z5339,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2810 53),(R Z6334 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z546,(R Z4054 u79 79),Z7821,Z546⟩,⟨Z1366,(R Z4932 u79 79),Z1366,Z1366⟩,⟨(R Z2210 u47 47),(R Z5495 u91 91),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),(R Z6738 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z891,(R Z4216 u106 106),Z891,Z891⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5041 u79 79),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5687,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7018,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3578,(R (R Z7413 u16 16) u30 30),(R u68 Z159 68)⟩,⟨Z1113,Z4493,Z1113,Z1113⟩,⟨(R u117 Z1907 117),(R Z5215 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2715,Z6010,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z347 4),Z3776,(R Z7633 u30 30),(R u4 Z347 4)⟩,⟨Z1231,Z4672,Z1231,Z1231⟩,⟨Z2032,Z5399,Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z6414,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4098 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u30 30),(R (R Z4955 u79 79) u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2239,Z5531,Z2239,Z2239⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6791 u16 16),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z930,Z4268,Z930,Z930⟩,⟨(R u65 Z1694 65),Z5071,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2489 111),Z5732,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3351,(R Z7078 u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z7150,(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z4326 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,Z5109,Z1765,Z1765⟩,⟨Z2581,(R Z5779 u106 106),Z2581,Z2581⟩⟩,⟨⟨(R u1 Z188 1),Z3637,(R (R Z7448 u16 16) u30 30),(R u1 Z188 1)⟩,⟨Z1135,Z4546,Z1135,Z1135⟩,⟨Z1949,Z5263,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6146,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3831,Z7703,(R u65 Z424 65)⟩,⟨(R Z1311 u30 30),Z4717,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2079,(R Z5445 u91 91),Z2079,Z2079⟩,⟨Z2908,Z6510,Z2908,Z2908⟩⟩,⟨⟨Z719,Z4146,Z719,Z719⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z4992 u79 79) u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z5571,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u124 Z3102 124),Z6910,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R Z7200 u16 16),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R Z4364 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z5158,Z1818,Z1818⟩,⟨Z2639,Z5843,Z2639,Z2639⟩⟩,⟨⟨Z264,Z3689,(R Z7472 u16 16),Z264⟩,⟨Z1172,(R Z4575 u106 106),Z1172,Z1172⟩,⟨Z1970,Z5308,Z1970,Z1970⟩,⟨(R u117 Z2783 117),Z6258,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3878,(R Z7759 u30 30),(R (R Z492 u78 78) u106 106)⟩,⟨Z1337,(R Z4917 u79 79),Z1337,Z1337⟩,⟨Z2149,(R (R Z5471 u91 91) u106 106),Z2149,Z2149⟩,⟨(R u121 Z2936 121),Z6630,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4182,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1563 32),(R (R Z5017 u79 79) u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u109 Z2382 109),(R Z5665 u106 106),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6964,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,(R Z7302 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1097 u30 30),Z4416,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u68 Z1859 68),Z5186,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u60 60),Z5958,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z310,Z3726,Z7514,Z310⟩,⟨(R u32 Z1200 32),Z4620,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2007,Z5356,Z2007,Z2007⟩,⟨(R u53 Z2820 53),Z6358,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4061 u79 79) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,(R (R Z4937 u79 79) u91 91),Z1396,Z1396⟩,⟨Z2217,(R Z5501 u91 91),Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6769 u30 30),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z901,Z4233,Z901,Z901⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5049 u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R (R Z2476 u16 16) u47 47),Z5696,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7044,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3587,(R (R Z7424 u16 16) u30 30),(R u68 Z163 68)⟩,⟨Z1118,Z4506,Z1118,Z1118⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5221 u91 91),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2724 53),(R Z6042 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R Z7643 u30 30),(R u68 Z366 68)⟩,⟨Z1235,Z4686,Z1235,Z1235⟩,⟨Z2047,Z5408,Z2047,Z2047⟩,⟨(R Z2881 u64 64),Z6430,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z601 14),(R Z4106 u79 79),(R u14 Z601 14),(R u14 Z601 14)⟩,⟨Z1478,(R (R Z4960 u79 79) u91 91),Z1478,Z1478⟩,⟨Z2255,Z5537,Z2255,Z2255⟩,⟨(R u121 Z3039 121),Z6812,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z941,(R Z4274 u106 106),Z941,Z941⟩,⟨Z1712,Z5081,Z1712,Z1712⟩,⟨(R u128 Z2494 128),Z5737,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3357,(R Z7085 u30 30),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7173 u16 16),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),(R (R Z4332 u91 91) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,Z5131,Z1787,Z1787⟩,⟨Z2600,(R Z5788 u106 106),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z208 65),Z3645,(R Z7454 u16 16),(R u65 Z208 65)⟩,⟨Z1153,(R Z4553 u106 106),Z1153,Z1153⟩,⟨Z1955,(R Z5271 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2755 53),(R Z6174 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3837,Z7710,(R u65 Z431 65)⟩,⟨Z1317,Z4730,Z1317,Z1317⟩,⟨Z2083,(R Z5452 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z6550 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4151 u106 106),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R Z1551 u78 78),(R Z5000 u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2359,Z5580,Z2359,Z2359⟩,⟨Z3158,(R Z6934 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,(R Z7248 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z4380,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1828 4),Z5163,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5849,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3696,(R Z7479 u16 16),Z277⟩,⟨Z1177,(R Z4584 u106 106),Z1177,Z1177⟩,⟨Z1974,(R (R Z5317 u91 91) u106 106),Z1974,Z1974⟩,⟨(R u117 Z2787 117),(R Z6302 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z512,Z3882,Z7799,Z512⟩,⟨Z1343,(R (R Z4922 u79 79) u91 91),Z1343,Z1343⟩,⟨Z2157,(R Z5477 u91 91),Z2157,Z2157⟩,⟨(R u121 Z2943 121),Z6674,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z859,Z4192,Z859,Z859⟩,⟨Z1567,(R Z5023 u79 79),Z1567,Z1567⟩,⟨(R u111 (R u109 Z2430 109) 111),(R Z5670 u106 106),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R Z3237 u47 47),Z6973,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3551,(R Z7353 u30 30),(R u4 Z148 4)⟩,⟨(R Z1101 u30 30),Z4472,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u68 Z1864 68),(R Z5198 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2697 124),Z5974,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z330,Z3756,(R Z7568 u30 30),Z330⟩,⟨Z1211,Z4654,Z1211,Z1211⟩,⟨(R u111 Z2012 111),Z5371,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2834 117),Z6374,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4068 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1406 32),(R (R Z4942 u79 79) u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2223,(R Z5508 u91 91),Z2223,Z2223⟩,⟨Z2999,(R Z6782 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z911,Z4240,Z911,Z911⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5056 u79 79),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5707,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3319,(R Z7070 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,(R Z7430 u16 16),(R u68 Z167 68)⟩,⟨Z1122,(R Z4513 u106 106),Z1122,Z1122⟩,⟨Z1926,Z5226,Z1926,Z1926⟩,⟨(R u53 Z2732 53),Z6066,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3795,(R Z7647 u30 30),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z4693,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2056,Z5417,Z2056,Z2056⟩,⟨(R u128 Z2890 128),(R Z6454 u30 30),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4114 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1485,(R (R Z4965 u79 79) u91 91),Z1485,Z1485⟩,⟨(R Z2268 u60 60),(R Z5545 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3086 124),Z6833,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z956,Z4290,Z956,Z956⟩,⟨Z1734,(R Z5088 u91 91),Z1734,Z1734⟩,⟨Z2498,Z5749,Z2498,Z2498⟩,⟨Z3382,Z7109,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R Z7191 u16 16),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4346 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1796,Z5142,Z1796,Z1796⟩,⟨Z2608,Z5807,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z218 65),Z3671,(R Z7459 u16 16),(R u65 Z218 65)⟩,⟨Z1160,(R Z4564 u106 106),Z1160,Z1160⟩,⟨Z1962,Z5281,Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6198,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z456,Z3861,(R Z7733 u30 30),Z456⟩,⟨Z1326,(R (R Z4906 u79 79) u91 91),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R Z5457 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z6578,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4166,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1555 32),(R Z5005 u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u14 Z2363 14),(R Z5653 u106 106),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z6938 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3527,(R Z7294 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z4394,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1836 4),Z5174,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z5859,Z2661,Z2661⟩⟩,⟨⟨Z289,Z3713,Z7495,Z289⟩,⟨Z1181,(R Z4588 u106 106),Z1181,Z1181⟩,⟨Z1981,(R Z5326 u91 91),Z1981,Z1981⟩,⟨Z2806,(R Z6318 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3886,Z7810,(R (R Z540 u79 79) u91 91)⟩,⟨Z1355,(R (R Z4927 u79 79) u106 106),Z1355,Z1355⟩,⟨Z2161,(R Z5489 u91 91),Z2161,Z2161⟩,⟨(R u57 Z2951 57),(R Z6716 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z885,Z4208,Z885,Z885⟩,⟨Z1571,(R Z5036 u79 79),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5675,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨(R u111 Z3256 111),(R Z6992 u30 30),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3570,(R Z7400 u16 16),(R u4 Z155 4)⟩,⟨Z1105,Z4480,Z1105,Z1105⟩,⟨(R u53 Z1877 53),(R Z5208 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2706 124),Z5994,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3761,(R Z7588 u30 30),(R u4 Z335 4)⟩,⟨Z1221,Z4659,Z1221,Z1221⟩,⟨(R u111 Z2021 111),(R Z5381 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2844 117),Z6394,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4084 u79 79) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4950 u79 79),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u111 Z2228 111),Z5525,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z3013 57),(R Z6786 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z916,Z4252,Z916,Z916⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5063 u106 106),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 Z2485 111),(R Z5716 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3333,(R Z7074 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3614,(R Z7438 u16 16),(R u68 Z171 68)⟩,⟨Z1126,Z4526,Z1126,Z1126⟩,⟨Z1935,Z5234,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6106,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z3803,Z7655,Z387⟩,⟨(R u121 Z1280 121),Z4701,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,(R Z5424 u91 91),Z2062,Z2062⟩,⟨(R u128 Z2896 128),Z6469,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u14 Z670 14),Z4122,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R Z1496 u125 125),(R Z4970 u79 79),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2290 u106 106),Z5552,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6852,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4298,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1739,(R Z5093 u91 91),Z1739,Z1739⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5759 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,Z7124,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3422,(R Z7133 u30 30),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4314 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),(R Z5101 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z5773 u106 106),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z176 1),Z3620,(R (R Z7445 u16 16) u30 30),(R u1 Z176 1)⟩,⟨Z1131,Z4538,Z1131,Z1131⟩,⟨Z1945,(R Z5258 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z6130 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3828,Z7669,(R u65 Z418 65)⟩,⟨Z1302,Z4714,Z1302,Z1302⟩,⟨Z2072,(R Z5430 u91 91),Z2072,Z2072⟩,⟨(R u128 Z2903 128),(R Z6494 u30 30),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4134,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1533,(R Z4977 u79 79),Z1533,Z1533⟩,⟨(R u109 Z2328 109),Z5567,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6904,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R Z7196 u16 16),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4356 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1815,(R Z5152 u106 106),Z1815,Z1815⟩,⟨Z2623,Z5838,Z2623,Z2623⟩⟩,⟨⟨(R u14 Z243 14),Z3683,(R Z7468 u16 16),(R u14 Z243 14)⟩,⟨Z1166,(R Z4572 u106 106),Z1166,Z1166⟩,⟨Z1967,Z5297,Z1967,Z1967⟩,⟨(R u117 Z2780 117),Z6242,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3875,(R Z7739 u30 30),(R (R Z488 u78 78) u106 106)⟩,⟨Z1334,(R Z4912 u79 79),Z1334,Z1334⟩,⟨Z2145,(R (R Z5467 u91 91) u106 106),Z2145,Z2145⟩,⟨(R u121 Z2932 121),Z6610,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4174,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u32 Z1560 32),(R (R Z5014 u79 79) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u14 Z2368 14),Z5661,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u128 Z3200 128),(R Z6944 u16 16),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3536,(R Z7299 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,Z4406,Z1070,Z1070⟩,⟨(R u68 Z1853 68),Z5181,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2667,Z5871,Z2667,Z2667⟩⟩,⟨⟨Z302,Z3722,Z7506,Z302⟩,⟨(R u32 Z1193 32),Z4613,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2002 u47 47),Z5352,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2817 53),(R Z6342 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4056 u79 79),Z7825,(R u4 Z548 4)⟩,⟨Z1367,(R Z4933 u79 79),Z1367,Z1367⟩,⟨(R Z2212 u47 47),(R Z5497 u91 91),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2956 57),Z6742,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z895,Z4226,Z895,Z895⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5045 u79 79),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2454,Z5689,Z2454,Z2454⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7023,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3579,(R Z7414 u16 16),(R u68 Z160 68)⟩,⟨Z1114,Z4496,Z1114,Z1114⟩,⟨(R u117 Z1909 117),(R Z5216 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2721 53),Z6014,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3778,Z7634,(R u4 Z353 4)⟩,⟨(R Z1232 u96 96),Z4673,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2033,Z5401,Z2033,Z2033⟩,⟨Z2859,Z6418,Z2859,Z2859⟩⟩,⟨⟨Z595,(R Z4100 u79 79),Z595,Z595⟩,⟨Z1474,(R (R (R Z4956 u79 79) u91 91) u106 106),Z1474,Z1474⟩,⟨Z2242,(R Z5532 u106 106),Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6794,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z935,Z4270,Z935,Z935⟩,⟨(R u65 Z1698 65),Z5072,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 (R u111 Z2490 111) 128),Z5733,(R u128 (R u111 Z2490 111) 128),(R u128 (R u111 Z2490 111) 128)⟩,⟨Z3352,(R Z7080 u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,Z7159,(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z4328 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1773,Z5114,Z1773,Z1773⟩,⟨Z2582,(R Z5782 u106 106),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3641,(R (R Z7449 u16 16) u30 30),(R u65 Z202 65)⟩,⟨Z1137,Z4548,Z1137,Z1137⟩,⟨Z1950,Z5266,Z1950,Z1950⟩,⟨(R (R u117 Z2752 117) u125 125),Z6150,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z3832,Z7706,(R u65 Z427 65)⟩,⟨(R Z1313 u30 30),Z4718,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2080,(R Z5447 u91 91),Z2080,Z2080⟩,⟨(R u57 Z2914 57),Z6526,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z722,Z4148,Z722,Z722⟩,⟨(R Z1548 u96 96),(R Z4993 u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z5576,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6913,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7220,(R u65 Z34 65)⟩,⟨(R u53 Z1030 53),(R Z4366 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1822 4),Z5159,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z5845,Z2645,Z2645⟩⟩,⟨⟨Z270,Z3691,(R Z7474 u16 16),Z270⟩,⟨Z1173,(R Z4576 u106 106),Z1173,Z1173⟩,⟨Z1971,Z5309,Z1971,Z1971⟩,⟨(R u117 Z2784 117),Z6286,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z3879,Z7783,Z493⟩,⟨Z1338,(R Z4919 u79 79),Z1338,Z1338⟩,⟨Z2151,(R (R Z5472 u91 91) u106 106),Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z6654,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4186,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1564,(R (R Z5019 u79 79) u106 106),Z1564,Z1564⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5666 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3233 u64 64),Z6965,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R Z7303 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),Z4418,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1860 68),Z5188,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u60 60),Z5962,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z317,Z3729,(R Z7522 u30 30),Z317⟩,⟨(R u32 Z1202 32),Z4650,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u111 Z2008 111),Z5359,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2821 53),(R Z6362 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4062 u79 79) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1399 32),(R Z4938 u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u111 Z2220 111),(R Z5502 u91 91),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2977 121),(R Z6779 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z903,Z4234,Z903,Z903⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5050 u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),Z5698,(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7053 u16 16),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,(R Z7425 u16 16),(R u68 Z164 68)⟩,⟨Z1119,Z4508,Z1119,Z1119⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5223,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2725 53),Z6050,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3791,(R Z7644 u30 30),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),Z4690,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z5411,Z2052,Z2052⟩,⟨(R Z2883 u64 64),Z6442,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4107 u79 79),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1479,(R (R Z4961 u79 79) u91 91),Z1479,Z1479⟩,⟨Z2264,Z5538,Z2264,Z2264⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6819 u30 30),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z942,(R Z4276 u106 106),Z942,Z942⟩,⟨Z1717,Z5082,Z1717,Z1717⟩,⟨Z2495,Z5743,Z2495,Z2495⟩,⟨Z3359,Z7087,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R Z7188 u16 16),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),(R Z4334 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,(R Z5138 u106 106),Z1788,Z1788⟩,⟨Z2601,Z5798,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3647,(R Z7455 u16 16),(R u65 Z212 65)⟩,⟨Z1155,(R Z4554 u106 106),Z1155,Z1155⟩,⟨Z1957,(R Z5275 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z6186,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3840,Z7719,Z436⟩,⟨Z1319,Z4732,Z1319,Z1319⟩,⟨(R u57 Z2086 57),(R Z5453 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),(R Z6562 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4154,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5001 u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2360,Z5582,Z2360,Z2360⟩,⟨(R Z3179 u64 64),(R Z6935 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,Z7276,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4382 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1831 4),Z5164,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z5852,Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3707,(R Z7481 u16 16),(R Z279 u78 78)⟩,⟨Z1178,(R Z4585 u106 106),Z1178,Z1178⟩,⟨Z1975,(R Z5320 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z6306 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z514,Z3883,Z7803,Z514⟩,⟨Z1346,(R Z4923 u79 79),Z1346,Z1346⟩,⟨Z2158,(R Z5479 u91 91),Z2158,Z2158⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z864,(R Z4194 u91 91),Z864,Z864⟩,⟨Z1568,(R Z5025 u79 79),Z1568,Z1568⟩,⟨(R u111 Z2432 111),(R Z5671 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z6976,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R Z7358 u30 30),(R u4 Z152 4)⟩,⟨(R Z1102 u30 30),(R Z4473 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1865,Z5201,Z1865,Z1865⟩,⟨(R u124 Z2700 124),Z5978,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z332 u79 79),Z3758,Z7574,(R Z332 u79 79)⟩,⟨Z1212,Z4656,Z1212,Z1212⟩,⟨(R u111 Z2014 111),(R Z5375 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2835 117),Z6378,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4076 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u60 60),(R Z4943 u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2224,Z5521,Z2224,Z2224⟩,⟨(R u57 Z3010 57),(R (R Z6783 u16 16) u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z913,Z4246,Z913,Z913⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5057,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u111 Z2481 111),(R Z5710 u106 106),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3326,(R Z7071 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,(R Z7432 u16 16),(R u68 Z168 68)⟩,⟨Z1123,(R Z4514 u106 106),Z1123,Z1123⟩,⟨Z1928,Z5228,Z1928,Z1928⟩,⟨(R u53 Z2735 53),Z6077,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3799,(R Z7648 u30 30),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),Z4694,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z5419 u91 91),Z2058,Z2058⟩,⟨(R u128 Z2893 128),Z6458,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4116 u79 79),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1487,(R Z4967 u79 79),Z1487,Z1487⟩,⟨(R u124 Z2274 124),(R Z5546 u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3087 124),(R Z6839 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z964 u91 91),Z4293,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1735,(R Z5090 u91 91),Z1735,Z1735⟩,⟨(R u128 Z2499 128),Z5752,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3385,Z7112,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7192 u16 16) u30 30),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z4349 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1803,Z5147,Z1803,Z1803⟩,⟨Z2609,Z5810,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z219 65),Z3674,(R Z7462 u16 16),(R u65 Z219 65)⟩,⟨Z1161,(R Z4565 u106 106),Z1161,Z1161⟩,⟨Z1963,Z5283,Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6206,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3866,(R Z7734 u30 30),(R u14 Z459 14)⟩,⟨Z1328,(R Z4907 u79 79),Z1328,Z1328⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5458 u91 91),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2927 57),Z6586,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4168,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1556 32),(R Z5008 u79 79),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u14 Z2364 14),Z5654,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3183 u30 30),(R Z6939 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3528,(R Z7295 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z4396,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1837 4),Z5176,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z5862,Z2662,Z2662⟩⟩,⟨⟨Z290,Z3716,Z7499,Z290⟩,⟨Z1182,Z4596,Z1182,Z1182⟩,⟨Z1984,Z5328,Z1984,Z1984⟩,⟨(R u53 Z2807 53),(R Z6322 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3970,Z7813,(R Z543 u91 91)⟩,⟨Z1358,(R Z4928 u79 79),Z1358,Z1358⟩,⟨Z2162,(R Z5490 u91 91),Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z6725,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z887,Z4210,Z887,Z887⟩,⟨Z1572,(R Z5037 u79 79),Z1572,Z1572⟩,⟨(R u111 (R u109 Z2439 109) 111),Z5676,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R u111 Z3257 111),Z7005,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3574,(R (R Z7401 u16 16) u30 30),(R u4 Z156 4)⟩,⟨Z1107,Z4486,Z1107,Z1107⟩,⟨(R u117 Z1900 117),(R Z5210 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2707 124),Z5998,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3762,Z7601,(R u4 Z340 4)⟩,⟨Z1224,Z4660,Z1224,Z1224⟩,⟨(R u111 Z2023 111),Z5383,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 Z2845 117),Z6402,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4088 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z4951 u79 79),Z1447,Z1447⟩,⟨(R u111 Z2232 111),Z5526,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3014 57),(R Z6787 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z917,(R Z4254 u91 91),Z917,Z917⟩,⟨(R u1 Z1663 1),Z5064,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 (R u111 Z2486 111) 128),Z5718,(R u128 (R u111 Z2486 111) 128),(R u128 (R u111 Z2486 111) 128)⟩,⟨Z3337,(R Z7075 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3615,(R Z7439 u16 16),(R u68 Z172 68)⟩,⟨Z1127,Z4528,Z1127,Z1127⟩,⟨Z1937,(R Z5248 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2740 117),(R Z6110 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,Z7656,(R u1 Z389 1)⟩,⟨(R Z1282 u91 91),Z4702,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2065,(R Z5425 u91 91),Z2065,Z2065⟩,⟨(R u128 Z2899 128),Z6470,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4124,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R Z1497 u125 125),(R Z4972 u79 79),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5554,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6859,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4300,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1744,(R Z5095 u91 91),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5768 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7126,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38355 ok38355)
