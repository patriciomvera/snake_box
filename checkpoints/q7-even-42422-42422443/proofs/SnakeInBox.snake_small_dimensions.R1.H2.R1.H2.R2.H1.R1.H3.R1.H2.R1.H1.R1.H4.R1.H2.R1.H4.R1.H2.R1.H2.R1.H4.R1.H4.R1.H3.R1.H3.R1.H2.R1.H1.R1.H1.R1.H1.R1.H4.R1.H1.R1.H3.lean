import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20401 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 819750794927980590) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 15235022880) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 104464342564896) (lf 1663051) (lf 1663051)) (lf 1859763)) (node (node (lf 11610988683) (lf 119859250413626) (lf 11610988683) (lf 11610988683)) (node (lf 132503030849709) (lf 7010438364923710062604) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 8560145037491505184828) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 1677910037) (lf 126459138850916) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 7969849201842958352398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 130307766132933) (lf 3227961)) (node (node (lf 516119) (lf 9150621013826612281444) (lf 516119) (lf 516119)) (node (lf 69823216672815) (lf 7010591492808599076886) (lf 69823216672815) (lf 69823216672815)) (lf 8389501005) (lf 3473789))) (node (node (node (lf 565253) (lf 1035923578652573742) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 1022435873809694758) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 101166076067876) (lf 130305886822541) (lf 130305886822541)) (lf 16712114357)) (node (node (lf 5435957263) (lf 117661435084876) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 5903624714399380570126) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043081) (lf 118760544075846) (lf 136903762043081) (lf 136903762043081)) (lf 1148555360443678910)) (node (node (lf 12416458905) (lf 1117004865827618892) (lf 12416458905) (lf 12416458905)) (node (lf 1116994424628740264) (lf 6789122476433113088020) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 66527500755045) (lf 3457357)) (node (node (lf 88253503491431971867082756) (lf 1022405085873045518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 114359276273686) (lf 13624729795) (lf 13624729795)) (lf 7584211023) (lf 14362386518))) (node (node (node (lf 598033) (lf 138550545711156) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 12349038648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131955422757064) (lf 7010609516003201613862) (lf 131955422757064) (lf 131955422757064)) (lf 16712130791)) (node (node (lf 14027202705) (lf 16912449614) (lf 14027202705) (lf 14027202705)) (node (lf 103915996995749) (lf 6493947546356924235790) (lf 103915996995749) (lf 103915996995749)) (lf 6510305359) (lf 3293449)) (node (node (lf 12684894363) (lf 119853210615886) (lf 12684894363) (lf 12684894363)) (node (lf 105015911211163) (lf 7674692292762348781588) (lf 105015911211163) (lf 105015911211163)) (lf 9150666052579047833768) (lf 3424613)) (node (node (lf 88859811084653856798556166) (lf 1022420479438716948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 7969822186842263846938) (lf 56630687948871) (lf 56630687948871)) (lf 13577312605488510992432) (lf 1035945571099918422))) (node (node (node (lf 2885787659) (lf 119858981978166) (lf 2885787659) (lf 2885787659)) (node (lf 131404458762415) (lf 1022435876628267088) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 114361021104176) (lf 48933972254741) (lf 48933972254741)) (lf 13872496542763149099064)) (node (node (lf 10182981044251920580612) (lf 136353804124246) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 7010510423617259749390) (lf 34638307581975) (lf 34638307581975)) (lf 1040463) (lf 3260709)) (node (node (lf 4228128795) (lf 1117018059967332436) (lf 4228128795) (lf 4228128795)) (node (lf 12685107373) (lf 6493974572352735019030) (lf 12685107373) (lf 12685107373)) (lf 1958115) (lf 3391859)) (node (node (lf 7046766631) (lf 1044959918186889238) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 8560036935707285307424) (lf 5436416069) (lf 5436416069)) (lf 974931) (lf 119858310889516)))) (node (node (node (node (lf 286739) (lf 11677630510) (lf 286739) (lf 286739)) (node (lf 11745468587) (lf 1022418281489170468) (lf 11745468587) (lf 11745468587)) (node (lf 14698520779) (lf 8560172043696106668064) (lf 14698520779) (lf 14698520779)) (lf 8389599349)) (node (node (lf 13758734477) (lf 136351925076026) (lf 13758734477) (lf 13758734477)) (node (lf 1080961229026328744) (lf 7674584201973245181964) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076770979996205891734) (lf 114361826410556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1711436586065756268)) (node (node (lf 2214797333) (lf 139653278580836) (lf 2214797333) (lf 2214797333)) (node (lf 9076653868811560468630) (lf 107761669537806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074085041039229092) (lf 3391803)) (node (node (lf 1297089471455625232) (lf 1022405085738827788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866551) (lf 7305757412386998288406) (lf 140200551866551) (lf 140200551866551)) (lf 16980517101) (lf 3408255))) (node (node (node (lf 1613957) (lf 8486322028001467220020) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 1022425978875985968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 7969840206738331500580) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1135043461982748852)) (node (node (lf 3288604689) (lf 126457528238156) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 5903633721598635327502) (lf 12550824099) (lf 12550824099)) (lf 136354006220952) (lf 16980582641)) (node (node (lf 3959644179) (lf 1135019264605585484) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 87970862596116) (lf 1531963) (lf 1531963)) (lf 66527500738601) (lf 3473749)) (node (node (lf 99517413499043) (lf 1022418280012775438) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 6789122479731647971354) (lf 1613893) (lf 1613893)) (lf 8523735119) (lf 15301640199))) (node (node (node (lf 1384583) (lf 963869282075836468) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 15235252284) (lf 1433647) (lf 1433647)) (node (lf 1080978823225868432) (lf 7969822198936891752496) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 17114783959)) (node (node (lf 10134659219) (lf 786516) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8559982882616152113166) (lf 101716973625493) (lf 101716973625493)) (lf 8523620439) (lf 3293453)) (node (node (lf 10805747853) (lf 126450683084878) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150619963546) (lf 114359142055956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 892971) (lf 3457383)) (node (node (lf 127005338427555) (lf 15234924564) (lf 127005338427555) (lf 127005338427555)) (node (lf 118210990497987) (lf 7674701303260138422298) (lf 118210990497987) (lf 118210990497987)) (lf 132507191877809) (lf 131948912312325))) (node (node (node (lf 11476770955) (lf 131953610063926) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1044959922079203408) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 7674692312553558081592) (lf 1761367) (lf 1761367)) (lf 16712114409)) (node (node (lf 12147957909) (lf 125358956118106) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 7010555459613533536270) (lf 101717107957927) (lf 101717107957927)) (lf 53332287299617) (lf 3440943)) (node (node (lf 270359) (lf 9371927891819419615318) (lf 270359) (lf 270359)) (node (lf 139100905971885) (lf 7674566193072293806102) (lf 139100905971885) (lf 139100905971885)) (lf 1859787) (lf 3252619)) (node (node (lf 3825606697) (lf 15234973722) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 7674638256163890004000) (lf 7047094345) (lf 7047094345)) (lf 679987) (lf 136350985551916)))) (node (node (node (node (lf 1597579) (lf 125356003328046) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1022435873675477028) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 8560226086891635212320) (lf 1679437) (lf 1679437)) (lf 8389566565)) (node (node (lf 783705509597364358) (lf 918836585008037946) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 7969786150348663422988) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 114361960628286) (lf 53332287348821) (lf 53332287348821)) (lf 1711436585663037500)) (node (node (lf 5972959257) (lf 138554572243056) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289750265880) (lf 114358739402766) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 57731273252903) (lf 3244349)) (node (node (lf 11476967587) (lf 1022420478901846028) (lf 11476967587) (lf 11476967587)) (node (lf 1144019321196298414) (lf 7231979443291280621590) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 15906676941) (lf 1080958476085460999))) (node (node (node (lf 319495) (lf 12080283700) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 1022420481854636088) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 127554355527716) (lf 44535523106831) (lf 44535523106831)) (lf 8121147479)) (node (node (lf 10805715087) (lf 139651667968076) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 6936651389728249266190) (lf 33538930286629) (lf 33538930286629)) (lf 12765696388194831515674) (lf 17047683312)) (node (node (lf 12550627467) (lf 8855473095452583051340) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 7674584206371291693076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789404901) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 1022431474152505358) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 87971265249306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114734831) (lf 16644104312))) (node (node (node (lf 1646737) (lf 1135006070466052148) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 1022425980218163268) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 7305757426680649449520) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 10403111059) (lf 16643981396) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 6789122473134578204686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1040481) (lf 3277077)) (node (node (lf 846764701211852940) (lf 1080989262411497550) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 33539064504365) (lf 6493947550754970746902) (lf 33539064504365) (lf 33539064504365)) (lf 811051) (lf 3457387)) (node (node (lf 8486285992611741450374) (lf 1022407285433204758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 127553684439066) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175145169) (lf 95669054717996))) (node (node (node (lf 13624270987) (lf 1035927976699134006) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 1044959922616074328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 107764488110136) (lf 48934106488855) (lf 48934106488855)) (lf 16712016057)) (node (node (lf 84023517546404981246148614) (lf 138553095848026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505339063) (lf 6936804512115580141582) (lf 135802505339063) (lf 135802505339063)) (lf 1876195) (lf 3260721)) (node (node (lf 1812127759) (lf 1144031961552781398) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 6936714444521079078934) (lf 1564735) (lf 1564735)) (lf 9224444023323630321834) (lf 3449251)) (node (node (lf 11879653543) (lf 1022413883174158368) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 7010591498306157215776) (lf 14564270279) (lf 14564270279)) (lf 2007251) (lf 94564443078700)))) (node (node (node (node (lf 7158066364012550996100) (lf 918829986730311726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1022418281623388198) (lf 12550758539) (lf 12550758539)) (node (lf 12249124496039062568972) (lf 6936768495413189017636) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7852564533)) (node (node (lf 1187857) (lf 1026922976333529146) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 7674728317161321299980) (lf 3959840787) (lf 3959840787)) (node (lf 103971162662587912732344344) (lf 114362363281476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2089087)) (node (node (lf 14563877015) (lf 963882476215320652) (lf 14563877015) (lf 14563877015)) (node (lf 136901614297241) (lf 7010438369321756573716) (lf 136901614297241) (lf 136901614297241)) (lf 9076870068535266394278) (lf 3293509)) (node (node (lf 12013887651) (lf 15234859020) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8560145016600784257046) (lf 4765294659) (lf 4765294659)) (lf 15906480301) (lf 13690830855))) (node (node (node (lf 1368199) (lf 125356405981236) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 972878681226281016) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 8560081975002093977638) (lf 53331750412365) (lf 53331750412365)) (lf 7986798679)) (node (node (lf 11879456909) (lf 786510) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337380) (lf 7969669057857863204878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 137453651968154) (lf 3178761)) (node (node (lf 120409073868939) (lf 981902372551442510) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 96766955749396) (lf 105016045559979) (lf 105016045559979)) (lf 9150666052579048063176) (lf 3318163)) (node (node (lf 8412526040113757855876) (lf 1022399588717477908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 7010555466210603302938) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17114718383) (lf 17046757502))) (node (node (node (lf 7379454317793767374980) (lf 112162400469046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1022431477910601798) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569923) (lf 7969849220534656024624) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466164280)) (node (node (lf 14161240211) (lf 14362083414) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7969714093854136991758) (lf 1499191) (lf 1499191)) (lf 745551) (lf 3244321)) (node (node (lf 103364428988556) (lf 125351037239380) (lf 103364428988556) (lf 103364428988556)) (node (lf 1423171021246464044) (lf 7674539171474529533974) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 1941731) (lf 3441009)) (node (node (lf 1384489) (lf 1022425977131155478) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 90170691190816) (lf 4899528773) (lf 4899528773)) (lf 8892402629997261095088) (lf 112161729380396))) (node (node (node (lf 1155085) (lf 112162668904506) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 7674485122781442850828) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415303) (lf 7231979464182001549372) (lf 135804250415303) (lf 135804250415303)) (lf 1040507)) (node (node (lf 7896026202252887867526) (lf 16107044960) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 7674692289463813898254) (lf 100617327796375) (lf 100617327796375)) (lf 57731139018789) (lf 3359031)) (node (node (lf 221199) (lf 1144034160576036954) (lf 221199) (lf 221199)) (node (lf 4228341807) (lf 7010555464011580047382) (lf 4228341807) (lf 4228341807)) (lf 7584194605) (lf 3375485)) (node (node (lf 12416524453) (lf 1022424878290599968) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 7010609512704666730528) (lf 15638012101) (lf 15638012101)) (lf 2023603) (lf 1116987273641623596))))) (node (node (node (node (node (lf 548871) (lf 102266258800686) (lf 548871) (lf 548871)) (node (lf 1400875) (lf 1044959918857977888) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 8560145022098342395936) (lf 5302231115) (lf 5302231115)) (lf 1728691)) (node (node (lf 13758472331) (lf 12483035194) (lf 13758472331) (lf 13758472331)) (node (lf 132503030849705) (lf 82472767504396) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108004270019068102) (lf 107764756545596) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056411)) (node (node (lf 2214797335) (lf 131956697071716) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 104463134605326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108474179749) (lf 3277113)) (node (node (lf 516111) (lf 1022395190134030348) (lf 516111) (lf 516111)) (node (lf 8523341879) (lf 7674674279463350894614) (lf 8523341879) (lf 8523341879)) (lf 8389500973) (lf 3539325))) (node (node (node (lf 1155205) (lf 1080959575597514798) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 15235072038) (lf 33538393350157) (lf 33538393350157)) (node (lf 1062963875027697860) (lf 8560118002699601379364) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16980549861)) (node (node (lf 2214731789) (lf 119860458373196) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 7010429358823966933006) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 118761215164496) (lf 136903762043033) (lf 136903762043033)) (lf 17114833145)) (node (node (lf 14563942553) (lf 1026932871938080844) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424628740248) (lf 7010483405318030360596) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 57731273498665) (lf 3490125)) (node (node (lf 88255274378863047984037892) (lf 1022407284896333838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 118757322850326) (lf 14161600707) (lf 14161600707)) (lf 7584210991) (lf 14362402902))) (node (node (node (lf 79791760605869320014184452) (lf 139650057355316) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 1044959920468590648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912656949392) (lf 103365233573926) (lf 114912656949392) (lf 114912656949392)) (lf 16712130775)) (node (node (lf 1204243) (lf 17046683726) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7010456380421731205134) (lf 99517816152213) (lf 99517816152213)) (lf 8523620443) (lf 3326217)) (node (node (lf 10403094669) (lf 1080983764853276750) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 7969840197942238478356) (lf 102816351084699) (lf 102816351084699)) (lf 9150666052578913616040) (lf 3457381)) (node (node (lf 88859811120682653817520134) (lf 1022425976996937748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 7010609509406131847194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13577312605488510795824) (lf 125351037239303))) (node (node (node (lf 5033271307) (lf 12214599734) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221903) (lf 13959454800) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623812) (lf 8560226095687728234544) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712130793)) (node (node (lf 83418980840614172431630340) (lf 138552827412566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 7305658328797149446158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510288977) (lf 3309861)) (node (node (lf 270363) (lf 1080990361923141716) (lf 270363) (lf 270363)) (node (lf 139100906021037) (lf 6789122477532624715798) (lf 139100906021037) (lf 139100906021037)) (lf 2056431) (lf 3424627)) (node (node (lf 3288670245) (lf 1022405086678351898) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 6936768493214165762080) (lf 5973286981) (lf 5973286981)) (lf 974899) (lf 11543511084)))) (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 1022420480512458788) (lf 11611234467) (lf 11611234467)) (node (lf 13758980235) (lf 7674737335355692335136) (lf 13758980235) (lf 13758980235)) (lf 8121131109)) (node (node (lf 7527046280383705464964) (lf 138550948364346) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 7969732107153134878732) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108004270018969750) (lf 118759872987196) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 14020088513050675347516)) (node (node (lf 3825410069) (lf 131956831289446) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 8560172033800502018062) (lf 1515577) (lf 1515577)) (lf 8707908163813707907236) (lf 3440955)) (node (node (lf 10805772432) (lf 1022407284762116108) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 7674692293861860409366) (lf 140200551866543) (lf 140200551866543)) (lf 16175177933) (lf 3441023))) (node (node (node (lf 1105927) (lf 102266661453876) (lf 1105927) (lf 1105927)) (node (lf 103915460059277) (lf 1022431476434206768) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 103365099356196) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543)) (node (node (lf 5436088337) (lf 131955086458956) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 6124994650483552600078) (lf 12550824083) (lf 12550824083)) (lf 1117012018962432152) (lf 139654890193136)) (node (node (lf 6107389979) (lf 8855401037858544992332) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 8560009907512451268628) (lf 34638710399003) (lf 34638710399003)) (lf 108807751456828358694338600) (lf 3490133)) (node (node (lf 125905692565667) (lf 1022421578547707918) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 6936696432321592819738) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087) (lf 15301927012))) (node (node (node (lf 1646727) (lf 1026919677798547508) (lf 1646727) (lf 1646727)) (node (lf 34637904994343) (lf 1044959920737026108) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728595) (lf 101166881374256) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 10403094675) (lf 15301640276) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 6051252710184853962766) (lf 134702591025301) (lf 134702591025301)) (lf 794711) (lf 3244303)) (node (node (lf 12684894357) (lf 131948912312398) (lf 12684894357) (lf 12684894357)) (node (lf 9224218816401005428890) (lf 118757188632596) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 909411) (lf 3211625)) (node (node (lf 127005875298467) (lf 1044959918052671508) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 7969849208440028119066) (lf 127008023044291) (lf 127008023044291)) (lf 16175177961) (lf 131948912312327))) (node (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 14496325720) (lf 131404458745999) (lf 131404458745999)) (node (lf 48934106587159) (lf 7969840217733447778360) (lf 48934106587159) (lf 48934106587159)) (lf 16712114393)) (node (node (lf 810731505810817156) (lf 126458467762266) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 7305703364793423233038) (lf 101717107957911) (lf 101717107957911)) (lf 827491) (lf 3457327)) (node (node (lf 4228128783) (lf 1026938369496318038) (lf 4228128783) (lf 4228128783)) (node (lf 16980091061) (lf 7969714098252183502870) (lf 16980091061) (lf 16980091061)) (lf 1859755) (lf 3375481)) (node (node (lf 7046832169) (lf 1044959918455324698) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 7969786161343779700768) (lf 7047159881) (lf 7047159881)) (lf 111830139851395718072385586) (lf 138550008840236)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 15235055652) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 118757993938976) (lf 44535388872717) (lf 44535388872717)) (lf 8389566549)) (node (node (lf 79174434898054) (lf 8855355991966666555450) (lf 79174434898054) (lf 79174434898054)) (node (lf 3691421747) (lf 96766418878476) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882133) (lf 118760007204926) (lf 66526426882133) (lf 66526426882133)) (lf 16980549821)) (node (node (lf 10268893333) (lf 139654083887216) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 118756785979406) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 108203214782563847118798886) (lf 3350935)) (node (node (lf 12013838499) (lf 1022421578413490188) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044470) (lf 7674701301061115166742) (lf 139650796044470) (lf 139650796044470)) (lf 15906676909) (lf 819754097288069172))) (node (node (node (lf 581639) (lf 117659824472116) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 855785090914435128) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465167) (lf 6789194543922755797030) (lf 5436465167) (lf 5436465167)) (lf 8121147447)) (node (node (lf 11879456911) (lf 688206) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 7010438366023221690382) (lf 33538930286613) (lf 33538930286613)) (lf 120410684874907) (lf 16913465584)) (node (node (lf 14698111115) (lf 9150621000632472748108) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 91269397528596) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136904835916005) (lf 3440987)) (node (node (lf 8412490009117514285188) (lf 1022435872199081998) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 8560009910810986151962) (lf 125907840311491) (lf 125907840311491)) (lf 16175194287) (lf 16912523388))) (node (node (node (lf 1384601) (lf 8412679166894570913844) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 1022431477776384068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 7674692308155511570480) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 12013723795) (lf 16912449620) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 6936696425724523053070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6107619407) (lf 3293461)) (node (node (lf 87971266199692) (lf 1026938369496236116) (lf 87971266199692) (lf 87971266199692)) (node (lf 68723570860085) (lf 6936669408524805292054) (lf 68723570860085) (lf 68723570860085)) (lf 614443) (lf 3285391)) (node (node (lf 8486322021408760414342) (lf 1022408384944848918) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789254) (lf 6936714450018637217824) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16175145137) (lf 98967589650476))) (node (node (node (lf 11476885643) (lf 9150548930943806783542) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 15571116136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839052823) (lf 114361557975096) (lf 5839052823) (lf 5839052823)) (lf 16711884985)) (node (node (lf 118209782145171) (lf 139652607492186) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 7010591488410552565774) (lf 101717107859607) (lf 101717107859607)) (lf 1892579) (lf 3309873)) (node (node (lf 4228079639) (lf 8486529212276024311894) (lf 4228079639) (lf 4228079639)) (node (lf 34638576148527) (lf 7305658333195195957270) (lf 34638576148527) (lf 34638576148527)) (lf 7584194661) (lf 3473785)) (node (node (lf 12416524455) (lf 1022418281220735008) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 7674674284960909033504) (lf 15638012103) (lf 15638012103)) (lf 2007219) (lf 963864884029325356)))) (node (node (node (node (lf 106501) (lf 918829987938271278) (lf 106501) (lf 106501)) (node (lf 6862972516324592599178) (lf 1022424878693253158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7969786163542802956324) (lf 114912724082829) (lf 114912724082829)) (lf 7852433461)) (node (node (lf 1140973581) (lf 1080966172667281466) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 8560172032700990390284) (lf 12282405043) (lf 12282405043)) (node (lf 103972048106303450790821912) (lf 8560226106682844512324) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 112156629123148) (lf 10805780629) (lf 10805780629)) (node (lf 136901614280873) (lf 7969669061156398088212) (lf 136901614280873) (lf 136901614280873)) (lf 9076870067985174806694) (lf 3342661)) (node (node (lf 8338730055520019054755) (lf 1044959917515800588) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 107762206408726) (lf 13356277955) (lf 13356277955)) (lf 9298240007367613317292) (lf 1089614))) (node (node (node (lf 1630343) (lf 126455917625396) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 1022435875017654328) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843434573) (lf 7674674288259443916838) (lf 62127843434573) (lf 62127843434573)) (lf 7986798647)) (node (node (lf 14026940557) (lf 15301640270) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 82472901722126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1126020317460381850) (lf 3211529)) (node (node (lf 981886983751221386) (lf 117654187327566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 7674674278363839266836) (lf 105016045559963) (lf 105016045559963)) (lf 9150666052579048063144) (lf 3514795)) (node (node (lf 1368103) (lf 1022405086275698708) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 7231916395095520575514) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974385) (lf 112159246516300))) (node (node (node (lf 1138699) (lf 12214452278) (lf 1138699) (lf 1138699)) (node (lf 105015240155303) (lf 1022435875957178438) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698569875) (lf 104465416306736) (lf 14698569875) (lf 14698569875)) (lf 13872496543863466033208)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 87970459942926) (lf 34638441930791) (lf 34638441930791)) (lf 1040475) (lf 3277089)) (node (node (lf 103364831641740) (lf 126450683084884) (lf 103364831641740) (lf 103364831641740)) (node (lf 103916399665325) (lf 84672461881366) (lf 103916399665325) (lf 103916399665325)) (lf 2056429) (lf 3457393)) (node (node (lf 2751782949) (lf 1022431474689376278) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 6789149504627947126816) (lf 5436416071) (lf 5436416071)) (lf 974965) (lf 11543363628))) (node (node (node (lf 9887652990688889487364) (lf 12482887738) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 6051198665889813790732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 7305766440476973973564) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 963870386017198214) (lf 16643981408) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015642742935) (lf 103363622961166) (lf 105015642742935) (lf 105015642742935)) (lf 107598678076773038304280644) (lf 3408183)) (node (node (lf 516123) (lf 1035953265466703968) (lf 516123) (lf 516123)) (node (lf 69823216705583) (lf 7674638250666331865110) (lf 69823216705583) (lf 69823216705583)) (lf 8389501029) (lf 3391869)) (node (node (lf 15637749925) (lf 1022425977802244128) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 103364830920736) (lf 14564335817) (lf 14564335817)) (lf 2056419) (lf 9150548925446248644652))))) (node (node (node (node (node (lf 155659) (lf 112161863598126) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1022408385884373028) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 7674728328156437577760) (lf 6107537483) (lf 6107537483)) (lf 9224480056518695862450)) (node (node (lf 112711552835723) (lf 125356808634426) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030849681) (lf 6493974566855176880140) (lf 132503030849681) (lf 132503030849681)) (node (lf 972895731106496662) (lf 7969885255928744820796) (lf 972895731106496662) (lf 972895731106496662)) (lf 2056379)) (node (node (lf 3825410071) (lf 136354743648356) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 7305793436785970806798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 130307497435301) (lf 3309881)) (node (node (lf 1318945) (lf 1022399588180606988) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 8560117995003019984918) (lf 8523341871) (lf 8523341871)) (lf 7315497005) (lf 3359103))) (node (node (node (lf 1220741) (lf 100067638165556) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 1044959919260631078) (lf 33538124849165) (lf 33538124849165)) (node (lf 936861435992506508) (lf 7010609514903689986084) (lf 936861435992506508) (lf 936861435992506508)) (lf 16980549813)) (node (node (lf 3288473613) (lf 13690994764) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 81373390077966) (lf 12282388643) (lf 12282388643)) (node (lf 136354006221000) (lf 8560262142076933308496) (lf 136354006221000) (lf 136354006221000)) (lf 17114833137)) (node (node (lf 14564139161) (lf 1035940071327039564) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628641944) (lf 7674566191972782178324) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 66528037642343) (lf 3375445)) (node (node (lf 88255274414891845003001860) (lf 1022408384407977998) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161633475) (lf 127553416003606) (lf 14161633475) (lf 14161633475)) (lf 8523735143) (lf 1089632))) (node (node (node (lf 1187975) (lf 963869282075787316) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1022431477239513148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131955422757008) (lf 104464745218086) (lf 131955422757008) (lf 131955422757008)) (lf 16712130743)) (node (node (lf 1543675923) (lf 14362001492) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 7231817309306648477710) (lf 103916265447589) (lf 103916265447589)) (lf 794715) (lf 3195149)) (node (node (lf 12684845205) (lf 1144034160575987790) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029098) (lf 103364025614356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 909421) (lf 3506533)) (node (node (lf 96218610196643) (lf 1022431474555158548) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217785703672605851654) (lf 7674692296060883664922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194321) (lf 125353386082400))) (node (node (node (lf 9597722763) (lf 125356540198966) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 15235416144) (lf 105015105904807) (lf 105015105904807)) (node (lf 12544308436063486623764) (lf 118759067680816) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16712130777)) (node (node (lf 10182981059645284720644) (lf 139652339056726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 93696104730989123407855638) (lf 91268994875406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510288929) (lf 3162407)) (node (node (lf 2214780943) (lf 1117019159478976596) (lf 2214780943) (lf 2214780943)) (node (lf 16980091067) (lf 6936696430122569564182) (lf 16980091067) (lf 16980091067)) (lf 1958091) (lf 3506547)) (node (node (lf 3825541157) (lf 828747000475746330) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 7010555469509138186272) (lf 7047028805) (lf 7047028805)) (lf 811091) (lf 125355869110316)))) (node (node (node (node (lf 1204363) (lf 119858445107246) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1022425978070679588) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 8560181050895361425440) (lf 14698504387) (lf 14698504387)) (lf 8121131093)) (node (node (lf 5301985295) (lf 139650460008506) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026295952) (lf 7231916387398939181068) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108003719927611542) (lf 127555966140476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756220)) (node (node (lf 5972893717) (lf 136354877866086) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136309) (lf 108861181181966) (lf 66524279136309) (lf 66524279136309)) (lf 9003056068993060733092) (lf 3473723)) (node (node (lf 2617548835) (lf 1022408384273760268) (lf 2617548835) (lf 2617548835)) (node (lf 140200551833775) (lf 7969840199041750106134) (lf 140200551833775) (lf 140200551833775)) (lf 16175177901) (lf 3473791))) (node (node (node (lf 122887) (lf 112162266251316) (lf 122887) (lf 122887)) (node (lf 103915728511141) (lf 15235153968) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062963875027648652) (lf 114360215797796) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523817079)) (node (node (lf 5436219409) (lf 136353133035596) (lf 5436219409) (lf 5436219409)) (node (lf 6863008549520194945170) (lf 6493929531958414721038) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 136354006106264) (lf 17047716088)) (node (node (lf 12550627475) (lf 8486529206778466173004) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 6493992585651732906004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 108807751488355205487591464) (lf 3211609)) (node (node (lf 125906229436579) (lf 1022425976594284558) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926090784102505085681668) (lf 7010483408616565243930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449731119) (lf 15435874309))) (node (node (node (lf 1253521) (lf 1035926877187506228) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 1022431477373730878) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 8560118009296671146032) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 12013707411) (lf 15435874388) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 6125039686479826386958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8523620431) (lf 3195157)) (node (node (lf 12684894349) (lf 138546787385422) (lf 12684894349) (lf 12684894349)) (node (lf 9224227823600260169882) (lf 127553281785876) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 909355) (lf 3309929)) (node (node (lf 127005875364007) (lf 1022401787874983958) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 104463939911706) (lf 963880284776317062) (lf 963880284776317062)) (lf 16175177937) (lf 1035953267547095140))) (node (node (node (lf 10403045515) (lf 139650191573046) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 15235481688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973401671) (lf 7969849224932702535736) (lf 5973401671) (lf 5973401671)) (lf 16712114361)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7674638246268285353998) (lf 105015777091751) (lf 105015777091751)) (lf 843875) (lf 3211569)) (node (node (lf 270351) (lf 1035945568885276758) (lf 270351) (lf 270351)) (node (lf 16980091053) (lf 87970996813846) (lf 16980091053) (lf 16980091053)) (lf 2056395) (lf 3408249)) (node (node (lf 7046897705) (lf 1022407286104293408) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 96767761055776) (lf 13490512069) (lf 13490512069)) (lf 2023669) (lf 139649520484396)))) (node (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1044959919126413348) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 127554087092256) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389566517)) (node (node (lf 95667176464518) (lf 102261024473146) (lf 95667176464518) (lf 95667176464518)) (node (lf 3959857203) (lf 7010609501709550452748) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 7674737355146901635140) (lf 66526963769431) (lf 66526963769431)) (lf 16980484285)) (node (node (lf 10805780631) (lf 138555109113976) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297269) (lf 5903633724897170210836) (lf 136901614297269) (lf 136901614297269)) (lf 131407143297191) (lf 3547567)) (node (node (lf 11476983971) (lf 1022425976460066828) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044462) (lf 7969849206241004863510) (lf 139650796044462) (lf 139650796044462)) (lf 16980484301) (lf 1026919680147488820))) (node (node (node (lf 1171591) (lf 119858847760436) (lf 1171591) (lf 1171591)) (node (lf 103915460010125) (lf 1022424879901212728) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 6936768496512700645414) (lf 5302181903) (lf 5302181903)) (lf 8523800679)) (node (node (lf 14026940559) (lf 14362001486) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 7305586271203111387150) (lf 31339638464533) (lf 31339638464533)) (lf 137453652033738) (lf 3416479)) (node (node (lf 14698373275) (lf 9150666036628746534988) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 6789194534027151147028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136905372803303) (lf 3473755)) (node (node (lf 8412526037914533249156) (lf 15234875406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 6936714446720102334490) (lf 125907840344261) (lf 125907840344261)) (lf 17114718439) (lf 16912539772))) (node (node (node (lf 1646745) (lf 9150548929844295155764) (lf 1646745) (lf 1646745)) (node (lf 91277957943849737030778894) (lf 15235317828) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 7969840213335401267248) (lf 14430134467) (lf 14430134467)) (lf 66527500640313)) (node (node (lf 14161207443) (lf 17046683732) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 7010483402019495477262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8523571287) (lf 3162391)) (node (node (lf 103364831690900) (lf 1035945568885194836) (lf 103364831690900) (lf 103364831690900)) (node (lf 68723570860077) (lf 7010456384819777716246) (lf 68723570860077) (lf 68723570860077)) (lf 109412288176133264657432618) (lf 3375473)) (node (node (lf 8486322024707362447494) (lf 1022418280549646358) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 7010501426313609642016) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506789224625) (lf 7527082324569524437036))) (node (node (node (lf 13624369291) (lf 8486529194683838267446) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 5903597691702104670220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748167) (lf 118759604551736) (lf 119311441748167) (lf 119311441748167)) (lf 9187586568371679461560)) (node (node (lf 819738705199775878) (lf 15301640288) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841255) (lf 101164599672846) (lf 105015642841255) (lf 105015642841255)) (lf 1859779) (lf 3424565)) (node (node (lf 221207) (lf 9150611998930776129622) (lf 221207) (lf 221207)) (node (lf 4228341815) (lf 6789194535126662774806) (lf 4228341815) (lf 4228341815)) (lf 8389533805) (lf 3187075)) (node (node (lf 15637749927) (lf 1022420480244023328) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 7969822190140798730272) (lf 14027399365) (lf 14027399365)) (lf 2023651) (lf 1026915279752036396)))) (node (node (node (node (lf 172037) (lf 981880382318821422) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 1022425978204897318) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8560081973902582349860) (lf 112713566560397) (lf 112713566560397)) (lf 16980582645)) (node (node (lf 2214731791) (lf 13690847308) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 114358605185036) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 8560262135479863541828) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17114783935)) (node (node (lf 12416393365) (lf 1026932871938031692) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280857) (lf 6493947549655459119124) (lf 136901614280857) (lf 136901614280857)) (lf 1908841) (lf 3293511)) (node (node (lf 1351717) (lf 1022399588314824718) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 7674737329858134196246) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 1105998))) (node (node (node (lf 204817) (lf 131953475846196) (lf 204817) (lf 204817)) (node (lf 6936768500368374268044) (lf 12348842040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 101166210285606) (lf 62128917192783) (lf 62128917192783)) (lf 7986667575)) (node (node (lf 11879587985) (lf 16107044942) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740197) (lf 8559964868217642598414) (lf 101716973740197) (lf 101716973740197)) (lf 1126020317460381850) (lf 3227913)) (node (node (lf 10805797013) (lf 1080981565829988430) (lf 10805797013) (lf 10805797013)) (node (lf 103916399648923) (lf 101165002326036) (lf 103916399648923) (lf 103916399648923)) (lf 8855486620552901755048) (lf 3375461)) (node (node (lf 56628540203047) (lf 1022407285298987028) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 7969786158045244817434) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129454063665) (lf 9060483156))) (node (node (node (lf 1006739467) (lf 12214501430) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 15235334214) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380672499858) (lf 107763951239216) (lf 981902380672499858) (lf 981902380672499858)) (lf 113643491687329514818043960)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 8560009904213916385294) (lf 34638441930775) (lf 34638441930775)) (lf 712783) (lf 3178789)) (node (node (lf 2214813719) (lf 1035953265466703956) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 8559982887014198624278) (lf 12685107381) (lf 12685107381)) (lf 1941707) (lf 3482023)) (node (node (lf 3288670247) (lf 1022435872735952918) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 7010510433512864399392) (lf 5973286983) (lf 5973286983)) (lf 958563) (lf 11543412780))) (node (node (node (lf 9887797105876965343236) (lf 12482936890) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 7231790286609372577804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 7674701321951836094524) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 963870385950048390) (lf 16912449632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322647) (lf 8560136005003482988558) (lf 135802505322647) (lf 135802505322647)) (lf 107598678076773038304280612) (lf 3424567)) (node (node (lf 4228046863) (lf 1080989262411497568) (lf 4228046863) (lf 4228046863)) (node (lf 8523341883) (lf 96767089967126) (lf 8523341883) (lf 8523341883)) (lf 7315693645) (lf 3416479)) (node (node (lf 12416589993) (lf 1022431475360464928) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 7674701306558673305632) (lf 15638077641) (lf 15638077641)) (lf 2056403) (lf 98967723868206))))) (node (node (node (node (node (lf 548875) (lf 11677581358) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 1022413883442593828) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 107762877497376) (lf 13758980291) (lf 13758980291)) (lf 2007157)) (node (node (lf 11611021453) (lf 126456320278586) (lf 11611021453) (lf 11611021453)) (node (lf 797232803100295312) (lf 7674566187574735667212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068054) (lf 108864268189756) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701)) (node (node (lf 5972893719) (lf 138553766936676) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 7674728318260832927758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9003074085041039229124) (lf 3359035)) (node (node (lf 6509830161) (lf 1022401787203895308) (lf 6509830161) (lf 6509830161)) (node (lf 105015911309487) (lf 7010609507207108591638) (lf 105015911309487) (lf 105015911309487)) (lf 16175177957) (lf 3383707))) (node (node (node (lf 1351813) (lf 819754093865517108) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 1022418282294476848) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 7674692301558441803812) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443547829)) (node (node (lf 5435957261) (lf 125358016593996) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 5682272792713718054926) (lf 12282388627) (lf 12282388627)) (node (lf 119311374549144) (lf 127557308317776) (lf 119311374549144) (lf 119311374549144)) (lf 17114800369)) (node (node (lf 1269787) (lf 1117004865827668044) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 7969714097152671875092) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66528037642341) (lf 3424597)) (node (node (lf 95119098552483) (lf 1022413881966198798) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 6493974574551758274586) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449927727) (lf 1106016))) (node (node (node (lf 1253511) (lf 1026919677798498356) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 12617277500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131955422724240) (lf 6936804530807277813808) (lf 131955422724240) (lf 131955422724240)) (lf 17114783975)) (node (node (lf 1812111379) (lf 14630469716) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 84671925010446) (lf 103916265447573) (lf 103916265447573)) (lf 6510272591) (lf 3244301)) (node (node (lf 12684845197) (lf 125351037239374) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 104463537258516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 893027) (lf 3424615)) (node (node (lf 100617059360931) (lf 1022435872601735188) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821732469624815622) (lf 8560136011600552755226) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194289) (lf 126450683084807))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 13959651408) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486509076) (lf 8560262124484747264048) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712130745)) (node (node (lf 12147925139) (lf 14630518874) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 6936768483318561112078) (lf 105015777091763) (lf 105015777091763)) (lf 6510223393) (lf 3309863)) (node (node (lf 4228128791) (lf 1117024657037197396) (lf 4228128791) (lf 4228128791)) (node (lf 12685058221) (lf 7010483406417541988374) (lf 12685058221) (lf 12685058221)) (lf 1958059) (lf 3539315)) (node (node (lf 7046766629) (lf 1022431474957811738) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 7231916398394055458848) (lf 5973352521) (lf 5973352521)) (lf 811059) (lf 131952938975276)))) (node (node (node (node (lf 1335435) (lf 11677728814) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1022431475628900388) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 114359947362336) (lf 14698504331) (lf 14698504331)) (lf 8121131061)) (node (node (lf 81605370723237347941498886) (lf 918836583800078394) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961228892078224) (lf 7674638245168773726220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 107764890763326) (lf 1777753) (lf 1777753)) (lf 1711436586065690684)) (node (node (lf 3825475609) (lf 136355548954736) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 8560181040999756775438) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9003074083391570215076) (lf 3522875)) (node (node (lf 11208532131) (lf 1022413881831981068) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 103364159832086) (lf 105015844192430) (lf 105015844192430)) (lf 16980484325) (lf 3539327))) (node (node (node (lf 188423) (lf 12080234548) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1044959919931719728) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 118758262374436) (lf 5436465223) (lf 5436465223)) (lf 8121147495)) (node (node (lf 9731956877) (lf 138552156323916) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 6789077437138304417806) (lf 1482805) (lf 1482805)) (lf 1794139) (lf 17047716080)) (node (node (lf 14698111123) (lf 9298185946023162839116) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 7231862348601457147924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 108807751488355205353373736) (lf 3277145)) (node (node (lf 125906229502117) (lf 936826794463068174) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 7674566195271317061658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175194343) (lf 15436144742))) (node (node (node (lf 1384593) (lf 1116991671688134708) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 15235268670) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107603027) (lf 7010609521500759752752) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 14161191059) (lf 16107044948) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 6493974567954688507918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 794703) (lf 3227925)) (node (node (lf 12684796045) (lf 139646433230926) (lf 12684796045) (lf 12684796045)) (node (lf 1548349) (lf 5903651740395191353366) (lf 1548349) (lf 1548349)) (lf 811083) (lf 3359083)) (node (node (lf 6715398561535624495238) (lf 1022405086409916438) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 114359544709146) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177905) (lf 1035953267681312868))) (node (node (node (lf 11476787339) (lf 1026920777310175286) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 14496522328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973401623) (lf 104465953177656) (lf 5973401623) (lf 5973401623)) (lf 16712016089)) (node (node (lf 5838921751) (lf 136354072559706) (lf 5838921751) (lf 5838921751)) (node (lf 105015777091735) (lf 96766553096206) (lf 105015777091735) (lf 105015777091735)) (lf 811075) (lf 3244337)) (node (node (lf 516129) (lf 1080981565830070358) (lf 516129) (lf 516129)) (node (lf 1135011022429913260) (lf 8560009908611962896406) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1663147) (lf 3424633)) (node (node (lf 11342766245) (lf 1022408385615937568) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 6936804522011184791584) (lf 14027399367) (lf 14027399367)) (lf 2007267) (lf 918828887218683948)))) (node (node (node (node (lf 1597603) (lf 139649654702126) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1022413883576811558) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386380) (lf 6789194542823244169252) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7852564565)) (node (node (lf 95667109314694) (lf 1080966172667134010) (lf 95667109314694) (lf 95667109314694)) (node (lf 3959873587) (lf 7969840193544191967244) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 7969930296323065118788) (lf 66526963769429) (lf 66526963769429)) (lf 1139548161054703804)) (node (node (lf 12416393367) (lf 139654889193596) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297257) (lf 6789077440436839301140) (lf 136901614297257) (lf 136901614297257)) (lf 9076870068535266394310) (lf 3227973)) (node (node (lf 12013854883) (lf 1022431474018287628) (lf 12013854883) (lf 12013854883)) (node (lf 139650796011694) (lf 104463671476246) (lf 139650796011694) (lf 139650796011694)) (lf 16980484269) (lf 1035926879402246196))) (node (node (node (lf 1237127) (lf 12080382004) (lf 1237127) (lf 1237127)) (node (lf 130304812884133) (lf 1022431476971077688) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 96768163708966) (lf 1712209) (lf 1712209)) (lf 8523800631)) (node (node (lf 10805715085) (lf 14630469710) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 7674521152677973508110) (lf 33538661720085) (lf 33538661720085)) (lf 137453652033690) (lf 3383707)) (node (node (lf 120409073868947) (lf 117653516222542) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559987) (lf 6936768486617095995412) (lf 105016045559987) (lf 105016045559987)) (lf 136905372803301) (lf 3539291)) (node (node (lf 8412526040113556504708) (lf 1044959917650018318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 6936768489915630878746) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911023) (lf 17046741118))) (node (node (node (lf 1646761) (lf 102266795671606) (lf 1646761) (lf 1646761)) (node (lf 105015240155307) (lf 1044959921273897028) (lf 105015240155307) (lf 105015240155307)) (node (lf 14430134419) (lf 103365904662576) (lf 14430134419) (lf 14430134419)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 119861129461846) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 7674566188674247294990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 745559) (lf 3326231)) (node (node (lf 103364831690892) (lf 1117010363385823316) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570810925) (lf 7231817313704694988822) (lf 68723570810925) (lf 68723570810925)) (lf 1958125) (lf 3408241)) (node (node (lf 8486322024707295297670) (lf 1022420479572934678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7674584212968361459744) (lf 1646665) (lf 1646665)) (lf 16174948529) (lf 102266124582956))) (node (node (node (lf 7453250302387237781643) (lf 9150620988537844842550) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 6493893502061884063756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 127555697705016) (lf 119311441748119) (lf 119311441748119)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 15435874400) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015642841239) (lf 7010609502809062080526) (lf 105015642841239) (lf 105015642841239)) (lf 1859747) (lf 3473717)) (node (node (lf 4228079631) (lf 1026940568519573594) (lf 4228079631) (lf 4228079631)) (node (lf 69823216705591) (lf 6936768487716607623190) (lf 69823216705591) (lf 69823216705591)) (lf 7584194637) (lf 3219847)) (node (node (lf 11879653541) (lf 1022421579755667488) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 101165807632416) (lf 14564270277) (lf 14564270277)) (lf 2023635) (lf 1035922479140995116)))) (node (node (node (node (lf 303109) (lf 95663954706478) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 1022431475763118118) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 7674674287159932289060) (lf 130306155323533) (lf 130306155323533)) (lf 16712114405)) (node (node (lf 3288473615) (lf 13690896460) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 5534689832924518449166) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297449857048) (lf 114362497499206) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 17114718399)) (node (node (lf 14563877013) (lf 1080976068271784012) (lf 14563877013) (lf 14563877013)) (node (lf 833265998702641304) (lf 6493974571253223391252) (lf 833265998702641304) (lf 833265998702641304)) (lf 62129454243941) (lf 3342663)) (node (node (lf 55528894341157) (lf 1022401787338113038) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 108861718052886) (lf 14161584323) (lf 14161584323)) (lf 7584211047) (lf 688135))) (node (node (node (lf 335889) (lf 136351522422836) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 15235219512) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192781) (lf 8560118003799113007142) (lf 62128917192781) (lf 62128917192781)) (lf 17114800375)) (node (node (lf 14027071633) (lf 16643981390) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 5903651735997144842254) (lf 101716973740181) (lf 101716973740181)) (lf 6510305367) (lf 3260681)) (node (node (lf 10805797005) (lf 1144031961552699470) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 7010609506107596963860) (lf 105015911276699) (lf 105015911276699)) (lf 9150634525732254580904) (lf 3391845)) (node (node (lf 88858040197222780681601030) (lf 1022418280415428628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649892996) (lf 96767358402586) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13577312605488510992464) (lf 125351037140999))) (node (node (node (lf 1812045835) (lf 117659958689846) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 1044959921408114758) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 7674737344151785357360) (lf 48933972369429) (lf 48933972369429)) (lf 13872496543862660726840)) (node (node (lf 10182836929063844724740) (lf 131955757547606) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 6936723447322287325198) (lf 31339772698647) (lf 31339772698647)) (lf 1040471) (lf 3195173)) (node (node (lf 2214813711) (lf 1080989262411497556) (lf 2214813711) (lf 2214813711)) (node (lf 139100906021045) (lf 6125039690877872898070) (lf 139100906021045) (lf 139100906021045)) (lf 1941675) (lf 3359091)) (node (node (lf 3825541159) (lf 15234940950) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 7674593220167616217120) (lf 7047028807) (lf 7047028807)) (lf 974947) (lf 117659287601196))) (node (node (node (lf 9887797121270128132100) (lf 117660227125306) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11216124826914660876304) (lf 5903633720499123699724) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 7969849227131725791292) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 1253401) (lf 17046683744) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 7674701296663068655630) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 107598678076771388835266596) (lf 3211577)) (node (node (lf 188431) (lf 1080990361923141728) (lf 188431) (lf 188431)) (node (lf 4228309039) (lf 6936804516513626652694) (lf 4228309039) (lf 4228309039)) (lf 7315693613) (lf 3441021)) (node (node (lf 15637815465) (lf 1022435873407041568) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 7969849211738563002400) (lf 15638143177) (lf 15638143177)) (lf 1859795) (lf 100067235512366))))))
set_option maxRecDepth 524288 in
private def p20401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c46964d05804a341267ec03b19f9348e1068d22891700dc2454cf98d0633e267bc68519ed33be0f78cee99d701cc6754cd38402334a0e7c039039d074601c81d083a700e40e941d78072075a1e8c03b07a10f5601d83d4879f00ec1e743cd80760f321e9c03b07a532ae01d8caa8d431a043504ca98d0232a20eac03903a906ce01381b289731a0c25c44b78d0612da1a6c685069912d634184b489771a0c25d419b89ee066a1d3c4f5074d025e01a80968a3713cc28d40f7806e03da07cc03701f103f601b80fc81f700dc07d4095806a0252048c0350121024e01a80928117008c04540eb804a03aa07ac03701e9142627885088a1b13c4286451989e6146228bc4f30a2d06c601381b08373009c0dc41b5804e06d20dbc027036d0ee601483b8876f00a41db43bd80520ef21ddc02907750efe01483be868b1a141a243478d0a0d1a1a4c68506910d2e342834a997f19dc65f450b89e2142a287c4f10a1d1a5e33f86969af700d46bd45078b0e141a386c58d0e1934ee3418d3a9a5700e46954cb5805232d26c3c09100de01c42b84d858086037c36686ba9b070f4427a83a30c0936062b58219042e18146bfc45508ae006224fc10d0042127a6bec15b02aa019c0454d7b816a35da6bcc3a1079d35de03880929aeb00d401c82709ae335c401d84849adf0c646b74bd9980e13e45ec4d73841a0d8409f82429ae3190c242848707460f3a6b7c31700b11ade01b8039061118ee5d88b6d02e22b6a2d3c6770d6d144e27685a70c7606f42894d6d8c2215ec345c6770d1514d627985348d1b19dc3464cbb840e32ea29ac5350c82359a383cc8109f231e235bc6b70e0d127e230849e88eb11d43024743855a181237bc2b90e861d7437b470d8046009c140820904811bae375870c9ad72b4415a8aa09ad3076c512493f927e010a6b3c5af0a31141e278861f0a6e141a6aec75d0e850e0e1c188568d7b1da435e80429ab3010c6ac81a099bb1d043b8877e92e3045c02c496984b6074236ac7750da925160908d5c8ec31df43b085ea8faf25143eb83530fa525161aa835710551afe35f8042893f127c07087778e5a1b363bb86cc8d8b1b1466e827e893f0f8c24f493f9ac21aea26ac6d90311134e26984bf0982130c49f44d389aa253c2698970927325a426389448993132426689389acb239c26ac4d511b1358e08c80f48dfb1dc437e47638ee21d8c2f54d618eee1b126afc1231abb02f402c4d5b8e4a11926acc6df0d751afe35f80e10ea61b426abc12500b10cc61028355066135562d982729aa7114c1d183cc9aa30c2418080d1022e03da6a0c683097212dc2b28d409a9f34ec25d857108b611641078d4d841600626a5c0bf031601542234cb786c232da6a4c2ab055234926a3c53b1a2302f40c5471581820162387c7150e1d1d263ae87488aab1554688870c9a1b19f41bb8d0c9a8b19f414b83750659350e22287789a8317dc3504d3f80ae0a3a69ec0b3012534ee2b485ff097534e629d81fd064d34de3428d33069632c415482ab1a5134d62c486b099ff33fc0214d338d0a15bc10b8219195d1c063b487008e0b1ce438247518ea21552693c5b304dd12f6342860305520aac69384bc8ef71a143bd84b69a631a1409a84b9096e15bc3bdc60306991ad635a877a9a5f10ec2e146b78d6e1de43454d018d0a084c1c585b9068a17e435044a98b3212a234dc20d06c212a60448242894b010c68083128917034407e428b894a015425442898516013c1444485891617dc24246358cf218d42d2869a8d23160430986909a5b07d40f785089a5713cc27b81d08e9f1adc3a785549a331a1468c4d29881e349e20680189a4b102c20380189a470d8c2cb823e9a4313d427b80189a3f1e04390c75d0e4134763bd877d0ead346e2cc8ce49a330d9434b4d178cf21a6a68ac5910ae1342e27886230b1e14223c2c4f10b2633923a3cd0b0f091ba637487710e8d344e05c828c9a231d743a84d0f81120912686c29706591cc63988d0b8f0e1de2375c75d0dd5342604b8095001a013407b4d07839e16dc0e94d05819203aa681c311008634063818cff8ea61afa67ec39b079d33ee01381ef031e06d216bc2ef063d0b3616685f305ad33e622984b6819f033c066860499ef0a741a24cf581ea194407b4cad8c9e32b2679c5f90c06120a678c025023a016228ac4f30a2a15c2677c18f036533b601d8cec99d307c40f7823e981333a460483e1182133b61d083cc99d709941a08195043533a61f483e51809339e1f683ef08453396342820d0ae1338e176825b071d3386104859919bf10242b84cdd8eee1bb266dc231051d336627986810c8e181266bc13d02820b5266ac149029a0b52669c3fd0ce217442a046df8eee1b7a667c1ef199d3346090818a999f00e40c781d2999b013425344458f0e1c1a220c44100a21112665c4390806105a664cc79152a104c63e4cb989d618642bf8cb8998f13c42834cc58ca21812661c683081212ea660c3b3003132fe30a858306ae1a2a65ec7890e131df43844cbb852a0cb265cc19f09fd32de10683488647125c186865a86430c8c0298320996b0e6c1f6861f077532ce33d812b066132c625d8603069532be25d845908b60062656c4f30b6e073428d4cab87420f52654c64b0d4114ee0268053051d14e629c80570a75) (ReplayFast.packedGroup 6 0x3a8e74584fc8ddb029413d807b1ac21bb2750ce8b0cad3a7e68b854d0659117e37a87410ec60aec22f865a8e8b193428b473585460d12391cd5d0e69106620c87230e893a761fc83be9d370a4c3614e998d02192c74bc29b0c093a56102832c9d27063c0e74e91881210341dc473b8e761d5a747c52709fa3a2c32c4e8d8a4e13ea745c73b0ed93a260918e87817e062a742c2a101ce0b42741c5f70ce93a0630a83530d1539fe2298cc29bcf164c6f34cf78d0a33da344c6130d11068615a81a09cfb03e473dc0d501a6181273cc211039216dc13740e388c203140714deb8aae1594213442d8a7a37ac2a14425885a15742124e77853e0a9418f4e4f8552085c1a5430f81be0c3c382c7050da51b962c98508837f1b9472781be9ceb157c2b784289ce70b240754e718c4e143a36bc71f0dad39be06e82b508c20b4c42546f38b6a1a8213ec6c10de609f2255c053095539b606084489c2302ec2234307860e11223fdc0531c211fe62ab856508511fce3fc8497092a1fca3fcc7f909221fea735c057009e111a734c0c1088e399e02b828c9ccb0a6c723464f8c9e16dc0e685189cc715742b7823e9cc3165c20fc6250d2d0c1e20d841f0ae10bfe18385f905fd140628083ba9c8702bc7214e5f81ae181272ec0c501c1396e0c981b4800b037c002807a9cb311a425342f985f21812364c6e30d91395e36680e09cab1b8c3694e538b2615c411485089ca301342214e4f84920242726c5d1088d392e03280af0125179e30085f50609177e2ef85e7197b345c65e832c9c9307dc0da4e478c8a0c02722c0bd19a11f5e3eb88410fd60d444454e4380ca022a720c453090d1fa63f48355111138fe361876a9c7b027c04e8be89c7702ac0508ace965f0074010801f165d38e61f38a689c6f047416a4e3594b628842888a709c670bbc07d452f8d821ce42974e3185de045c1924e2f97da31942748c609c5b36643464e2b9afe121a714c18d0341389e11781b29c4b1a141518cc49c4708341a44e218be60d2a707c2a31c1d387e08a80fa9c3b02c404a4e1b82e22b52495c4391255386615183029c2f184c36a4e1585460e241a34e138afa13fa708c04d0519383e1c382130699383606880f6912f08341b083449127225c21c88929c17159c1a64e0985461812703c19f0c3213f2702c4eb0ec5380e1a987669c030a940e84dff85360c541674dfd8c4e18126fdc2090ae137e62dc838b0d4113fe1d584fe9b030d746f24cf7853a360467b4df783ee0a326fac33d0c0937ce3778701062537c63138cc69bdf019400c4ded8b061a226f5c6410a3537a608980f49bcf06bc2844de5853a0d1a388c20506aa3512129c08d0b5a094a367c7110d9e037a6f1c0fd0916034c1a34de18d861de26efc05700a612b26eec56f04850cbe14b832e9bb7046407d4dd983e607526ebc51d0a11375609184ad00a2062a6e9c1210649374602684489b9f0a741684d9586c236526e6c2370ae1372e08a80f49b9306bc2c9850e9b8f16441dd4d37826a34da6e2c4091b59370e09a8cc29b83081414a83329b7f165c6dec36d0d2d36ee10683449b730a743024db78af618443444db580de025a6d9c20d19ed36c620484b49b5f0e7c1db4dad8b32022421447478e8e1a2a6d5c193036136a61a98da49b4f0e6c1e64da58d16350c19747298afa124430b844d0756118c20a87210e51368e2da864707e20ffc28b4da183ea073a6cfc11d063d36763098d868e270eb43898042876b16441da8cc69b3701b40484d998d6a1db26cbc60b0a4219626cac20d0695364e0fe831e84e709cc13a821103a5364610983449b1f01b404b4cb18afa32c236ac5830d151ae607886d50d71363603680929b17118c39587449b0f16043444d51816a0252681c1e91a05353e0ff853c9a1f034407a4d098c1a125c32b427f8d821bcc13f4cdb890a120c22b80f49977114c25a4cb1875613ea657c0b3012925a62908656928b043c68147878926195a3bec6831a9d1dd601a8d868ee31adc6a8476f8d0632ba3b4c68519611d9e33e8cba8ecb00e44b4475d83fa2512198c67d06610b5e08b82d68eb700dc68447538b32343a39fc0b919b513ee27584fa81bf007406f41a3803e068a0d2c01f0349068600f81a0875f00841d743ad80420eb21d8c021076101fe00d807e80f7006c03d407d803601f2078c02f01e1038e00e80e2811f00b404741c1806207020e1c031038506fe01881be81cb007407240e1803a03821e2c03307890f1e01983c6878700cc1e1473b8efa1cfa361c7870d851be63c386f88dc31d4c37046f18ea61bc238bc7690e2d1b3e3b486ce8e571cec39547238e761c8a3a8c75d0ea11d363ae875a8e831dc43b746f58ee21bd2393c7710e4d1c6e3b887408e271c4c38d471f8e261c7a39cc7390e991bce39c86f28dcf1ce437346e38e721b8a372c7750dc917ae3b385ea8ebf1d942f546c38ebe17aa021c6c300851b0636080428d771aec02146b98d72010a6c4c3ab0afa185c20c8079048a067427f432d8cfa0cb219ac67d06690cbe33e832e866719f419946898cee1a22347c6770d1d12c633d84b089fb13ac27e44ff89d613fa6bcc03b1af135de01a8d769ac700dc6b14d3d806a34f26b3c4f31acd1a6e2cc869a9aa700ec6a94cb78d0a32da67ac03719e9341e01c8d069a5b)) (q (ReplayFast.packedGroup 6 0x116416781a91da53dce3458d431a893dc62c68f6f841a08fa7b6c5210a253d9e104858d0ae13d5630c85271ca53afe09a82a3069539262cc8ebf1c92090a3a3c7471a2d380e7408d431c053a5614a83511d2935a62938d689ca70c343198658860f02ec1834d838ada3d5224dc10d09350afe1ec82be80ff076c03f406b823a01aa187c10b061d1e3e2788e528c6f00ec6c145df8c6e1e3a0d7c367035d152e2a585de9e970db47a54f1782163c5a6fec4f11bf93c160ed8f0481c7041c07141a183ca06826cbc62f1b2d3b5e2c88ed69e3702e47b3441f86d6107a15ec1f90579044e0898f1a9d1b15cc7464f6b8b1e3b5a739c11d1ce5399618a8e649c4f07dc7134e3d814238f271dc0ad1c7538ce08b8e328ecb07c43b2473f83fa1cfa749c1ef1d253b361f68ecc8de7191c3794dc98c4e372267ec3ed19f933be0138cee8f1f0ddc3c78d0c9eab036403a813a9d830e2439a4d4d85423d526a4cd251a9204b41a540e1821a03823bec08909e210243be842b0ae204bc09983b31a991e0e38787830d1906be31381af0ea63b04107820b00320a8407382d48a8b15142a48cbc9ed30ffc2564d5783fa355a7b3c1f7045e0a3a37dc7610df60b8a79fc3b71e7e0eea7b2c5950d2d37c60d88df103653d8e0f084f9031a068a7b0c61f0a11023e003808e8e2f02d46c643ad8b1a1762001c0210e2e1af400183ac9ebf02cc6cd46f18aae159c11f46db8de21b6a7aec64309193d6e05a80909eb301d403985709eaf02fc2244f55853e006209bc137003136e63428db89ea736546728f51826204b4690477584b202cc3ba4415880610527a7c4970cb617842314f4d9a3a170a13ac3ef079d09b613a856704d93b562c78ed49e97225c2cb8f498be61a5a7a3c1ab0335371e6e384289e8b02c46c64f4387ee108a72ec1011cb91cbe08b82ef01e9127667f872f09393cbe6b08f2e9cbf161c28440d981b2397a7a0c053009e062a79fc5910a1108a611485709e7b00841f08cfe9caf0fc402c472d8b76110236bc66b0cca39ea123c0b5012508f611e855f048d03c607886d7078d126e24d8e570e593cee1fc83ba9e7306c476781b49e6f0fcc1e64dfd853637f279ac39b07da0eda799c3f7094d3cc6053841300f93cbe02f807c9e5b080402c4f299e522b9a795c1231e5302c40c54f27816e062a792c1f3063d3c8e05880929e4339ec07b42fd85ee0bf43024f1f823203da78ec3f107993c6e06480f69e330bc417386048e0b064c15640e58e0a0392165c04d00a212b215fc03307321c4a15ec2bd036901ae07582bf05961812034c06900d615c2763c1ef1d8d1afe00e86be9cc3007408683e70d7d38a608c8e0c8d930fec224436986d23982131c39f0779096612c82630ae101fe03f86c91c513c5e06382b501bd3c5637381c29e27005c00983bb00aa03aa3bbc051009e0eec24cc01703690386070877709313c460688d62999b014466641a583b606340d24f0f888e110c2c5842a9b4f0fb46d34f0d99d21d9418181d29e1723d428f88f69dc701b46904e379dd23b8c47f4a31862a3bd2504c0370072179a1c1c383111a0dd4436438386fa0e0a4dfce37141228c415b89be9e1302744d84f078b7a27f24ddc9bb021a27fa6dec5970bde36f26b4c52512b9295e159810b01bd25862928900926b13cc52b8961075624d428f893294af149c29089310756258a529ca5314ae0f845344d599ab235a450a4f05856e38a277cc5d30a71271e0888109138d02be0578ef89e07009c01182449e0313c427b8e489c6f38dc4e082b1137938de15982b514150c961908e37064935660f381e11409294e1f483e514a5265e0c68d5892af028c0558996800b1af435d86c70d9a00124aac95512ad3bfe0598efd84be0a3277dc2c91de93be60328090942f285c51781dd1449285e0f581e1142d270e4e1847113710c9e027804d064d259653285bd1459258627884f312ce249e4b0851f12c9249649389250a42248a486c51f12193bde4188839075620b277ac4f109ee3b7a779cef312f6149c4bf4ef38a4214944be49f989f227e2778c033005e276213fc0a904fd255627884f312aa14844a94eef8bea17fc27984f5079e1222776c5f50c0213cc27b81d303a20e341814eeb94023ba653284e914d9154e2a984b09dcf13c427b81fb03693b9627884f507751b0639c86c09dbb0b7c4e74a35804a3b723e5ca1513960ad452147c7941213e451a47c389e213cc3e187c70a3e1f2a771c5f50bfe120c26f4ee18176110a49dc1d10609137e26f84e112753b7e0fc81b49dbb032c0338d209db70ff42ea8ed98182111a76bc36d1dab188c34b4ed3826604bc00c4de78c4e379a768ccfb1d8e3b3e2c98cc69d9b0e6c1dd4ecb9cf603d2240c47f09021812764ce7b01f933d60f981d285f333d417c80f49a0b044c6824ec7831e06c261ac25118693b1615482170689368628d8da10a2d3b0e28781fb198d206621f843d10313b062c883b30a1d3afe2cc82449d1b182c7464ebd817203042134ebb8cce19b43024eb98162366a75bc409097112f630184bc9d6b0e246544eb383f206e2758c76b0cb53abe08a80f69d5b1e043a685be9d57013407a44bd8976103c25e4ea988a6120a26ac6bd09a938263228e089d4f164c1214ea58a4e195a704c6851c111e3e387878f1a2d) (q (ReplayFast.packedGroup 6 0xde4822828b11b2124c45c808d1602363c3ad809517962e54058815d17fd411645c84d911ce410e6c48565197541060b68af69c2f16b4201874e86630d541988e16a07f0e24441503d8ace090a81dc58d048140e63018d75081a12ea7c0cf7f1f0212d2270c4e1117140de099840f097519e633c85298ca61ab2187c529061d40d60f6830ea06716341214dfd8ace12a233ccdfd071219e24bdc52712f537f6306902b0cf20dc41c6888311fa203c6fe8767106d37f647e8dfd20632364817c4dd117137f61c6880f040e19f432586810c1a114c6fe88f50af640c43c088b90b5a40ba818cd8720362292817c4eb0ea2100465d502d86aa385a815d02911cd1d9e1a98766a053136445c50278ca61aca33cc6530cf13f761bc8e029eeb04d46ca4d75854a3f72386c36704120a043868d751ee93c0e2b7840d081e3c0c00c45098c46142280fc6490c0939c680f856919750cc66a18330805300a473842c18582181269acd350d41409609a8cc0a047114c25d5021826a0d2c2b784baa03f1a0c22986510c4a3a5a7e9c6970aba32ea74fc5b91b1137ee22f870a9b1319243504d358b621aca33cc6b30b6232a227fc5f90d41106669a869684071c846ae84eb0afa080c6c440798afa0eac2c4867f0b660a046fd82090802398c121819d00f2106427f45eb8cf217aa4a7c1351d6d1c3e385894e8bd7152c2f587630e1e253e3c58e9e8c6b18d47e987888a9715442a547838f06138426d89408f0725e426c894e8ecf1e0c3b34f678b663d9a80ec487090a11541e74d81826a360280dc4091975399e0288e6699c31a042dc8ce0a03312d42fb86a0a02f0a741ae8fd4a02b2c0c5cb81651801404e1409011841212a27a9c367053a08347a98753035235226ebc19d0c46375a807c12303153f661b28ec1841a3b0274dce9b0ed53f561c58d909d3718cc74d4fa18b6a145a3c3c6311c7e1e1a6fdc5971b7a37ea32bc3f7077d178624b860d1fb2149c8078d5d0bc21dcc32b450f889e3f52014c029004e143a738cfa11ce1120e3248482a01f18341d58d8b1fb140360c78240a017162c804c4090851401e08e80ea81e703cc22b80daa00b06ec6b34ffb89261e1c231cffb08c5400e2d9839685430a842b4860485430a7c15050019a9a1812322c6450c420c5433a4fff8e7214aa1d7c4f9075d1dc630f87709d0717c47414ffd875610527fdc51d0752331a7fcc6410a2d3fde20187509feb15bc120468d88be1dfc346445f8c660a4c22f4db98c4e36e27f9c1351eed3fc61b08d369fdf063c1824fed831e07427f5c35d1a6d3fa63248ea88a17164c2854a3d852628f27f3c591198d3f96292862f0cb1382e15183891c163ad2761c3891d8518e627686389f0b0a947c24743802a005c3a14fe3887610526ffc40f081a353400c81a9059d1d7e3108dfe80d7199c035472b88c61cac3af4a3d947a117a7f0c4530c093f7e00b83b30ee13f7615380188f0f18343c34f998c1a3e627e9c60d1fa53f6e2d0873a9fb30eac7464fd787761092747c595083d1e1e31887868def15e40cf85271d1e13f42f186f69d6315cc29385be8e7710ec2df454f8b42149c2b983ab08763a3439d85be89631c2c258854f0ec529065208eb09fab1ccc20246398c721d8a7e9c4ed0c5e383a7bdc29f1ef53f462da86470a31080e10187508e6f032c07547338cfa1ccc39b87630e1e154419a445f8c1a117a7e7c3f7076d37260d78dc89f8b2b740bf8b6e9ef7082c7bd4fab8aba15bc1224dc989e2164c6e48fab1f893f3610881c903353f2e013802304793f262dc838d19513f0e2da85189ce339c47e185089f8f05b45744fc59b92379c7e1c3f9076d24be2bb8573125d3f0600a813a9f7f036409d4cdf8b16337a7dec64d1acd3eee5d3817516c116162c287509f7307f41434fb782860b2411e4ad996d605fc56c4fb595a605fc5b2472f81a21cba7d9cadb02fe2db27d8cfaf16c605fc5684faf82d205b45574be788c22f9a6d9cba902ea2d8a550cb1502fe2a8253fca7502fe29fa1adc35b1b6534be2d08d2e9f5b0e2c1098348998312dc25c86030ade0d2a210c6271981107620e84210ae1101622784049d1f15cc7474405880a12c27d5c39d0ae13ea61ce83bc8e470fdc1dd44fb8c2e15cc293844f0756101427d8723096117062d185c09f4f190428c4fa582b602e46be4fa395f62fec0b28b8e998316446638cc10a113e860d680189f3f06b40cd4f9d873a0eda7cdc5090a1a0fb41cd8591076d3e6631884930cb53e5e28e819d0a113e5608f80ea879700ec1e580189ef33de425a4a41948228f43614c7198ea2cf42308c709f270304147477b8ef615bc25c4f9184de34f413b4f8f99e6358c2464d2d9a5a0742761c7350ace32a251cca390eda383e33d844f0ec133060d68cc08ee3143c76181b082730a8c7078453027211643b881c700313e366328b3908c231727c5c74f0ea93e2608b80f69f0f363c04b806f06953e1610881c7033532b63278cad07e6354c67684ba9a5315ec30884fc8543180c1508d2909753dd67c1820b053e06a40cd838d04b607147318f75096a17c41924f839efe3b4c25b84b908b63e0620780188397072c0cd4f7f88b2103425a4f7d881202242cc842a9ef706a40cd4f798bfe15c27bbc29d1b293dd67ba860309693dd625c84b50be2) (ReplayFast.packedGroup 6 0xb641b6836b10861d1c3f6454588a640dc2d88d8906520e3c1048281012609c2289c5771a5d0c8e2d0843d1d61068e74581a281c30a041d6407986ee18cc03c8d170b52134445c40798646182c2ee860700f231643c680e10cfa3d9476a87e5114e081428988ba86470c8c62c862501c21a64329841886470ddc3c4870900f218cc3c583230e82023424b865b061a133441744518fce3a5441e43238fba3a54418407998b20da462c859701c201e4303869680f301e4257865305b20c843c587410dfa1e241bb86990c660a5c33e83290a8a0c8c2d386351c1e0c3472984eb14660b8c7cc851d11b624041c881bb0b6d0c8e3a086fd06ee18cc14b867d1062232c191830d1ca613ac6cb82e30a3a1d8c46681bb08a23ef4462454598b2038476a40798f161d043198079118e20d4186865b092e239a191c83111963d54467407998b2165c07086970be2152c2f68ed50b5631643c587410f1a03841bb86990c66194c14b86b10cf601e4191873280f320b441c80790a8a1ff233dc7410dfa18cc41888cb061a394c6cb82e30a3a401446645eb87360ee22efc43d0b85144e2d485128b5710246e28f7d07ea0eec1cf84b48b4b16047fb454589d615f42a2454b880212d22a2c67d0b56081c3a845098c1e394a27ec67d040a15e43a8446b8c163a9215dc43d087e24720d1c60b0afa13f2070c34f01c211ac2a281a30a1221020d1c34f06ee0a5c319870f0e821bf437a8b010a960c343078e5305760ae417282e303c2068c3698e5c834706340d14545869e11ac070867a8a130d9c3f5446b8c6618242a240e186d61424070860f08d51426070860f069e08142ef85a906d620ba235c36d0fa5070626188b681c31a6432980e10d61068e37386e30382365c0d140e1869e0ddc14b86330e1e1bf4235830d05c606ec3a08e530cb6038424a86f50572067428e854b0b1214242d2836d0ca61fd43f98d971f7a1fda2d2c205033e177c4a985a51f7a2572235c36b0a9620c2070c34f0c660ddc14b85eb0e1e1d0437e86f50a960c3472982bb0cb60b9406283eb08d603822a5c54b18b31a64294467b840a177c2d488c08a970dac1a7854b06da0d3c3e982050bbe16a441745a7906a20e42278e048a8b0a5c1bb85450d16169c33d4b95841209c22dbc64d0b6e146251ec0cb1f291cae27583ab0e5527961068ea68e8b193424345558aaa0234431450f8c1a2e5222fc20d050d0236287874506ca143c3a2835d0c1a23f451e88a51b0e1dfc37e808d0a1e194c33b874506760d3c31983710aaa20dc190830d0526117c172817513c928f6287808d0ca61ab434f86b30e8a0cec19c86852056337c20485ff09751d1681587338a1e1e9c3d28d368a8f161c014c6270051143e2a388830cfa02341b885550ca628f43a288e7089e151c39986a511f2220c14b867d0c6602341b8860d0256143c4528ed51d1e23d441b84eb1d363d523a2c5470e661a9447c808d110619f41b885550ca61d1451ec34f06da0dac3f188370e8f0c842a88e948e8b316476a88a511ea153c45c454791fa194c3598883052e02341b884fb0fc61d141a783670a8e20da2a8ca3d0e15151e186867d0aa215242a38dfb1a891d1604687330d3e220c14b808d06e213ec3f1858d0e661a043d387a50aaa18341c782090502404c11f88a5033a16046c385510f0220dc6ae8dc91c2623d2399c08d0aaa0e4a33dc5450e8d169e3bc854d088a34322a9c5b70e89002e0058cbc89630a5c33d812b0e6612c42a9432d8b4e0cb2678c3550b4e1c421afc60d07560d7a2a8c6770c1a0c341a98e811ee61dfc2a8845e8efb37f43be4a3d8c660c3451e4cbd808e03aa637c1fd19e131b62758de11b6d31662048f650c5b17c425a454b861a0ddc14b862d0cfa1c3c2a5845e94730fbc22146fb89da14943c346e9840e385a2a9c553066913ee1028355205a350c196435f8a4e3a84746408d997a02341af84db86ca40921afc8e706be136c47f435f811a32f42aa86530d4a0d7c14588d909261bec43183650dd213ea37dc8d90926194c145855510c618cc3068291053a20dc190830d14723e62374cfd506fe203a27dc8630ca613ec14e86e889f723e47ea8897101e1f8c144827918b10d7e47c835f011a1554431837f101e084c47c8cbd06ca1bec1a4858f0b2a049c47a84fb11491bee1b2837f101e3d247ea435f8aaa218c65e87a50f4e1924046835f106e0a4c18686530642113c33d86330c1a28cc70786fb0eda06ec7298fe50a3a3f0c47b45858cfa0814289c4030b09023665e8653011a1ac42c488830aaa218c47f83770a251ba641b8321061a31b2289ccbd0aaa218c329841f106e0c8412ac30d18dd0236441855510c60dd437988f709da0a5c33e8cbd0d4a23e42cf85250f0e236474f88b9101e081c04681bd0a261ba412a4cbd8a5240c43298bff8c9234d2399c375052e04ac399435f8c4a0d7c67b47878c1a11343c34bcb99de0c125cac44d1ff52c061bd85ab040e32f24d7c4531c491d6e306844d09261b0c6ad473d8ca61ac22aac4e10aa919e62f88db08b5b111439e455591fe40c43ad838d101e40fc103867d06e219e481488e708a639c465d86a51b6233e441b8401117223e44528441024e363c14a85ad011a10ec2bb8335135e15523adc6791f921d6c4418365204a40aa3adc80f0ca6)))) (q (q (ReplayFast.packedGroup 6 0x9943c385ed10fe37e440542658bd20a643d0876b0aaa1df43bf87410f021c84171857b02521e1c31086250bde17b423385450b7237e474f86b30e4e18cc03c88871a12147443d8d670b1209942c188788e4f17a43d0876b0aaa1df43c087210af604a42f8860790b616246d888588a8b17a43d0876b0aaa1df43c087210af617c42a288010b1236c43c645458f421dac03c875b1005119e09484670f421dac2aa84c50f421dac43080791101119e3c390170f421dac2aa830f899e131440e42998c4a20543c381290f421dac3129017111601e443541db8062076a094c76b0f4215543d184cf0f661e1c1c6838906e2131416c88b70bd21dac3d0877d0efe1d043938497055e181c2f8880710f6081c14c81291b6222741d585451e9e0c3c23347b3899e1e223d1c7870c4a18842f68d348f43232426788b28e7713ac37487550b421cea374c67d0dd10b8e31782e28f17064410d45458f1615123c6c76b0a920e062aa889e86f70dec1c088568f1733746ce473b8a4e1cea3c4c62511811e1e31086250d591df62bd86888ee7315c57d824d18851dae31088fb099e1daa3b6c05100aa062a383c7071849196e2b983ab0cb636723b5c621117d1cc63fd8d108cb7347c7f14627825610122f4c6210c4e24143b586271195178e2d9858288cb0fcc0fd8542866b15d43444299892e1dfc3bc87270e82111419a85e90bc60a642328d09206a196a202c4050e6236723b5c5550c4e1d8626788ba8eb717cc2f8835d20411d1e1fd8ed88e7b23bc29388e88e4b257c4b3852112c51c366b489268d8310e420187288a5b1b04296470987e20f4237dcf591f7d1be605e828e8da70ff479646c3832a0c1235fc63f0d41076e0ed89968d1b03ec07a86431cf51a1e05c828e8cf7138c6344397872e225a306cd2919ba36da2f2c0c50d7d16ae6858ec70a3116a61b58ed4875f0f941d745a78b223f7a2c1c68319bd153e2788db88a97185c70945458c2e32c2287c575125d072e15281ca896315fc70342bd83260af2249c30b1cdd068e29081a31b2d11ae2bf85211c0e3a2c6cb445182121afa227c6f50e820ae46eb865c86bf17dc25a425587f6110a0ddc6471f4103762c18cf0811b01546e8407980f2037422681bb011a20ca03cc07901ba1794306867d061a0d4c34641d79d263e6a046c0dd089a113c0dd88d700f21a1c225860d0ca602343598db11142361c2c087810e4222843d187a1206e3e0c7bf80130a8e236c2c488b480f301e404684970ca606ec14580dd089a0b641908833061a31d20d7c19503ad01e604684970376037422680790c66238c3528e8f06d6237c4508ed506be236a06ec2030376194c1458a6b011a183406e82030d8618cc33e829718da06ec3b1877f1b0e37b426588db0f421e8c41988a1035e1f7a06ec5550376037426588e281bb01e435282030376194c12a808d05161acc06e8a6b0c1a18cc14b867d0ec21db4287846a81bb18cc14b867d0c4a0dac747860d1daa107c1b48a6b0aae1d843c3875b0eda147436980dd1f32240c18586fb059a0b44258890084ab080c0dd860d0c66194c14b867d11be238c2d388db0c46163c046828b14d6118a101c4970aa901e603c81bb04061134472420384aa06ec30680790c660a5c33e88e51162124c2d582030a96245a101c2030b0e01e40dd88e5092618343618d8708a2210a12ac5a900f206ec101854f052e15142c584110c1a18cc33e891718da1b0c48488430cf6189c81682550efd16a603c81bb11c9153e24988e48a8b1834319865305b23a3c47283211086124c2d4450f8c46163c231c4970c1a1d8423144b199de17e428c44518efe189c12ac7270e82143a101c0790cfa0a5c319860d122606ec4728493089a169c48486530a961aaa0ddc4b105b2095410182970376023430684970d8616c46c4832908a20e3a27dcd79197511462d88d8906e213ec2d88d890ca60b94386855085cb133c3ed42e38e4a36da101c1bb0d0e409a0ddc54f0962095432484530c1a18cc329829705b2080c2d886a51b1202344208371092e0c3432d876d0ed61c2437c8e9505c60b943f581bb01da121c24683f1095a01342a242038ca6153c359808d0ca60b6419084b104aa114c6d89043197633e41b8855d0802110409382030a92114421f8c73061a1546267882e88a3194c16c83210cfa1f9c41e845106a215422a4c4cf1139080e24b865305b20c8430682970cfa3dac1b6846b0ee61db43a68709066a15242a6873d040620e4481830d057631ca39ec8ab113a229c293872a8a9f12c412a854f04aa1a940468733899e23022a7c64908a61a0c39987b30f6a24446d88f83115e13dc14f86051182189c2a789068e6718941b58fd28b130eac20a45299f961a0c3be425584aa14a22a5c54b1da9095639e858900f2194c19482d9083e0e4c421832106ea09522a5c3750a951c962908724882b10e420a454b869e152a395c5a1087a16fa392cd991a1112c6258808d0e1f133c45b46fd8d021924302848d19e6046476546d38c1a1cac29388aa88d718cc32d830d107a11ac41c46c38c660c341a98e2d0cb512c6227860d0c6612c233dc7b70f7224244588843035e1fb2258c375096118d60f586ec88c71b0c3b6872508c634222d5c9090e5622c22d4c30d1481169e2758e3f08d5152e03c86530cfa) (q (ReplayFast.packedGroup 6 0x37c4e241bf807e026417081be834b13dc24e809d09e625640d287651356070c12e8161133d070e4d581671339069604e8959034a30ac4d683c1093a17544db84f709e2389c4d184f9008200fc04c89a50a22070c13b852b0e96175c36f8953043a3d8a13bc1fd09ee13c471385610ad618042f786530bae1cfc4a9828d064a36f413b838d0d55070e4d989b70bea13c427985ef0cea26a432a8980834b02744ac8c2b135a0f0424e85d5136e13dc2788e27134613e4011809909e60fec0d2899d12be269428887cf1aae179c4d482df10e906961fd83c1013a256461589ad073212742ea89b709ee13c471389a309f2008c04c80370232355c02c89a903e2269428881a50e320ebc2088ee0834b0634020803f0dce1b8c39c81c3034a0c34295495f8072278c6ab85e692b70f041d4895f0a22241a4acc0651a7a12724a5c25f012117561fe85d4893b12747258a048fe707640f581ed03ce1fcc513458989e213cc2c4494989e213dc0ec81e3036a284a49cc09104be29321e0ca5510ae0f023f9c56b09e2156427b8a0712723bd23e4cf2f0d751f0e50e82f31de114f627884f30a7a14fa3dac1eb03c607a450a8efb148514f6485853c8db700dc64143c194aa13c427a8f3b0781148e0c486db04f50f0652a89670781127605480a3131d0f0668487f3126629544fc895b12d23ba43da83c1136e29c450a8a2f005a044400f81e309a90f062b085590f6a176452a89f912b61fcc684893312d23ba427884f319621f0c77283ed1292252c4bf897d0f92148c4ac83c119d226b21e0c431078212744d9495994b229841e0849c929724cc4a58a61141e044400f8958929716f44d384311451252627884f3128e252428f894a8f6b29544fc8cf11a123ba4772805107da0a3c3da88fb0d4e38dc6844a1d806600c450e4cf399e6297268fc7b3119127e602b8ee492b715a427884f709ea06cc6d683bc92b3079c26a493381563c223f9c7f314a924c64ad852112b124b6278892d13f2229a496c4f109e624c449985271259345e2eb86b28fe71fcc7724d099a1228022e9c4f109e6174a678c5691b5a33c2686ccfd09191fce72587f29a1329543b68ee499ef13343c145e5820217922eac4f109e617546a742f385e6258a679ca6d08e2277a678c4f109ea0ef2264c4c91ac933be08a8e0c84bb00dc068825c99d310cc21a8a5899bf17d42ff803700761222662ccb111f532f601a8dee9967175c7364cb189e213cc7794c83819234822c4c5d10a71009601a802487a313cc27a83d084bb13dc27a80230b1101ee0f8825d1a55017e02f80a500f531b602e807a98b309041b74c5783fa03042eb828e988709246c740df856e037a506c5690ab208c45064c2b89e613d413a4b0182463442528c0c10bae111a520c115031528ce30085ef10820b447804a1b817a046c0c54a11818a3612506c4231c85174e0ff85d30a79281604e80a9134d07d60fa87b693f3148428f890e93b327640ae815f1339278e27984f703e2074a4cbc99713e527664e781711341009601284f709ea01b40658018939b017c37649bd93a6278428889d8932f3b744f7491380aa015c18f47ed8fda244a4b2c96513f525a64b483eb07d229824b4ce3914e1259e1fa8ee492cb27bc2888a0292c713cc27b8cf492bf294427c8a0c92bb284423089bc92a707f47c948e58ad61804472486d911a0dcc43645ad896216b474a420184021eda40ec4f109ee207249cc1b3058a090a497c9cd133e05944f1492787fe14fa48ec051009e14fa488ca2d142608844cc490b8bea17bc2e8867491e713144794907940a13e450d48e59ea20d2a2f3c5f50c0213cc27b83030eca179a466c9f913d922ee00f81e509a9020e2b48559010521ae27b84f510d51276088849c90d73b4c69d485787ee3b923f6c81704f21fb2420c4f109ee08b440ec1f7036520064b28a728fef280c78389f08feb284c27c8a548fe715a4278855909ea0fd421483bc8fd7034477147e785660ad461547d387f6111a3dbc3fd0a7d1ed62aa88c88f67155447d47a3901a09e43f047a19aea33123c6c64908a61e1a3c4c62f12d11e1e01b803b09191df62fc8f8e8ed71944152860483af187c29981d68eb722f426788f88dd703246f446cb8076395a1e2cc83168a1184645408f80861af438f86cb011e0f12171c1a905c50d8e2cb8363041a388434b43d187de0f42196c2950c2a0cb2312c1290d0615a42079000854304a434184530c920a84811402988b2116c2ae802884a7081c12986eb1965020e041842a8a7f13cc278853e88330dac20c46218aea1a2a303c1fb036517a657b8bf902ca2e1a2c4c067003115ee3418fe088cf134c49c42e3835a0b8a014c40f081200a2232c4650a350b8e677851b08ca14620ebc6470b6a06ec0eb851882531dac3d08555099604a2132c07910f504a623382e30f0e15ec73f8265049204a431086250bda34d409a838e8af7119c2f4876b0f421e242aa860700f21df43c087210af61e343ad858910f5119e233876b0f421c3c2aa460788ce17a43b587a10aaa1e243be87810e4215ec09485f10c0e21823c4c7890ed61e8426785548e4f33a40ea45458a4e148448542e385c61d6c46b84678f421dac262855485c704a43d0876b05330b8c43f426582521e843b5826505320b8e03c885e8533) (ReplayFast.packedGroup 6 0x1702060c0c11db60ed422345a78cca261a10cc5910d0a15c468d82190b4e00624c5c1f9063d261e0678f9485af045c16b449389263d42472c49311c921ae249886a8543124c150462589261892365c4930d951e8624987a0930b124c6ba498389263e024c0c493207125fe2498ff092fb124c7f5497589263d4a4b9c4931bfd0f2e24983ca8843124c2104139892604e24b8c4931f4925a62498dc892cf124c7c14965892635224afc4931a9925762498d3692b7124c76944bd892612f24acc4931c55255e2498d7e92ab124c6be494b892635ba3aec4930eb924e62498d32926b124c6924933892634823b7c4930edd0066249801880b3124c02c4907952631842098c5c92031a9c1c948cd83ba07a461d48958446087c544488798a631442188ae680870f6402148778b62400a43ac681203d1df62ff85f70bfa17c476441d18b7216d40e8471589260fec38a432782420c9a196c3530659094e1bc82528afb180c3be41db803e076a1c2c57d1ff904de039813680830e14020453d87fa14f2439c69919ed1dae27b876a854f04a466b40f3854e03ca438c1291b9d21be0948e84904f04a474c42cf82520b3a16ac12905a90b4609482d08c5304a431445298b2214a237bc60f0ded1fae0948cd48b4b19dc2d247678c2a1d9a3e7c55d1e051f361b38fb68f971a0c7bc46c78ad2360a15fc021057d17ae49a83c0800f15dc7f1400389260ffc0ff8d5e8003104c00186c700fa000400385ea8603134426788c281ab0c2418080d51f111f2630e8d188f8f187434b47b986ca3b523cdc79b0f711e9e1d58c988f4b05ac0be8b688f3b301c584816517351e6e3ce84cd0f4d1d96588816517411d2e01d803708a63d7239dc047008a062a09bc493042e04da17bc2f70c0906360688eab1b35030e0c680c285a704a41694327864e062a39cc0b119a11c7e215842907ea02d4223405f8446017a369c4930da51c7600d87c88e2713e4230884a8dcf0f8401080ab021e1aea181c2ff1c020c0a371c3fb196501fe112807e8dc3093c1268c448dbf2bbc572824b160502162cc820f010a090216bc2ef05ae38c4094868c8dbb10fc21d88948db7165c368c23d048606440da46b98b0e14dc7b0461b892600dc4b845eb8042104c1f087128bcf155c2b382448bcb10d462f45738aea3f721b9c57506e6380a295c16b02fa2d8224ec5730e75124e3d284cf0f3500fe01f8b07085e2c121e3c3ab078d1226354828e878f32fc66e8cb8878700bc2f242b98c22361a149c30d05260ae21d7c02f0d710e6621f8eac86fb15d4347432b975a386c5b3432597ae304427c8c0484ef2f6460a41a58c9239020d0c3cf091903c614a861b0b0236a2077c65102520a6c2bd40438732010c38f8e590785037e1f685ea8187068472a8f168133205c020c37d100500fe21a84331929002600489de807b28b404f89b480130024013803d0292280201ec009004e00f409f8a00807b17fc30080db001200f40b889e8807b26d4011c02309ee13d465e40099332029451680df0186046c1e889990136009c04c83c1075213c427985d501de002416c89e319a2273c4d089ff140627bc4b289fb05c211c44fb897304be23346cd88411df60542004c0ef1332026c0138099001201ec66889a0801303bc06f85d50186046c1e88027007a010401f80990782069466889ff13de25944fd839908e20f1c078871d00123c520d2c0ef004e026466889ce81df037c2ea80c302360f4401385e713c603bc0d285f50bde19d419289f2834b179c4f185f50baa17bc33a811b07a215640d282771a2e052c34b432589e627fc50189650caa21da0d2c81d1b7a17d42ea85ef0cea345a077c5e713c6265c0778d10823717d42ff81a5091103be2f389e30baa015408d8eef14660f4413b80ef0782180427885ef13ba27844dc89d113aa070c24940ef8bde17d433a8325065603bc51282df148503be077895486570f04278895d08c2080c4e589c309f225d2192ca3b05be288213bc3c10bde17d433a84f109e60cac4ae83251c6a09dc538432b8c0217bc16984f109e621bc438882712b61f2a192c3c108c2080c4e1887281bf030c4cc80a50136029c0138099078218042f789fd13b626c45158a6100f6287c6688a370bce0b7c0c5811b138a28cc1698461141e0ad441340c381be2664053802713fa048c061427789f221d206fc09907820ea42b480de83870f041d484f9120e1f1c16f89d0837f15a42ac842a834b0fbc77740c38132062a013c0a3013a030c4ab8983004e261438b815d130d037e1fd8f0e804f028c061849d12ae17544cd809d130601ec4c68c2b132a144401380350fd6037a013c3c109e213cc01381bf0f99037e06180a3093a02744c1807b131a255c2ea899b18562654288856b0c0213cc4c381a513220d2c443832b01be264a0dfc4f91315069606180a3093a02744c1807b131a255c2ea899b1856265428883c109e213cc420898b09f2240206fc25f1aa1030e24e80ab01320f041d481a51266283401a806500f6291450f80c301be279c4a581611499037e27b84f11c4e283c1e083a90ad2156451a89c51e0a0874211808a818702ac0d283c109ee12742788e27141e24cc03d8a1f031a00d401180651a42030c1d48a0d007a026436e86e10da2037c4ed81bf1271037e52280230db6))) (q (ReplayFast.packedGroup 6 0xe8c3a14ad7905e10f441b4893979205e457f481397be30444498c0b0a22204a1efc3e507be3252047cae3154230444498bf318162b5c598809f17be007408583df0a22023a565cacb16762d0415a8c2696eb054c1188154946f28dc5924b3195ae10d46054acb96760acc1588b30948b05bc0b68afe90e721cc0c18d6b159528de5f982b517ad283e73d82f71ac50aee15d88f4915f22bc21f88fc86e70dcc3f8483b89e626fc5578a0f148a28dc41d8a688c4318543104b3b983e2cec15b8c6895c700cc018802d15c52c8e78081f7045a36ac3024b21801e2c8a55ac22d051126ce4d9863a94fb0074010801b14f92a1e79c8e5b1569222e4458a8683cb2fcc0f28bd6947700cc51d410182022c540828b2096a32d440b0815d16f12d465dc816716a12586019802f17392436486896112092c6e0b68b1095bb05bc56e4a9995322c6a553ca9b154d2a66081810f16ea16f45c24a8d95322a323fbc5bb09e614e43fb4b9b80da09a404b488b8152222a543c88b015a02945434b99805e00b455d4a7b803a007c00d8a7a97232f940c08b60970700447e04b7389ce329a5b5c33f0c092d7e05a87d296bb3f4466c82f5832e0bd41564b5782c605a45ae4b2b975e2b260ba8b689367276c4d98ac9161f16f45494a8985be2f821b9ca890876216c460882f06e621ea56ec169173123c621688f095132014457885910f20dcc41649dd95ba2dbc0be8c0287b70f6c58742e1951207940f68c3085bb0b741708bda82bf27740af4b23802604ea538ca7115ad2c6e081810f17052c66325830281b7036c499474389ea1d0a486c52712192b260b68ac8962f05cc5d54a9382c62a4a585cb610b7a2dba584cbed0b7a3052583cf3d0b7a05b45854a8f805e2a3a562cac502ca2d5a582c985060902ae05583e909a92a4e0b48b5892f700bc549432b815225ea139c6f30b723f24139415f8656057c55f817d169d2a865508b2485b70b6c5af409f813e25ea572c16316a1148e0548522956f19243798d0c944304245104aab956e16f455e442d82da10b204fc0ad013d2a6e0f581e303d22aac6114a99953616f454c4aa795562a9a55ac4f70c092abe41b843f10592aae0ec8ed103b92a9e0f281ed18392a8e10f87e495432c7c2de8b2a81cb0acc0724a9f856220e241dc2b11076147c41c4a9782620062549c03300622dca547c031005a2aaa544cc2103ce31da542c43718120fa41ed8da7181924fe016893e95032bcc0b38aae94f302c4520492192422ee40be8b5094ef031c730492182ee05c45bc452b8a5610b60b48aac80e70e3c039813a81bf0fe406f842c8a4b16ec490852511f50406085810902022d8a02ec16502d601745c049dd82be27740b58167154d222e44580a301562a3a445ca85014e2fa2050c88b159e026c542409d813a29dc05380a114e929de543809b15ad027605180ab013a29e2538c17f16d1295e550816d02d22a7a510c10f02062c5a410c511104126ce4ed89b292f738f471d8aec8a4b14944bd49219242149c15d4a059442281454f48f1959e05fc5b0452b8a5605945bc488b8146027453b425391822054445825311e1156e2ad856d0851206e0f4810b1035289e0848a2681cb042c0728312932f295c40fc43f087622e240dcdf304f51fc62dd8819103e206a04fc09f15ad0dee1bd87f10fb10dee2dd827906f6265a530c66f0d6529662cd865c94af22bc30688a694ab0dac3594a4d8d0203dc34e8e7a945300e45144a3b805a2ad2517c09f014a29d2515c6730d6528a64af8019031e0b52513c10d02022daa088c10302222c6a510c16502d62c6250fc4f70ab218046f882d2941b08843f24a078fc609e440740f981a203e2502c167154527fe05d844880e701cc138481786ee205a4fdc59313f3187c66349f782463cca4f7c6810ac6156c33f86ad0d5e19bc2ec46e782520b0c30241dd8dce27bc0f581dd187d27be3738c3303c23132373c1df03da07a461c405d805a2a045c88b99172601740f68f311ac21b9a4f3c4810ef922ee08788ba93c704643654921921e10fc21e892093bb2d545d681651585200e1bf880282bf057c0bb816102e62aa20afc32b02be057455942f788ee0bda4edc1630c7500061f080009347081c4d146d3824202fc36942c182520b024e8cfc90d6127160c881b0800b007400249c387fa393224dce7b1d5d11c623880c5093526e609184a693672b045d3816516a1208e00788229137065c0e940ed81da18ec0ae8165158d224e56b8bdf049a2fa23f8c43f0fe1224613c8be890470034156481f904610ec40f47f188761fc2447c22509f21f9236ec6dd1126226a36ec6dd112210f4447497984422a5a389c2b70e25190632085330b55134e26884de88cf134c233487397e22f5415a8b22838321cc0e044c980ae014c25344678992119c4bc452f89f20f94297426784ce35ec2b849b1853e06ca4d5c40d0c4926a6026831e934f0a6c18a82d2934b100c7c549a38b461d3a2a5c3ab1b16152a484c5071211268616281b0933f082c7a3499d84961bb21cfc39f0775266e0fe81f904791ffe0628a5686f710ec403437786f61ffc1bb8802932f22ac13c8804932b00e40c78966932713c430f86049323164c7b0498f823e3cca4c6c4c5205107be0f78fec8cbb01a404545c18c163a8c32e43b584f2) (q (ReplayFast.packedGroup 6 0x1f4c16186610c77215c16642c381f20a2c3378bd5199a16ec264828f0fa60b0c553440b884a00442058dc68c5f1174145866b05161afc2b085650aae16ec66687d30ff2108c72589f7146e057a22ec0f9199a16ec264828f05161a8c33586650cde1f4c21686810c5e1a7c553808b0022003c0068fcf12ce11744008a590a1a06c4160900f02a918be07c8ccd0b761324147828b0cd619bc3e986bf0ac22f540a98e43146e26ca30cc36f159620bc41984c7106d17965e3817915f915066bb84ba8a5716f44784515999e226c169450f97c605a45bb44ab8bca2bb2253cadd13b90fc62958b90859b15642b4842284a30b444d882cc8457094461b40f98456022407c43df8b7a148a06dc6010bfe036a1d1c95f05a10cf65b78175176503e607c828a8587392c4d9409f8c6218bc46e408f83ba3ec40808aa1013e023c5428fb5003a0acc1ef40f9845616ec33786a3199a132436480f9023e263c0a186cb13f606ec0a48e4b067a032420d42b7966e0adc1598c1681f316ec66684c90cde0fc47e886f304b606ec4f18da3137216d4364866b0ce608ac07c86811c963c7400a83a107460b0c66c8b5d067e26ca1f8c66f0d0208ac33584a70d3e12ac4fd8515027e1a8c2dd8ccd0d92132433980f91c96143c7d88fb31f46148c1f8819d05620b34557452382d22e82253c22b0a2a04fc2dd8ccd0d921324351866f01f21afc2dc8e4b07a6344c378819d03a2129c4fd83f11636204a253c4c90d7e03e42dd822b0b72344c37881d11c96145409f8ccd0d9219cc3378653043a0fdc2538119149a0cac7d78a050a563e8c15986e11035145607c8bd502a9143e08c80f70cc2004c4378f39107512ae32b82ff0f1d10b60258047094d0cf607b841a85870b441668601045108ae07c868105161994335822b023e263c253804b07f60b0c2cc84270ad23eac20584070b4e033c0d48018858716ec07c8ccd09920a2c19e86bf0456047c36584a707f60f5c33781bb131e27ec351867305860a3477e825b1f922b8c6ed818b013a3ec47d9876507e2139c45d441b8c76276c5ab8a93158a0aec27c83f0858716ec07c8ccd09920a2c19e86bf0456047c36584a707f60f5c33781bb131e27ec351866b0cca19cc329868116f208f400d86610b4e067415782c303520c4466781dd12f6062c4458a4d153233fc3818b8507e30aec4cb8f0b0a3e22a21efcaa1161600bc508425b84b60a3219ec5b9051a200a115cccd01f2403c0ad40f98b7603e4279822b067a33341ef80890d910f7e1188800845719bc11543db82c627aa19ec0f90bea215c2b485ff09e215642f786810b7633342648367150e1f4c2138a7314ca1fd415d40ab815613540b683da864b00bc51d43119f9224ea17fc3f71f390a4614f82d284f73f345ce42779c96057a00dc02100362a32115c3ff09561502076c0ed16b506265ab8b0f15c903e61158147051608ac335866501f237e40c482378b721a042cc8ce10df50626145866501f208ac6668d8d028216ec3e985b90d420dc4335868101b23f246b18df9041209240a2812709921a8c339866f069e26444fd823704f608cc2b886fb0a2a12cc1e983670c0a0a4413b87650a1e16ec36e8aaf03120aea13bc32504ee0aea13dc28b0cde27ec6668d8d0b761f4c1b88141024e1a8c33586650ce60d3c10e868106ce2a6c526827b07e22bfa13dca7d013a040417f896116f609ec29186ef16e60f7c35e42ff8a1e16ec36e8aaf05760a540c4c6191b4a22ba07cc0f90b763334145822b0cd619943e987f9199a1a8419d85bb0fa637143638dac81f333342dd86c909920a2c1468681045605140a0866b0cca19cc337865301f21a7c19d86611b3626444fd838f05b20d9c11b8a9b149a06241f883cd04e73dfc5c1418994fa04044458fb1085a0c4438187010db22e640c48945160e0f7c5b94237846e089c58484b30df503e666685bb0d921324145828d0d0208ac0a281410cd61994339866f0d7e1bcc2ab856707a6090417f89fb1612180c0e88e4701f2363413940f9823203e2139c5bb051a1afc2b3855704820744351836706c209cc56e842d0b7a2912139c1dd0de609cc04742ff81b20fdc32b84a71b5e379c0d58d2d0232181417f833d0e0908ee6d181bb1fa20f3400b81ce84570a2c3358bd7045616e434f8a37015e05340af422b851619ac51b8bd704561a0411d85711c963334145814d0cde08c42dd89b308361b220e8c18f03a12b960b48ae497ab33348074aa7999a2f5254dcaa71536305c0f38c4c97af3334145866b0d020d9c2d38bd5a01e054a584c2c1150d29365848c0e93230fdc32b83b713220e741134a3782322932429c5570ace15841608240864b0c946058a3716d211cc4294bb986761afa5cec1cb071d1b8637086de90cf147c43344bf959620dc41984bf10692dee576817f16f5129608784a4915310fc45442458ab215ac1224b85862631ca5bcc5590ad6090a526c68101ee376c3258e7a944315746ee48038aae40f228acda30a290406510810087a70fc41e94227844e3732330c119149914563408fd1037633b428a465f8b3210a22edc65f0bb619821bac37510052d062dc8270966f306462382b5166d2c661c48e1890b3216421f886286e72d74379427384e61afc58c87f906e508a611c8228967715747fa4aff879a) (ReplayFast.packedGroup 6 0x128c2a7864304561abc1b788010c8202840a080d9149a04ec03688f107be0172115c6a303d31e0c0e0c1c111e503e6251854f00fa02641b688010b761abc4f785150c8603e423b86d705f21a347e482f703d205046c78a4d051e29120f4c4d5094e08ac3f8841c81f30264251854f00fa02840a080f91499077614783ba81f301f41478522814313540e84099a03603e403e855b0ff218ec25185bb0a2a1abc04c80a11d6a1a32050c0a10946153c0a08f2b00fa074204cc0f90b761abc28a84a30a9e02840c5804500fa10942ad84a1081618ec321809906de19041ce859108423d8422b82c0813316ec28a84a30a9e02840a08f2b00fa156c250840b0c76197c203809903a3129c182817902ea2aaa07cc4a301420504795807d084a39d42ad84a108161fe431d86430d4618742ca836b06da0d942a78429080e3cfc04c8ec701f23e442618304814301f42ad84a108161fe431d85bb0142054c080c6430a2a1abc06c8bb90275028603e86430c3a165421483650d8e054a03ec4a10b76384403e40998946198203ec5bb00fa215c042c1bf088101f62dd84410b76026435784a31d0e054c28a8643203601f41b0833b0a0a11dc6fc8b5f07e21e8c2628a0680fb128c74381530b76145432180990d5e1a0406c901b027601b4050805b0822153c21b86531cd602141b782af0c8204047d888f103d20c4c37f8d61047601f40b48a82810b054c2dd85150d5e1a0406c813b00da0d3c1b385bb0d5e054c11b8599043a1a0406c813b0df6016c042859d03a21a7c0ee82530aea170c3ab86b50c421a2c309883083bb0774332818302de29d44ce8acc8ccb2c0c0b68c008c3340540c1816f03022aa204cc4a30b7614542a7869506d60db41b2844109463a1c0a985bb0c321992020c09900820de444646658c8612842dd86c716422e0c2158f3f1cd606c2330c0370d1a11dc3d046418d02128c3468477104d18be7e38be48c33406c22045ad8cfe047c25686430536115642b81be873b1c8c7668455091903e625084251cea1fe4214839d0e463cfc3208ec7079e09c407c848c8a9f19bc7b4452b8a320f3a28bc1970a311456349866b0d6514163428df481f303e41c844c38b76281c3f684c30f4513567958152894f129c5e744bf974e2ecc2de8bae894f2efc2de8bd088bb042459e425184a206e221ac43502c605a45ad4435976205d45b6442d816a366a20dc41b193d0cf6486805d80ba3f12054cb570679028605480a0883b05e4588441b886a2c421fbcae51f750ac61588b3687af257c16a43d3938a14142b843bb99221e94588437b842218ba181c5670aae0904429870485870c0c21f82c2856f013c18f42b1856e2cd41588b2c8683276449740a9815228ba195c599048508be117850a864b1f8c1ab883686232e2c57c817117890c165778b7d02e22efa181c82d114e21e42d687d8858723d441b87e30b5a220a14dc61d06d6261a13bc27702a503b64ed80ec851f207c44e843d114908ae37086df0456316a11dca7f145e01f207cc603060902ae5fe8b6902e62eba047cbe502e62e9a033c82b1062209403c883e80bb05b40b48abc8037017408984c9085a333402e811f00b20f5c4c7828b0ce619bc2dd87d301f20a3c033813d0286006c6c6888b1f6223c40f4808f0a562e940178105149a139c26a408f8a4629c2033c4c9199a0174145866f0b761f4c07c828f00ce392c0a489b280cf019c2648ccd00ba047c4c7828b0ce619bc2dd87d301f20a3c047818b012a3f241348425031236cc7dd8b2b161616f45448858811f1324666805d023e0a2c33785bb0fa603e4147818b1365019e264842d199a017408f80591b46263c145866b0d46199433785bb0fa61a842ab85650b72331c21180950316106a02ec28b0cd61a8c33986650cde16ec66687d301f21324147842d0d020b0c02e808f0d3e403c714829b1c96051c0338a4d047609cc78e83031dda33ac06c841d027628a44ca8a9b165e186419280aa860709cc5828073871e01cc138821112cd08ee34080f9199a16ec264828f0fa60a2c33786650ce60b0c02e808f0d3e403c714829b1c96051c526866b085a21c458c895d0716124c1a0823b03aa10741e981dd12f63f9c0dc8b2f097e02ae195810109ce02aa14dcccd0586023c807805d051619ac35186650cde16ec3e980f9085a1a0414d815a80e70e3c13880730ad6036214dc33b06de1094139885707ee0eec06c840b0841023e02e828b0cca16ec66687d3099210b435085570aca023c08c8f4300b1023e07c85bb199a1f4c161805d05161994350829b0de60f4c2dc86730cde1324147830303aa36341bd8147011e0c4458d437b999a0a2c33286a10b761f4c3fc805c8623129c2de83f0853715942ab813f13ee109a02ec2c31c5203e466685bb09920a3c14586730d460b0c02e837b201e1a7c33586650cde10b46c6868102b60cec139836f1e3a3f3c50f851701b20a6c7e4851500e609c4108895a85370e3c22e89a7053606b4188405d81f23334161837b1c5201721bdc0670115017666682c305161afc07c866f0ce6155c2dc8bd51b1a16ec3e984c9051e1994340854f149a0fc402e837b1621153e1fb86571f9e36bc7b0899304e6153c6d5462f871e086c15286c288bb0d741c789a705362f2a161c62f08ba0a2c33585bb199a))))) (q (q (q (ReplayFast.packedGroup 6 0xa66462829911c101e643088c700f223ba2c5c2791015160608b8e7c8afb32142378b88839b0734732456d8c261854418455b88de11b45cf45278a4e12c22a2c51d033a397a22fc21308bd14ee31e82970ec50aa650388f8842f085c154819a89ab1354627418189422eb40c08b4e8a5f04245138b268a570a3c295441d82521074764452b917a10e44554523811a3a1a28bc90d1206151448742b79226023415b8448836307e40d8447b80aa013422341ff83fe19d2055c47b01550986130851596062e5c0b88bcc84c309845638173157514165a48c730566322224bc505092e124442a45059092125442743b5876a234a26fc5ef0bea19d226ac707184a283454a405f84461b1402f44c38aba15942ec44bf817e334204dc58b0135102e2058c9287b70f6c35744a790060eb2251c55f0ace1762250c17502f62d9a24cc6670cda045c790447b88f605840ae8b9288f72f240b38b5880d701ac0668eba88ef009c0128a35136a31b44cc445587fa27fa02bc3bf077a015c24c43699daa0da436d4225844a30a44bc8c54889f31942728bec8847165480440c181821102031c6690cc61812030c06300c21d4220ec1291d2d089620e8a91044a306a20ec223043e2a2a205cb1302d6304a0e2c2110389101e47a88c9075622921f8ca0109ca29b21efc7dd0fca0eac3ec43bb8776231424b88e087b71f1c35843bb892a124446843b58fba0d5443e439d83561ae21c3c30109be23fa1c2cc8b17f613a46444381870213942738ca28703304c2718c0e86fb0154728436b8b8a0daa1bcc1e70a5d0dde105801886d7173405d865c8537322c2728bfa850b23f44418353106d09ce2e2827284430ad411087d485070f041d48089037d09ce2e6857084c305dc0be8b5a84bf0ffc1fd85d884b7096c0b381651605096e5cb816b157507160e2827084b30f041f283d914bd08ce1bc876683cb216c186882e832f1ef43e283ab0f7504064678903075622aa03ac283050a0162036c06d0d4e01d400288f880eb01b4351810100da1a9c03a410180da1a9c00280a1898a23b2036c06d119201b426888d480db01b435480a101f3138447f40a189a207a4036834f122e184c80d88b11186160421c868b0f021c841c284150752242204dc7f90bb101b6002830111f1001600282610ad215641e083a908460a3c532404398ee04145d240058b7601b4002836d0d2a19fc1448043016635dc12c40438b7601b4002836d0a763444021407386ee10a2021c099000a09842dd806d06da026c351879b0ce614ec2a7867f0c860a6c30e84a106d60d9423b847b0dae028459186051a16065c07c814704e601cc7e7828f14f6027458d81e5008503e607c810110e62b5a080c4e70f0503e64498a4502f62eba050c47d141d0016080806d160216ec05086810a2a28ac3598a61094600142dc8fc90d7e1a3412f8098800b16ec28a868100da2c041308ab5051232bc10e823106ce1b9404c85a70cae096c00280f910e62aba080d01b046616ec35785b906fa16ec35984a10d5e1a041308147081604021bec06d0b7608cc35785b90d661afc12f8b0106f908ce130806d0b761fec73382891a2212b41198dad04620d9c1b086430ada159420384250e46187c37d898716e90df62dd86af0b72192428a86a104b603b204dc53b059634fc256400585c231cc5888a9d185a329c64c8b49005a026c1f2810b056a00121bbc4071fad09862dd874700d9095e12b82610ae1026604c8fb286e715d47a6837c860b05e456a413b924204ea17cc38111f50bde1bb886d102d010e5928bf318162cc4602810b0066010a17ac2af036d0b0e81b8980810b0f041d48e1101090b065d0817d162101ce0a38b831fad01b603680730b761ac42fa85610d4201cc2ff84f10bea16ec0368a550d660db41b282cb09e614e41b887870582051c22a87d3121a0b0c53442c18596403c1e083a90b760b041fd8449095a020c08c811f01b50b0627985bb09e214e43fb890d07b501ce03685bb05821a0c2298a550d62192465d878d20860b2c2b28cf912ce35dc28a812f026a1dac43a82f500e50b060368d1f05431314387425b8c921a0450740a7897e16f45644001814e000206ac60301a907c60f8825a84a715e41da41118aea1caa084c109022108ee0fc89a0846f1e34150422b8b1e113a09cc3870271028e051871c83bb04a44b941d18b3225d20d0c56f12c9065e2298683096a259c7bf85650ed6065c295857c82772ba45568173158103e60b6816f160502660b4816d157501b633985bb00da052c09d86af01f227bc28a84a30a9e05144008098827701b407c89ef0c860a6c2ff84f309ea12841b58d05034103e62dd844100da053c036814b0b7614540a284a10b5a115435786810133169c320843480fb058c0b68ac680db01b40a3807d0946153c036814d149a058c253406d8b7601b404c807588a6190c7bf874b096a189425b80750ad21a0c25184a10a9e145435780d90a0a1e841b984fb0df902862dd86ae8133026430e806d08a61a0c32184a30942153c351879b096a3dfc2b2856900ea18943d0860501b214142be82ad0a2e35e204cccf900db01f44f785bb0a2a128c2a780990c8601b41b286af100237e40508141067614146c7847703b9028640084d51c161a340e8406d81f201f44f785bb0a2a) (ReplayFast.packedGroup 6 0x841d4860109e213dc024811f01460b3c71381f7103a1c5410e8a5302ae00945008a73147e26d423b809d021e07b449f40a3805a008c02480a3147a055a051c0490286038a041c08303da078450c40839486077c512404980460214022802d0ad618042ac8a3305a6012437187c711ca1d4c3eb8a48809302140228a33005a26fc30080230cde0f041d485f50ad6156427984f714a60b340aa897102b6097410e8f0d1426042c511800903b501160168601008a021405182d1059e0f041d484f109ee0a0c04180e70366012449940a3808a13c427b80a3004600b4337807a81470a0c0db40858ce6008a03dc56b0ab208fc1e083a909e229245168a7314261fd4551405b8782008402d4045804619cc337865307820084278807b010a0abc5008a2d14e628fc01387b507ca0112042cd051f2a032c31d407b805a008c33983c10c0213c41688ef7149228fc15989c880b728042528a3e806315642b085d9078213c40184045894a1e7c3d483ab0f3100ce1e084f107bd00b61e083a900b6011402d84f309ea008c0368709006600b4420814f0ce619bc3718259028a0f045008a65147e0b844cc89e9021e104c051405b89e613d4011806d0e1200cc01688410ca60f0401086730cde3334264805b1402284c0858a73004e0de42dd80050d5d016e6de8488808b053c0df4033808a13cc27a802300da1c2432983c10042280452e8a2d004e00cc1ec8673147e043c68182d91bb6277c0ae816513d21c5c4da4045808a0f041d48a530cca13cc27a802300da1c24329802109e213dc5008a5d145a2004539803303d619cc51f810f19fe0de413f87031426087417a8312808b19bc011403190020402011c02309be14f4203402d805a01ec50e40238ac215ac27984f70062047477d805b004605140128737062a33d40a18d0f048a046c04280c718ae09c412d8045071d021602d84f319a5008e0118157025600c2011c031029e15ac300834b00b602140118a490ab21f1c3eb40858ad6053c77d8559047e175c0f3407f91061f8c1aa88fc80b700c477d811d07820ea427884f309ee13d4042814501961cdc157831519ea0b347758143032e006402d8a65142626645248a23082601fa042c031010a055c095c2c701c7341431d40c7848a0f04278864c810b00c477d83c10ad6180427886711dd634ec0a7834b13d2284c53984f912ee04ac44c40319402031c20386630062056c3318407018e009c33883c100420ea42fa85ff0bf613c427984f70bde097408d83d10f860d0404281f9150e28c471382af19ea285c0714085880e02140fe85d70d0e079e1418440810b101c06386630062097408d83d1068219c40f380450ab21f1c33d4045826a2394233804b0d4e0212018c3c1075215842b4856b0ab2051c21580311b7a1aa43518953008a1f24435846702361cbc179826f0082293a018c671028e07fc013803083ff0f041d485f50bfe17ec27885ef03f20b14543403189260f041d485690ab210ac33880310a5e175c22040318782008427984f7055e0c7418a8cf51a1e356408d803107a20d04071c6bb0d9a0f0453689c901c6277a063c155080e07fc0638a0083ff17d42f785d703fe054a063c67109ee054c11d802707820ea42788a6d139227a45168a7307c6118406384490fea1efc22844079dd60f041d482cd09e2101a345c3c10752156427b81f91be1199601389fd015a27c2297c56b0ab23bd462c44938cca124a1a0c52f0781008e18a80e700461bac1a041e780120f041d48a4b1382282c4eb83c503ce0f0a33dc60105aa15ac2ac823f0fad00b6019802d1359181e27884f71dce0d9c303449386ba124c0248047063d19962fa860109260cec35b4663938e26ea273ca6509ce2802326c9ed13ea26244478a028a7b242c735853c8c7728044f4815d13bd00c6018802f13a508ee11a823a8893285c0f581e312c628c450a404580960114224455591f61554498461d8f561ec429087ae8a7f14443e041058096012429f4103820627cc08289ce8207040c08789d485230844143426584ca22fa10dc78b0522086a0dac803047a28843c281b4811f2d440478b6088bf1a1422f85cf0ae1059e30e8167162e2d92312cbf105be2f7215ec5f31d9e0af20b3c16702c22d4a30ecbf9170e05745e1452f87b20f8c52d448595ee05c65c38171178508862098220800b001400d447999ce0f3a22ec9c51a2a06e2125c24b0c3906560ca900c8217042c087845c82172fdc0858b28849f23ec31d88368497092c12744759882313c1268af687d71214243864d079d042608483ea8867121401d89588463328c5a48461193107fe118873f03fe1a1a217c47908e9106e20d842f08662c321f5ca270a5e041c58a43e187c20fac65283e5192d0f861f383e08b872b2c27186250b850fa6219842f15d50f861f083e919390fae1f183eb193507c678d81f1033519861d98dea8c8300bc0168ab085b70b6c5b1424f849e2b7a310cdbd0c4118f60f98d068c770c34431452b8a560a3c47c41e583ca22fa312cb43056a30a21f9c4851ae2121c1f98e828c4308342cb8803144215c230ecc3515cd013e02789a88c2b166436845c38cf631aa2decc7509c631ca2d6c3ef1ead16762ce8919087e24f22cec43d125516463d188ec88db11b42398b8c8b1f20d4430830d11dd)) (q (ReplayFast.packedGroup 6 0xd840d08089041a39243c287530d3607dc2cc8397055602f42e48dac817b06843fd828d01d602f475e815107662a5a10fc0c31ac50866321810a841f15dc7ed420182ae055405786eb01d907fe107837683eb135c26e894283df39940f7875e807336bc4c9402b807200aa03cc0791101079e1ae887081e7135c26c89368193006421980c901e5078e236857c8047008c40141399aa209ac09c4001800211720f0c00108bd077e000842e83b700042c041d980020bf20e9c0010931070e00086e6837f000420e41b38002178a031c00100c5065e00082728313000475d406b800201aa0c0c00106d505ae000825682d300041e9415d800208a20a7c001044d052e00089e682730004133412b8002126a092c00105ad047e000865c823700042d3411580020862087c00110e903be00080ee821b00043ba410b800215ea082c0010d19040e00089ae81cf00047ac40e38002338206dc0010b0503660008f6680d3000403440d580020362067c0010dad032e0008f18818f000424040c3800239ea053c001060d0296000882681470004704409d8002033a042c00119c9020e000857080f70004302406d84ca216a006c0fd01f60034026809280bf0004340869d16d500460088017081a1dba02dc01d04f901660b58b8080972bcc57082df156501262c385d8808f2b640b681691571011605480ed1dfe0fdc0c480a6803f007c612403d8b161f7a015c02b030205a45aa403b9a3a3f6a01cc16f030100ce019817b02de060c55f403380660c145d6403382c605b456140318c060b0a005c5f7001500ae0b184a0804f17dc06a40238ac60c0a010c60f0455007e00f83788017116c09c400987ba11c2001c6170a95000600180010096011c25680390003000400480210246000c2b08559095a344412f40098012000c5398cc50042048c1e083a909e212b41fd82cd14ca01b42f5843f08722542004c0210246000c7b4400180420f041d48001059a06fc0a4813f029a00c40044001804215642f7800114e6002c0a5813d02921a5c4f480230b76286c4cc8a49145a1fcc015400b800229cc1e08a6d07c62724024846100b6002c4cc841314ca175c51687f3014a0f0c4ef80330041002e536804914e600842b08559027e053401385d900f6002c04080db00670454743400194da00841e08001029604f40a489e9133200ec5328413006500ee524800309e613c429c85bb0baa1edc51681d90057029402f40018a3a29b400183c109e2156427989c908c2043401589990b123be45328a2d08260004491894903c6107c3068928805700840a680450056334401040338006138c17c40318006175410087b703ea07ec019400994e60f041d481bf059a104453680210ad2156427984f513920124230810d08f229742eb8009007a01947914027804205340188a4880432804010800309e213cc30e80030042041401b803513c205944db40219402009c01d800309e213cc14582cb1bbe11a40418a730aaa008402c83fb09cd00861e0808314e60f9401084f309ee03fc08f81250232272451f89df018a07b41d782d905be074c51140838006249a004c3c100120afc2eb81eb145900ee00184f309e200ec1f88554807729cc0018589080d00e666f8003020a00ec01c803709e629cc5118a5d19e614fa036c0031259016e00184f109e62492024c00309e613c429c83c114da29cc4e48461001100b64e882888057000c48e400b8c0213c427b800b036d008e00186b28013000c27884f30e1a0022005c68b05a1002600184f109e61c92001c0090e76002400180bf005a002c0168009000602fc1fd83c1075215a401181491e1d008e016866f004600ac004860105a2012403d4033949228b451f8a23142627244f4821f018500b60048003017e00ac4e184de8057000c25f800880070024015802d0006286c5194003801200cc0158003005a008c30082cf07820ea42788a49147e29cc50987f5153d00ae019866f005501261e083a90bea17fc2fd84f10bde3d0454340338046002401684df006600942e9403387820ea4166855909be00242b58a49145a01140a489990486088c0194045947e0f0430084f105a2272477387e71ded00b600481211a2200b2018c3c10c0213c427b8e2702921fac5098713139100b6338802b87820ea416680308047008c0368bd50011008e00483c1075217d42b485590bde008c015867503fe0534215844114e61fd42eb856b09e2156412089110fc900ae0048023017e0ff4369890b088d008e004814b004600ac00483c107520b3442084f1029a29b45398a65133227243fa841308c2248a015c0230ba60024012c0551a21008e004814b004a17d42f7867503fe002401181410ad6156412085610bb217d42f78675078229b45168a65100227a44e4899912220294224879108c229da012c0090296009433886010c0e0b4a012c67100123b9c0a580230ad6156412083c107520b345168a3f142629944cc82211391008e0a680088017175c3e94009810a002c15780230cde009401c80830076096401580370012194c02d400b805a011404280230cde009401c8083007609641e08021005600dc00481030d761b340058a09007600e401b860109e213cc51982d3137e1e4c3ca8797038626f45218a4b0ffe272a012c0230cde0214022802d0782) (q (ReplayFast.packedGroup 6 0xaac021808100321a6c1518dcb0be617e40a48603016e403c24386751d3a0e9c74e80b7201e33042d680a101be0a3c118403780ae03947bb820d06960a8c075804304720aac34d80731b9617cc2fc8149016e03cc02a80530246396c01b86530cea14dc2818455039900de1a582a30d661ab468f80371aee110c20d81e50b7903ce793804280af0394106834b0546010c11c8e4f0556020400c80570d0a0e840ae88770d3e0f6a075c1211315039609f804280c7018c63880df81e6231a031c1e509b2163a02bc043027e388a021c003041a40cc0f886ae801314e428b8b4d008632345d28c77056603141ac40038006200c34e8368800707c410690330d66200c760823d1a023a4c00186711f4e19b434289e5041a0cac819836901d606244cd81250ce6194c1a58009047a3b04001899b02b60b246cf4009826a1a146688523027a014480e863704c6002414780a08007200c329820d047a279419590331d820da4075834b1a023a4c34280031f4e146c33781fb01be018c0a580571d72148c09e81590a5632245a48c73119a08c4072415995de05fc5be405793ca200c106823d1a023b04749836901d60d2c0018fa70d0a018c28d814b00ad000e401820d047a2794760836901d60d2c00188710dd621c4680813d00af363c04c40039006194c106823d13ca0cac8198ec106d203ac1a58d01033a1a140ac812d027a3ae42918f41036a005c02b800307e60f540e6c52b0011000e291848f17aa19ac0ef810f0836112c45e81cd1166000c44e41cd908e0aec28240a1814207320acc803047a27941b480eb041a0d2c6808ec102b61bac39b804d1b360262075c33f05560a7472d805301d605621b4c4ff1b75047e08f8240806f1a0401b43598d9e0d62004cca304622e8464f800916910d8e5a28c8b171e321c1e2800886a7146c79b8518868319f429d42e18d060b8219ec67d13450c8e01e88de8527183c149425b8c161e2212cc3f90a01030e34080c283e31a14310414b8bfa052a0e8c25b0ed100960e88024837308f426a40b9817207c20b4c1690371045612c8114829717c40a5411b8cd6046a189c12d068e0aac6e5430d81ea03ec22b80d3021d0c1e0a982c702ad0c160ec838e840f081c376403b8aee00ec6ce428187562282104c281041240ea181c4af03d1094e293871b0eb2094a17ec3611ee10be60b68afa809314dc02442238446220a170c453206e00d20fbc883098e21ea080c129083101ce2cb841f00e5023612e815080e704042dd8073004a0b843518d1f011a191c2da8f6b1e960e2c17c8d2319f611947e8408d85c20db43518d1f00e63f6401281010b76165c33f8f6b1e960d8c1c582f90c4235cc05781f71a1e3c44046838083ef16ec0fb42f99cce1fec7368d11095a0e020fbc539067901ce17081010d46347c7b581f710fa221444482fd0bc221e417c807283ef0db47b586a31a3e04042dd830305fa231c46588d1106207dc459889f064612743ac88090e823f247aa885c85fb0db47b586a302020bf4182830706da04042dd88b703ee2272183c6a3099e347a182cf6b0d46347c08085e10ec10bf668f85bb120a23bc0fb828f088222fc45687a70d823cd432b8fe911c10be625782091ed60db43518d1f05fa022480882f91c910c0e35184c51a3d0bf645184c111390be6590815714360562039c1010b7601ca170c1010b760b82080c10111f21aa468f410182020bd6352830085e731cc63a84e917ed0b7e14a846280e73b5c044859705be399c734807282030db40808e8f098a07dc476410185c21a8c4878dbf0c46110446781010a56080c64c865719450b861b6859707b50b7e044836d09520da47358e7485bb34e41938bea84e7082413942db85160e02114c09d200d00d601a822883ef00d40fb4025806a00920ffc03503fd032601a80c8802300d400842d9806a31ba03ac03500e900c601a803085af00d41d142d3806a0f5a08ac035022904de01a813685a300d44d54029806a00a2167c0350a8d0b3601a8984858700d43e742bf806a260a146c03512fd0a0e01a897c83a300d40e841dd806a077213fc0350841002e01a800a84e700d44b44271806a259a135c03512b5099e01a84bc84cb00d44ab425f806a252a12ec0350eb9096e01a893884b300d449a4019806a006212bc25705ba189212bc2db16cd011e1dd8046806f16c40414035806a00dc39d8098848b16842ef424388a61a0c32189928483055c51e815a847714c47e8422b98c6138c63342298252257c03d42279066217c18688e0843f087c14242218b62036a10fc733043e0d4c1104223899e21ea110c87b099e0a1210fc551050907de6e28f7d07ea02247358ed90a5218520fac1551e4e05620e6c1f512dd030e6e58e1f0c92030a0d5c21f08fa376a0d0c38d039904b60688dca823b04744c540bd928e13744b5402586c202f410687530356166434d812d004a1a6c044836102b6175c6a540258112056c0128072825b0d8434d820d0ea606ac04480c101d63c4c02a8a51084902f605e80c1855604b46ca40bd81120d841068e4903421e143a9869b03ee166434280c1196e36540b582a3017a16c411040c181120d841068e4903421e143a9869b03ee1664342813104460064809816b0766364421385f30181088e0968131017a00642e486608443) (ReplayFast.packedGroup 6 0xe4070808a80732404017801f0b66021448986a70d0619cc01c8d930b9e012408b808309660e1c3a28d70807316cc73c826f03e6226c01c40499226013c16c808c80731a9c333866d02160e1a017c001010a007c0d985b3043e244c35386830cce19c415681890072116407985070032020c76f85cf0726355403283830371007e0008085043e244c03486a70b761a0c333866d0ce619c4329839105ee31f46408c7f07ce02d462780ad03d6016c1568189021611640ed8b87005e041c04880db075a01241dc81b1003e31e2048c5bb0b5e18f46a98c4118f614443d6852c80b7320463e8913009e005c007805b017616bc0488dd9079e2bdc620815918f610c441040bb81b6012404583b91d6606e202dc00f1902313c0f58c7d015a31fc1f38913009e16ec10e858d075a08fc0d385af012203ac08e8ccf0c3619040848b3f02b2016a05ac0010d4e0e4410f867305ee31fc0348c7d010a244c02786830ca6364c2e385cf05b209747dc811701062cfc5fc8b8705860314274839d1d22127c63c4085809e01a433884a303fa02d4042820b052102d600080690ce2128c6c981171226097410f86a70d06199c33680d5016a0e440b340b58ade157c0b58166810b07f40278683055a062422c81ff00320854143406981be02d402785cd0d06171414e808304a61a9c33682190332033405d8069048e034c04283431cfe0602069c383055a0e4c57b80d701a605c2066c0cd088502ee25f804f0176110a066c00108a6370c10f40bb8332114c6e182ad019a035c0a840b58002094c2eb86a70d06199c33686730ce20c5c12f80bb016a037c10c8ea908a6040c17482e7043e14d41368cfd0082141c54381b8853b094c353866d081210342078443009e0b340b2c165070d094e35386730cce0fbc75483868457055c725803282f708ac0b7817b175508ae5fc81631785083e00086ac81e70e9422d80f28407000447e41fb800224520f4c2a51fdd07062e385cf01cd06fe34080ed00661df434e81be828b00041da41018002238a077c2fb01e901e617781170209000603c88b31192000426088c680f301e43d98001054101ce63084e318c90086077885a8003000418080f900031a8c08086a51a3e04040a280010a561104039883f105a20c441e820300021784010883880e701cc080c001020220dc41784cd038105160008e8f0aa220da039c41f0aba12d422985f70972157c2ab8271053e004c74784411efe16a41de80730d46347c14582db1e821db475782a71e8a04fc37c8543079a26541718b41028a241c5bd82390456149448f41c18002210a0a2c32309960aa208fc44d0c2e0d0205bcbff0d59000600080798d4601e418084e0813f07044734079860223fa000c00111f6133c45f40018ca6000468f402d835607ec78f40219daa001465140018042061400082530b760c0432982af0cfe0a8480d844100e632ec1c0855d0aca0014165811e80430c0400082530b76194c1578021098a133c0f28fc9005a3d0403986f91baa22dc039901b1fd2069440387db11663cd468282791f1900b618082af0ca600040108253099e07947e485bb0542406c220852b100e01cc01688910fb5008626282af0602094c0008653004201cc2dd88c703d2080c3dc8ed500f200147e487a3013d0086039901b04e2008400980051f2a0b2c6ea8954804316ec80d81a519f2008482184410e5e10fc639409f85ba2fd46a38c488043406c7f481a519f2410c79a8d05113e1cbc63840018002094c18084cb0042235c26088b4804301cc3ef865307760abc26d887f05320a541a8864b0dee236c05b87410042176c04f851d0b6a16aa05bc20506a20a543858e9502f60cca000c0b70002194c0a28f6506ca083a0a2c2af0c460512107c2530602006c05b8653077629bc53585950002083c26288d7118e2204318844d05bd083e3298001055e051626281e8816f194c1dd82530602006c2dd84cb114210fc05b400189b601cc12983010036194c2dd820f077619e47b28eb70812165403982af0cfe05040a281471696108c38f82b51cd6102c617869f0001083e00d85bb051e11045338ca314c6125432a88a110fe1f7c45a820f0aee08142d089a480b301645b18ad102fa2fc2129c2f5099e22f20f4c2bb03d223a447782530b1e218431982bf033e15fc2e08203118d094e47488ef0d4a0a7447682bf04a6203215fc73d0d4a23b214ec57f11ce1a9414e88ed09621c6c3ac872b116d0a7628e852105390aee03987e083f707ec0b241c98b6e154c0e483ca853b193c475424b8e821bd42848f97052508e61f484aa841b0fdc6c788f083f7180c15280d7057d07c62dc8df70bcd06d60588f450a8101b603688b282cb1944085415d8c923dfc1704159849611d20a5c62f030605bc56740599502059402c414982f2058c568412582ea05e455d4043815e3d7c02140f3881e0062074c2671b29039618e80e910e1037e3538386816f110465140a1958e05fc5ad403980720efa031cb1d177a11845dd4057879a078c1918887127900de59c8b33049a2a92004c043016e334402b80371ede164c37882fd01ca393c106834b0556010c040801900e60a8c6e58f770bf205243018cc1016e0ca410e86ab201e340424380091b420e6c0314057806e3dbc2c98e6305fa0394727820d0696)))) (q (q (ReplayFast.packedGroup 6 0x11ac7f286590526236c2a288de80d300d4324803d0fbe18fc47086090c8e2374325885f0bda0114034834f0daa1e043bf87491eda236c2c3824b06ba20ca034c64b0c92217c32388dd037a092401e87df006a17e434e8345035e0dfc6208357098a20cc6c088d6807b17e41b0869d1b7500d632481008047002c33a4017802e156c5d140178ab611cc650400f842636d2005c00f002e002c01186a706360c747f9836704e200a473b820b03523dec16a803502ae02e46a040358286338c2f386be8047002c3338022801f002c333800f0d4e008e7bf82e1070d003e005802f0cda199c00b86710d060c7418a81051efe09c40078035063a0c6c1388e77001e0c5401e8099012e16e435f8307001e025c108809300a2004c259871701021f2c5cd8f9f004500f61388013001e3dfc14186871c9603b40a3814305aa28a40c88b4100d100a61388e770352398c16a87cd0971005e333800b002e0b4420480291f5203cc2598453081e3c8c20685650ade10042ae8683063a0c5433681050ce619c43298f270316344425f80510506130c1e6802f03761afc1c78b41031e065401e82c7039900f601e8077028a14ac039807f112a22843d387e4807b078c188859d0bca25bc05e851f12d9005e341800b063a0c5433681050cce19cc3388271002e003c0098035010e0a0c793818b0e7212fc0288081076e021401e81ad0a19021614183830d4e021201ec31d0316014400780131e4e12fc040831b1cee00f41538260807b0b1416481a900790206212827f073d00f6131803d0101021e138800b063a0c6c73b831505060e4c1c782111a221ce425c8b41031e0a9a042c52b0581020644f8145199101fe24882250fca1ca426387ee8003000405b40798002087a03bc00100fd01960008284809f0004515404580021aca020c001102900fe000894c80730004460402780020dba011c0010b35007e000885080330004314400b8032007c341866d00460cec19b80790312009c00580ec804f006400f866d0cce008c19b810b06760ce409082710072382c1c3400b8972103c04b80930016013a011cd310033007c34186670cda008c18c8317003209c40078e770312042c0e98027038e01040a0803e8083350402080970a2900fe6c786188033000401182ed003e19b41738683019611641b7845b03fe006413584b3008a066a00cc0010046007c336866705ce042c3388683019611641b78229003201441e68eb71b5e27ec0288eb71b5e021c0a980bf0162019403a80bd11721374140803e80eb133c035c4cb11690196464805b8996015e2678936803319b434180cb05ce0bb418c818b0002116422d81ff0d0600640cd823502a612cc022c14f0d3e0e5406c86ae8047000433686670d06007c114836f00ae008c301845b03fe011401c8018808b0004336866700ae007c1b7802308b607fc341845303a6180c0278121008a09ac259805b1b1a186202dc3930d3e0e3c0a7819b04d20262022c001024203fc02986830046114c0e9866d0cce015c00f89130ce608a41b7821d0ce209dc1c9838f0d4e092407182b701da02a46d783e1008a09a477f83cd12f60fdc0f58e4b14fa222c13e40238d06062401181170242208c02780930131008e000801f06de19c4336866712261a0c0c4805b057a015c02781051e4a0c7c6c98065097603540a3826b0282008c6c681c500d30e3c30c40658aca2cec6bb8b95029a051c1c7815e80b7015c3418f3f076e1c1406a8cc2807b324c6478461168d00e64c58f250335006622c845b03fe09ac07980190102054c39c8076803f000400f86830cce19b43398671204a087c01c82291efe00f40908d111e4e33447a084bf04e208f4028804f1cee3e1479f810b078a1094095889f120e2e3c645846f064500f60008f7f0cda199c3418229007a00e4812821f0ce619c414d88c9078a3cfc1f68fe90ce6074c0f188d880af1a0c22c8742807b000400f86ae8073000400f86af0cce1a0c336803901aa39cc000866d0ce600e4812821f003e1a0c33386531efe09c44ca81930312042c25981d3007a267c02b8cd100a21ddc1e6836280af056c0438d8d1f4500f601e804982b6392c7d1403d83f203ac25f86f919a21ce47e4830900a21a7c1e6805702d2078c01e83c5047224da01cc6670cda00e40aa812103e900e6341809d1ce500be00086ae803f0004017801f0d4e19b472280490072087c0bd866d0ce61a9c2e385cf009200e418c86830cce070402d82eb059a0194206810c80cb39142f4804100ea0e1c1e48ea880b719b40b240398546028c39a834708b204da017c001003e01a4353866d0ce2128c75f821f005e00e4024c2e702c900e633686a71d7e199c01c873902f500e634180331aaa0104242812b05d60862017c0010ce61a9c00f80690ce2128c75f821f06321a0c099802f19a23c9c09e8051094e026c01c84531b5e0f1426988d480730c5c353866d0ce2062406582e91b56349c35c8041077e06e2017c6670d0619b406a86a70ce60e1c1c28ea908a61dac1e58cfd00d60f14464401f80d21a9c3398671003e00bc09a84c303a100be489804f1b26171c0fe81e1022e330420684b307d60e1a00fc0690d06199c3368671003e027406a8913005e09740aa402f88b6130c25d401f810a013c0348671003e16cc0d9802f001e) (q (ReplayFast.packedGroup 6 0x9434080e7008a12d40a3840d05a235e4138803700a601ea022c4530c9212d41688d77026a01a2016c0250516114c0078d890c920b2c3408085007a3754043808d011e103c16882ff04aa011409a8241025e01940a1808b045e012400c802c811f009465d828a811b0a2c65d82cb028e0cec1458453081e103416882ff04aa009c0228271045a014c285807b803201ea043c02519f20a2a042c0250516114c2b784b48103228446e81a311b501fe267884480a70cdc1668193004e014c1c7407d800200ba038c0711eb501ce578816d02fe2fbc6e58b7e80d301e47d1406582ba01e2031c575048a1d5c35a84c1066a231a02fc5b904e5017612784cf03c900062dd800080b308843ad405384121d6a027c23b0eb5012e805875a808b130c3ad4043832e1d6a020c2cf0eb500f606d875a806f14c43ad402f8b7600ba012c6a70eb500762e8875a802b17343ad40138b961d6a007c5b10eb500262c6875a8007161c3ad4001811a004c0468135000203a4144400180060a3400080090fa20004004880f00820054402800305061ff409a826710120f1c26588111016090c0224009800604d400e4003811a00941b0800f00060024049400f804a0d84007800100d200dc004804304021cbc37581e717ee2ca415987fc806f000400a802506c201a40c28201101a01044028127080a2022012c001002a1d6c01e880f004a2064630402588820056046894f00270004187880e801f02340078001101e04d4187400f9d8a00043ad8fad1bca388c1a48e15068e01142af85670be60aac40787d10ffa010465f87810e42003c2bc8771022a0ea44028415100d003e71187d11bca1ff402083571d8a06dc408819f176a30940b0817317a60c4c5b840018492000414487310ff601a406080f506c2010a000c001049200243ad800f04f20924154801500260004124806919f202b2009c1350eb6003c12482a904f20052000c75b001e000413c824900260cfc19b8cc120560b9400180af00f9004e3ad800f04f200040258249006e3e1c34f838905ca0114342802508820264009838080971f8c45c8f75016d00de3ad8279067600dc6ca87e2806f0cec3ad82791b2a0b92000cd310eb6003c13c824900020aa400ac7e109821f6a000c01500d20d840008de2802b18641248d510eb6003c13c8c43196e02ac154843d0fb5004e33581aa801f09243428069008a014c7a0800f1c3e372c0618a41002a004c22b80cf0cd201440e784831fa20f3a007c00f006e0cec5be8175177d00de3ad80690096003c02280530492002401b804f1a960162027cb77009e05fc0ba804d15ce366c5db405980e6020201bcf410d3e1a1400d80050cd6046c74480a31e56048c2a78b7b009e020421e80371b560ac441740378146092434281df1ff2075401b882e80a7003c025824900a60fdc478833b085a02bc001850f01020904717405380d209243758053015e06340a9405380d21bac00780450d3e00d4342875b00a60cdc002833b0672016402e8e2f00ca23240638cb500c6058c0428bea80bb1bac02e83ef014e054a02ec47b19b5016607d80fd00aa013400a83cd088e0192029c0690dd6055403486eb001e0114124813109163c44687872f00aa014c02e82651d06017c29981d5042e140c02c40659c5e08e445c405f873e016202ec069001e3c4424586eb008a017c2418cb500b3113c7c688c8801f01640a5805900d209240078d8f011d003e00780950be6013418640598492387402c807f02750166034812d15de2df40be8c5a809701a412480450d0a04a4025810516fa1a14094804b020a05fc106804b031602c4577404f96ee143c0bf8f2880970d74072403f8ca2032200ec38b0ef500261b080088003192435080870112000401f866f009e192435080870456012c00e80651d863c44021404b8b72159c2ab822b0de60d6c0f78de70e4e3c4402e805906ea095c0b6804a80b321944338868803b000401f866f009e192435080870d021bcc11586530b72159c2ab811b00f23b0c1a287271e22180c547805914ae017405d8ab703da00744fc879d07ca02cc12b886510d2147c41440b3830e1292044c0bd17f2060c569403f8de608ac32486a10b7215942b38127197602242208381119200fc0598cfd016a050c2958230816b08ac32486a10b72159c2b2808908821a0465d81270702232401f80b31006179c0ad87fb1cce1cdc05a847f0385021e72580868167363c20d403f9282246c202803e810f021c0598802817b05bc82040bb9f463ec41598a5681731fa40fd4089811212a4734865e816f136447340b58de6192480e40378ee600dc1598af5187a093462540a38146403a056ce1d1c3e0282054c0270535010e6808099008610d2004c7310011028e33982ca81430494050407d80fa2ec40bc8ada813b13ac08f409b9ada366412d40978732361a049cbfb015e0be2048c5bb0089023601a8df8810f07c440140699f9201a2042cbe7163d0206192820280ff316c5df817702c22bbc53c8bec80d30e24151889705123b0c6988e0b028204c404b814b007b0aa42628590806b00f48178034807b132c01a400f801e363c1a64035806a192446c40358c96191c31f86490c5617e42f6803510be23744708609007a1f7c034880b1faa0d3c36a877f0dea1d041ae82271066) (ReplayFast.packedGroup 5 0x7ac21d8403002615d43908007082e0f9400b84eb09da13bc1d880910e32194c7ff4017880616842ba867709fa16940308206802b1a6401740138406133c01c400f8a922292006c00f2036003c6d8800f086e0034001801b0026371475b84590bee17c40008023002a04fc7258381119201dc093808906e21f8c101833111050056204842904b21092009ceb708b210240a08147070210a42128d1f04b2002c7414011910615cc407400f851e000a006c20f0122000a004c0251a3d000e009800f004a347c00180110012003400a8e0b0062005c07682fb003a114c2418237021e40dc03c8019007e013c4cf8275004e0e1200ec02500ea347a00bc013002a3f2400480251a3e1a0400e8380802b003c0018009001a009468f80130d02005c11b902300ba0c842ae801505e604e40a44017801e000c004800d1d6e009468f8013002e03b471980fb06fa0bcc0df805c802f003c0018009001a009468f80130d02005c1c58283003a017419082f2802f009400b400d9b1232a4015800d006500760388f5b00de010a00bc06d098e0a6200acbc109ca2ea2004c003096e12e467c845b081e3abc79180a080070094009800f003a000c35086f3195200d480c8cab0012005c14c40098006003c80c856f003a009468f801301a233bc07b803d0701000e0168025002a04f409a812f026609c40a080030322066401b82d5064d000e00a813f005a04d40978133008a012c0a08f41027a3dfc00e80251a3e004c007800306160c9c0908e4519a2374c1768029014a0b4c020805105e236bc0ce8d5306a6002405c8017010100261e281e300ad000e00a813f005a04d40978133008a012c0a082711e8204f47bf801d004a347c009800f0d020b5c03c8003010612cc0da80090d3a07a402e80728013170c03381cb00fe32ac0f1400380f23dfc012855d0006002425a8251077a180c13d85c3078a20fc24b801f1096026c426404584e2003c74384bf007a00de7bf856f06be00da01ec03d06f900de0ff837a802b00b400e80251a3e004c3408381002a04e4023402d803a009468f8013001e1a040688cef022638cc706848b00aa01347e48eb51efe0e0400a80e7088601640ff821b00f202a200ec0250026003c3408d8908a6069424180d1003a01440268d0f01de076400c804f09f500760078d89002606942298483004a347c3408a41003a00b409a862d060900b62048a390701007600e8013034a03440078d8908a6120c1c680f500aa32ec20781c91af1007600981a51482009468f801d0701004e012828b059600b41ff8f690232048c00990231aee03b2009c4530c921234009800f1b12))) (q (ReplayFast.packedGroup 4 0x1c431829701ba027431c87e311ea23dc07181d6800f000480d8005002619dc0038079106e0a54008863901c623dc3f18cad024e3702003c0012036006c00680130aea191428e85bf0b3e168c47b81a1101d001600281f710fd0016000898d20362202000c0050016231c00988e7066a1e043a687210ef2003c21f8007000222042ba86770e5a22dc53185a100c6332c08885850dd2018431a400b802a003c00986270015005600386810d32003c00c88b28017001c0008222800f0c0c04f8005802a001400380011185001e0028015118600144598091000a001c03c801310f60d543ed834f000a22e4035800b10de077465d4007800a21ec002800706e222e4821806a800f001400780130d221de4222800d117201ac003812701e20cbc010882e800f004c3488779088a1e043a687210aea08dc811882f080203c41968e031d2a105c2a683730b7e07ac4e64005802a003c03e86830032004c01d85750d121e043a6851303d61c8400383a90876100c20b851d0cb6133c68f88ff11ea220c31f861f13f6005c0118077000a291a00cc4030b42004c2ba867711922354000887d0032025c08885dd0c2215b43aa874f067a232c102880900be1f7200cc87d002615d428e801d0f021d3400c8512803b361c15c868f0ada232c6f381448033) (q (ReplayFast.packedGroup 2 0x603e802f0002263415088e68003001400380012036016a003c8c9000b001400587810ef2001c3a684450122000480d801b001a004c31f800f1016038c3ef87111f92217a007c0130aea168c11985bf10661474094802280170cd40094007889a004c3098001000a19dc3c0877f0ef21d3422284cb1a3e) (ReplayFast.packedGroup 0 0x184d1099e0004461400381f200060008009098a133c0008003116d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20401 : (runProg 6 (evenMask 217) (s20401,get4 s20401 0) p20401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h96 h103 h106 h110 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20401 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5211 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R (R Z6334 u46 46) u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R (R Z7457 u46 46) u110 110),Z1871,Z1871⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z262 78),(R (R Z5513 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1212,Z6755,Z1212,Z1212⟩,⟨Z2235,Z7739,Z2235,Z2235⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z5638 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,Z7004,Z1389,Z1389⟩,Z2598,Z3583⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5854,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1571,Z7239,Z1571,Z1571⟩,(R u53 Z2761 53),Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5263 u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z6430,Z1088,Z1088⟩,⟨Z1969,(R (R Z7518 u46 46) u110 110),Z1969,Z1969⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5589 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),Z6886,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2276,(R (R Z7823 u46 46) u110 110),Z2276,Z2276⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z589 68),(R Z5660 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1442 u96 96),Z7071,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2668,Z3675⟩,⟨⟨Z885,Z6042,Z885,Z885⟩,⟨(R u65 Z1698 65),(R (R Z7279 u46 46) u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2809 53),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5350 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,(R (R Z6519 u46 46) u110 110),Z1125,Z1125⟩,⟨(R (R Z2077 u103 103) u112 112),Z7588,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1319,Z6920,Z1319,Z1319⟩,(R u47 Z2403 47),Z3357⟩,⟨⟨(R u78 Z681 78),(R (R Z5725 u103 103) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1487,Z7131,Z1487,Z1487⟩,Z2717,Z3778⟩,⟨⟨Z940,Z6130,Z940,Z940⟩,⟨Z1782,Z7348,Z1782,Z1782⟩,(R Z2881 u64 64),Z4604⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5435 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1164,Z6654,Z1164,Z1164⟩,⟨Z2151,(R (R Z7674 u46 46) u110 110),Z2151,Z2151⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R Z5622 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,Z6962,Z1358,Z1358⟩,(R u47 (R u15 Z2421 15) 47),Z3493⟩,⟨⟨(R u15 Z708 15),(R Z5776 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u78 Z1534 78),Z7190,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2742 117),Z3835⟩,⟨⟨(R u4 Z980 4),Z6226,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z7421,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2921 57),(R (R Z5119 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),Z6358,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1905 117),Z7466,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z274 78),(R (R Z5518 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1230 u96 96),Z6800,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2239,(R (R Z7755 u46 46) u110 110),Z2239,Z2239⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z5642 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1393,(R (R Z7012 u46 46) u110 110),Z1393,Z1393⟩,Z2608,Z3591⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5970,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1592,Z7250,Z1592,Z1592⟩,(R u117 Z2781 117),Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5322,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,Z6466,Z1108,Z1108⟩,⟨(R Z1974 u110 110),Z7526,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u4 Z351 4),(R (R Z5593 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z6902,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2291 u106 106) u112 112),(R u128 Z3301 128)⟩,⟨⟨(R u15 Z611 15),(R Z5670 u106 106),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1447,(R (R Z7078 u46 46) u110 110),Z1447,Z1447⟩,Z2681,Z3712⟩,⟨⟨Z895,Z6058,Z895,Z895⟩,⟨Z1712,Z7296,Z1712,Z1712⟩,(R u53 Z2820 53),(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5373 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R Z6554 u46 46) u110 110),Z1129,Z1129⟩,⟨(R Z2082 u112 112),Z7638,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z6930,Z1328,Z1328⟩,(R u47 Z2407 47),Z3378⟩,⟨⟨(R u78 Z689 78),(R (R Z5733 u103 103) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1497,(R (R Z7159 u46 46) u110 110),Z1497,Z1497⟩,(R u53 Z2725 53),Z3789⟩,⟨⟨Z956,(R (R Z6154 u46 46) u110 110),Z956,Z956⟩,⟨Z1793,Z7364,Z1793,Z1793⟩,Z2895,(R Z4657 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5439 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,Z6666,Z1172,Z1172⟩,⟨Z2189,Z7691,Z2189,Z2189⟩,(R u128 Z3089 128)⟩,⟨⟨(R u78 Z478 78),(R (R Z5626 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1369,Z6973,Z1369,Z1369⟩,Z2472,Z3539⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5795,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1544,Z7196,Z1544,Z1544⟩,(R u117 Z2747 117),Z3854⟩,⟨⟨(R u4 Z987 4),(R (R Z6278 u46 46) u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z7428,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2928 57),(R (R Z5124 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5241 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z6382,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z7477,Z1924,Z1924⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z328 u79 79),(R Z5525 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,Z6824,Z1235,Z1235⟩,⟨Z2243,(R (R Z7783 u46 46) u110 110),Z2243,Z2243⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5648 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1419 u32 32),(R (R Z7023 u46 46) u110 110),(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2623,Z3601⟩,⟨⟨(R u65 Z843 65),Z5990,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u96 96),Z7257,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u117 Z2785 117),Z4175⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z6494,Z1116,Z1116⟩,⟨Z1984,(R (R Z7562 u46 46) u110 110),Z1984,Z1984⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z5597 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,Z6907,Z1299,Z1299⟩,(R Z2320 u46 46),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨(R u78 Z633 78),Z5698,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z7089,Z1471,Z1471⟩,Z2693,Z3733⟩,⟨⟨Z911,Z6078,Z911,Z911⟩,⟨Z1736,(R (R Z7303 u46 46) u110 110),Z1736,Z1736⟩,(R u117 Z2834 117),(R (R Z4460 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5380 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z6602,Z1146,Z1146⟩,⟨(R u57 Z2095 57),Z7645,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1337,Z6935,Z1337,Z1337⟩,(R u47 (R u15 Z2411 15) 47),Z3417⟩,⟨⟨(R u78 Z699 78),(R Z5739 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1505,Z7176,Z1505,Z1505⟩,(R u53 Z2732 53),Z3806⟩,⟨⟨Z966,Z6178,Z966,Z966⟩,⟨Z1815,(R (R Z7393 u46 46) u110 110),Z1815,Z1815⟩,(R u128 Z2902 128),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5468 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,Z6682,Z1178,Z1178⟩,⟨Z2198,(R (R Z7708 u46 46) u110 110),Z2198,Z2198⟩,(R u128 Z3096 128)⟩,⟨⟨Z517,(R (R Z5630 u32 32) u96 96),Z517,Z517⟩,⟨Z1374,Z6982,Z1374,Z1374⟩,(R u121 (R u117 Z2538 117) 121),Z3548⟩,⟨⟨(R u15 Z716 15),(R Z5801 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,Z7205,Z1553,Z1553⟩,(R u117 Z2752 117),Z3861⟩,⟨⟨(R u68 Z1002 68),Z6302,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z7435,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2933 121),(R (R Z5141 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5247 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z6406,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1949 u46 46),Z7502,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2955 57)⟩,⟨⟨Z334,(R Z5566 u112 112),Z334,Z334⟩,⟨(R u57 Z1254 57),Z6857,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2264,(R (R Z7804 u46 46) u110 110),Z2264,Z2264⟩,Z3211⟩,⟨⟨(R u68 Z581 68),(R Z5654 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1430,Z7044,Z1430,Z1430⟩,Z2661,Z3639⟩,⟨⟨(R u65 Z854 65),(R (R Z6014 u46 46) u110 110),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z7263,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2789 117),(R (R Z4423 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5346 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,Z6513,Z1121,Z1121⟩,⟨Z2032,Z7576,Z2032,Z2032⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1310,Z6912,Z1310,Z1310⟩,(R (R Z2345 u110 110) u111 111),Z3351⟩,⟨⟨Z645,(R Z5717 u103 103),Z645,Z645⟩,⟨Z1475,(R (R Z7114 u46 46) u110 110),Z1475,Z1475⟩,Z2713,Z3756⟩,⟨⟨Z916,Z6102,Z916,Z916⟩,⟨Z1761,Z7334,Z1761,Z1761⟩,(R u117 Z2847 117),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5431 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,Z6630,Z1158,Z1158⟩,⟨(R u121 Z2126 121),Z7655,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z6941,Z1341,Z1341⟩,(R u47 (R u15 Z2416 15) 47),Z3471⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5768 u106 106) u112 112),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7182,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u117 Z2738 117),Z3828⟩,⟨⟨Z970,Z6206,Z970,Z970⟩,⟨(R u4 Z1822 4),(R (R Z7407 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2908,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R Z5509 u32 32) u96 96),Z228,Z228⟩,⟨Z1186,Z6725,Z1186,Z1186⟩,⟨Z2223,Z7733,Z2223,Z2223⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z543,(R (R (R Z5634 u32 32) u96 96) u112 112),Z543,Z543⟩,⟨Z1381,Z6995,Z1381,Z1381⟩,Z2576,Z3572⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5822 u112 112),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u15 Z1567 15),Z7229,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u53 Z2757 53),Z3873⟩,⟨⟨(R u68 Z1010 68),Z6318,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z7444,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2938 121),(R Z5154 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5222 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1023,Z6342,Z1023,Z1023⟩,⟨(R u53 Z1874 53),Z7459,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z263 78),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1215,(R (R Z6760 u46 46) u110 110),Z1215,Z1215⟩,⟨(R Z2236 u111 111),(R (R Z7744 u46 46) u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5639 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,(R (R Z7005 u46 46) u110 110),Z1390,Z1390⟩,Z2602,Z3585⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5954,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u15 Z1572 15),Z7242,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2762 53),Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5294 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R (R Z6434 u46 46) u110 110),Z1090,Z1090⟩,⟨(R Z1971 u110 110),Z7520,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5590 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),Z6892,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2278,(R (R Z7833 u46 46) u110 110),Z2278,Z2278⟩,(R u128 Z3291 128)⟩,⟨⟨(R u68 Z590 68),(R Z5666 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1443 u96 96),Z7073,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2670,Z3677⟩,⟨⟨Z887,Z6046,Z887,Z887⟩,⟨(R u65 Z1700 65),(R (R Z7283 u46 46) u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2810 53),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5351 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,Z6526,Z1126,Z1126⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z7593 u46 46) u110 110),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 Z3028 121)⟩,⟨⟨Z387,(R (R (R Z5607 u32 32) u96 96) u103 103),Z387,Z387⟩,⟨Z1322,Z6923,Z1322,Z1322⟩,(R u47 Z2404 47),Z3359⟩,⟨⟨(R u78 Z683 78),(R Z5728 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1490,Z7132,Z1490,Z1490⟩,Z2718,Z3780⟩,⟨⟨Z941,Z6142,Z941,Z941⟩,⟨Z1787,Z7353,Z1787,Z1787⟩,(R Z2883 u64 64),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1165,(R (R Z6657 u46 46) u110 110),Z1165,Z1165⟩,⟨(R Z2157 u46 46),Z7676,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u128 Z3083 128)⟩,⟨⟨Z464,(R (R Z5623 u32 32) u96 96),Z464,Z464⟩,⟨Z1363,Z6964,Z1363,Z1363⟩,(R u47 Z2459 47),Z3495⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5779 u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1535,Z7191,Z1535,Z1535⟩,(R u117 Z2743 117),Z3837⟩,⟨⟨(R u4 Z982 4),Z6234,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z7424,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2922 57),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5238 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),Z6362,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1907 117),Z7468,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2948 57)⟩,⟨⟨Z277,(R (R Z5519 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1232 u96 96),Z6801,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2240 u111 111),(R (R Z7759 u46 46) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5643 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z7014,Z1394,Z1394⟩,Z2609,Z3593⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5974,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1594,Z7251,Z1594,Z1594⟩,(R u117 Z2782 117),Z3883⟩⟩,⟨⟨⟨Z88,(R (R Z5327 u32 32) u96 96),Z88,Z88⟩,⟨Z1110,Z6470,Z1110,Z1110⟩,⟨(R Z1975 u110 110),(R (R Z7527 u46 46) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2999⟩,⟨⟨(R u4 Z352 4),(R (R Z5594 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z6904,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2293 u112 112),(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u15 Z615 15),Z5676,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1450,Z7080,Z1450,Z1450⟩,Z2690,Z3713⟩,⟨⟨Z897,Z6066,Z897,Z897⟩,⟨Z1729,Z7297,Z1729,Z1729⟩,(R u53 Z2821 53),(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5376 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1134,Z6562,Z1134,Z1134⟩,⟨Z2083,(R (R Z7639 u46 46) u110 110),Z2083,Z2083⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,Z6932,Z1330,Z1330⟩,(R u47 (R u15 Z2408 15) 47),Z3385⟩,⟨⟨(R u78 Z690 78),(R (R Z5734 u103 103) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1498,(R (R Z7163 u46 46) u110 110),Z1498,Z1498⟩,(R u53 Z2726 53),Z3794⟩,⟨⟨Z958,Z6162,Z958,Z958⟩,⟨Z1805,Z7365,Z1805,Z1805⟩,(R u128 Z2896 128),(R Z4659 u112 112)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5441 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R (R Z6673 u46 46) u110 110),Z1175,Z1175⟩,⟨Z2193,Z7692,Z2193,Z2193⟩,(R u128 Z3090 128)⟩,⟨⟨(R Z490 u106 106),(R (R Z5627 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,Z6975,Z1370,Z1370⟩,(R u57 (R u53 Z2512 53) 57),Z3540⟩,⟨⟨(R u15 Z713 15),(R Z5796 u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u78 Z1545 78),Z7197,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2748 117),Z3858⟩,⟨⟨(R u4 Z989 4),Z6286,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z7429,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2929 57),(R (R Z5125 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5242 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z6386 u46 46) u110 110),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z7479 u46 46) u110 110),Z1937,Z1937⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5528,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1239 57),(R (R Z6825 u46 46) u110 110),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2245,(R (R Z7787 u46 46) u110 110),Z2245,Z2245⟩,(R u128 Z3197 128)⟩,⟨⟨(R u68 Z574 68),(R (R Z5649 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R (R Z7027 u46 46) u110 110),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2635,Z3613⟩,⟨⟨(R u65 Z845 65),Z5994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7259,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u117 Z2786 117),Z4256⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5343 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,Z6497,Z1117,Z1117⟩,⟨(R u47 Z1986 47),Z7567,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z366 68),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,Z6908,Z1300,Z1300⟩,Z2339,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R u78 Z634 78),Z5699,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,(R (R Z7103 u46 46) u110 110),Z1472,Z1472⟩,Z2694,Z3737⟩,⟨⟨Z913,Z6082,Z913,Z913⟩,⟨Z1744,Z7305,Z1744,Z1744⟩,(R u117 Z2836 117),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5384,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,Z6606,Z1153,Z1153⟩,⟨(R u121 Z2121 121),Z7646,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3052⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1338,Z6936,Z1338,Z1338⟩,(R u47 Z2412 47),Z3418⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5755 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1507,Z7178,Z1507,Z1507⟩,(R u53 Z2735 53),Z3823⟩,⟨⟨Z967,Z6182,Z967,Z967⟩,⟨(R Z1816 u103 103),Z7401,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u128 Z2903 128),(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5478,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1179,(R (R Z6694 u46 46) u110 110),Z1179,Z1179⟩,⟨(R u47 Z2207 47),(R (R Z7719 u46 46) u110 110),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u128 Z3097 128)⟩,⟨⟨Z535,(R (R Z5631 u32 32) u96 96),Z535,Z535⟩,⟨Z1375,Z6983,Z1375,Z1375⟩,(R u121 (R u117 Z2544 117) 121),Z3550⟩,⟨⟨(R u15 Z717 15),Z5802,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1564,Z7220,Z1564,Z1564⟩,(R u53 Z2754 53),Z3862⟩,⟨⟨(R u68 Z1004 68),Z6306,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z7438,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2934 121),(R Z5148 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5251 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1070,Z6418,Z1070,Z1070⟩,⟨Z1954,Z7507,Z1954,Z1954⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z335 4),(R Z5568 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),Z6861,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2266,Z7806,Z2266,Z2266⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z5656 u103 103) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1435,Z7048,Z1435,Z1435⟩,Z2665,Z3641⟩,⟨⟨Z859,Z6022,Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z7268 u46 46) u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2805,(R (R (R Z4426 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5347 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,Z6514,Z1122,Z1122⟩,⟨Z2033,Z7582,Z2033,Z2033⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1311,(R (R Z6913 u46 46) u110 110),Z1311,Z1311⟩,(R Z2346 u110 110),Z3352⟩,⟨⟨(R Z651 u79 79),(R (R Z5718 u103 103) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,Z7122,Z1476,Z1476⟩,Z2714,Z3763⟩,⟨⟨Z917,Z6110,Z917,Z917⟩,⟨(R Z1762 u106 106),Z7335,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2859,(R Z4488 u112 112)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5432 u32 32) u96 96) u103 103),Z175,Z175⟩,⟨Z1160,Z6634,Z1160,Z1160⟩,⟨(R u121 Z2128 121),(R (R Z7656 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3075 u64 64)⟩,⟨⟨Z436,(R (R Z5619 u32 32) u96 96),Z436,Z436⟩,⟨Z1346,(R (R Z6942 u46 46) u110 110),Z1346,Z1346⟩,(R u47 (R u15 Z2417 15) 47),Z3472⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5769 u106 106) u112 112),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1531,(R (R Z7184 u46 46) u110 110),Z1531,Z1531⟩,(R u117 Z2739 117),Z3829⟩,⟨⟨(R u4 Z973 4),Z6210,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z7412,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2914 57),(R (R (R Z5116 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),Z6734,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z7734,Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5635 u32 32) u96 96) u112 112),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1384,(R (R Z6997 u46 46) u110 110),Z1384,Z1384⟩,Z2581,Z3574⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5838 u112 112),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1568,Z7232,Z1568,Z1568⟩,(R u53 Z2758 53),Z3874⟩,⟨⟨(R u68 Z1012 68),Z6322,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R Z7449 u46 46) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2939 121),Z5162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5235 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z6350,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),Z7462,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2945 121)⟩,⟨⟨Z264,(R (R Z5515 u32 32) u96 96),Z264,Z264⟩,⟨Z1218,Z6781,Z1218,Z1218⟩,⟨(R Z2237 u111 111),Z7749,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5640 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,Z7009,Z1391,Z1391⟩,Z2605,Z3586⟩,⟨⟨Z758,Z5962,Z758,Z758⟩,⟨(R u15 Z1573 15),Z7246,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2763 53),Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5314 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z6442,Z1093,Z1093⟩,⟨(R Z1972 u110 110),Z7522,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R Z6897 u46 46) u110 110),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2289 u106 106) u112 112),Z7835,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u68 Z592 68),(R Z5667 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1445 u96 96),Z7076,(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2671,Z3707⟩,⟨⟨Z888,Z6050,Z888,Z888⟩,⟨(R u65 Z1703 65),(R (R Z7288 u46 46) u110 110),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2817 53),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5364 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,Z6546,Z1127,Z1127⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R Z7601 u46 46) u110 110),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,Z6924,Z1325,Z1325⟩,(R u47 (R u15 Z2405 15) 47),Z3373⟩,⟨⟨(R u78 Z684 78),(R Z5731 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1495,(R (R Z7133 u46 46) u110 110),Z1495,Z1495⟩,(R u53 Z2721 53),Z3782⟩,⟨⟨Z944,Z6146,Z944,Z944⟩,⟨Z1788,Z7356,Z1788,Z1788⟩,(R u128 Z2893 128),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5437 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1166,(R (R Z6658 u46 46) u110 110),Z1166,Z1166⟩,⟨(R Z2159 u46 46),(R (R Z7678 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u128 Z3084 128)⟩,⟨⟨(R Z466 u14 14),(R (R Z5624 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1364,(R (R Z6967 u46 46) u110 110),Z1364,Z1364⟩,(R u47 Z2461 47),Z3498⟩,⟨⟨(R u15 Z710 15),(R Z5780 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1536 78),Z7192,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2744 117),Z3840⟩,⟨⟨(R u4 Z984 4),Z6249,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z7425,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2926 57),(R (R Z5121 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5239 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z6374,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z7472,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u15 Z301 15),(R (R Z5520 u32 32) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R Z1233 u96 96),Z6821,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2241 u111 111),(R (R Z7764 u46 46) u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z5644 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1398,(R (R Z7018 u46 46) u110 110),Z1398,Z1398⟩,Z2610,Z3594⟩,⟨⟨(R u1 Z814 1),Z5978,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1597,Z7252,Z1597,Z1597⟩,(R u117 Z2783 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5340 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1113,(R (R Z6478 u46 46) u110 110),Z1113,Z1113⟩,⟨(R Z1976 u110 110),(R (R Z7553 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5595 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1282,Z6905,Z1282,Z1282⟩,(R (R Z2294 u106 106) u112 112),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u78 Z631 78),Z5693,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,Z7083,Z1469,Z1469⟩,Z2691,Z3726⟩,⟨⟨Z899,Z6074,Z899,Z899⟩,⟨Z1734,Z7298,Z1734,Z1734⟩,(R u53 Z2822 53),(R (R Z4449 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5377 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z6578,Z1135,Z1135⟩,⟨(R u57 Z2086 57),Z7641,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1335,Z6933,Z1335,Z1335⟩,(R u47 Z2409 47),Z3413⟩,⟨⟨(R u78 Z692 78),(R (R Z5736 u103 103) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1499,(R (R Z7168 u46 46) u110 110),Z1499,Z1499⟩,(R u53 Z2729 53),Z3799⟩,⟨⟨Z961,Z6170,Z961,Z961⟩,⟨(R Z1813 u103 103),(R (R Z7366 u46 46) u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u128 Z2899 128),Z4674⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5442 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R (R Z6674 u46 46) u110 110),Z1176,Z1176⟩,⟨(R u47 Z2194 47),Z7700,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u128 Z3091 128)⟩,⟨⟨Z493,(R (R Z5628 u32 32) u96 96),Z493,Z493⟩,⟨Z1372,Z6976,Z1372,Z1372⟩,(R u57 (R u53 Z2518 53) 57),Z3546⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5797 u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u78 Z1546 78),(R (R Z7198 u46 46) u110 110),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2749 117),Z3859⟩,⟨⟨(R u4 Z990 4),Z6294,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R (R Z7430 u46 46) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2930 121),(R (R Z5126 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5245 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z6394,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),(R (R Z7484 u46 46) u110 110),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z5535 u103 103) u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),Z6839,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z7797,Z2248,Z2248⟩,(R u128 Z3199 128)⟩,⟨⟨(R u68 Z577 68),(R (R Z5650 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1424,Z7038,Z1424,Z1424⟩,Z2658,Z3620⟩,⟨⟨(R u65 Z849 65),Z6002,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7260,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u117 Z2787 117),Z4292⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5344 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z6502,Z1119,Z1119⟩,⟨(R u47 Z1995 47),Z7568,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,Z6910,Z1302,Z1302⟩,(R (R Z2342 u110 110) u111 111),Z3331⟩,⟨⟨(R u78 Z635 78),Z5702,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z7107,Z1473,Z1473⟩,Z2697,Z3738⟩,⟨⟨Z914,(R (R Z6086 u46 46) u110 110),Z914,Z914⟩,⟨Z1750,Z7310,Z1750,Z1750⟩,(R u117 Z2843 117),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5387,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1155,(R (R Z6614 u46 46) u110 110),Z1155,Z1155⟩,⟨(R u121 Z2123 121),Z7647,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3072⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,Z6937,Z1339,Z1339⟩,(R u47 Z2413 47),Z3422⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5756 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1509,Z7179,Z1509,Z1509⟩,(R u53 Z2736 53),Z3826⟩,⟨⟨Z968,Z6190,Z968,Z968⟩,⟨(R Z1817 u103 103),Z7402,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2904,Z5076⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5494,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1180,Z6716,Z1180,Z1180⟩,⟨Z2217,(R (R Z7723 u46 46) u110 110),Z2217,Z2217⟩,Z3102⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5632 u32 32) u96 96) u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1378,(R (R Z6988 u46 46) u110 110),Z1378,Z1378⟩,(R u121 (R u117 Z2550 117) 121),Z3566⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5804,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u15 Z1565 15),Z7227,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u53 Z2755 53),Z3866⟩,⟨⟨(R u68 Z1006 68),Z6310,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z7439,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2936 121),(R Z5151 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5260 u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z6422,Z1076,Z1076⟩,⟨Z1957,Z7510,Z1957,Z1957⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z6870 u46 46) u110 110),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z7810,Z2267,Z2267⟩,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z586 68),(R Z5657 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1436,Z7056,Z1436,Z1436⟩,Z2666,Z3649⟩,⟨⟨Z864,Z6034,Z864,Z864⟩,⟨(R u65 Z1692 65),Z7272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2806,(R (R (R Z4428 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5348 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1123,(R (R Z6517 u46 46) u110 110),Z1123,Z1123⟩,⟨Z2038,(R (R Z7584 u46 46) u110 110),Z2038,Z2038⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1316,Z6915,Z1316,Z1316⟩,(R Z2347 u111 111),Z3353⟩,⟨⟨(R u78 Z679 78),(R Z5721 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1479,(R (R Z7124 u46 46) u110 110),Z1479,Z1479⟩,Z2715,Z3775⟩,⟨⟨Z935,Z6114,Z935,Z935⟩,⟨(R Z1763 u106 106),Z7338,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2878,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R Z6638 u46 46) u110 110),Z1161,Z1161⟩,⟨(R Z2131 u106 106),(R (R Z7663 u46 46) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3076⟩,⟨⟨Z440,(R (R Z5620 u32 32) u96 96),Z440,Z440⟩,⟨Z1347,Z6944,Z1347,Z1347⟩,(R u47 (R u15 Z2419 15) 47),Z3488⟩,⟨⟨(R u15 Z706 15),(R Z5774 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1532 78),Z7186,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2740 117),Z3830⟩,⟨⟨(R u4 Z976 4),Z6214,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z7414,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2916 57),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1205,Z6740,Z1205,Z1205⟩,⟨Z2225,Z7735,Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z545 u79 79),(R (R (R Z5636 u32 32) u96 96) u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1386,Z6999,Z1386,Z1386⟩,Z2582,Z3575⟩,⟨⟨(R u15 Z722 15),(R Z5839 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u15 Z1569 15),(R (R Z7234 u46 46) u110 110),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2759 53),Z3875⟩,⟨⟨(R u68 Z1013 68),Z6326,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z7455,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2940 121),(R (R Z5195 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),Z6354,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R (R Z7464 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2946⟩,⟨⟨(R u78 Z268 78),(R (R Z5516 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1229 u96 96),Z6787,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2238 u111 111),(R (R Z7750 u46 46) u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z555 4),(R (R Z5641 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,Z7010,Z1392,Z1392⟩,Z2607,Z3589⟩,⟨⟨(R u15 Z767 15),Z5966,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1590,Z7248,Z1590,Z1590⟩,(R u117 Z2780 117),Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5317 u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,Z6450,Z1107,Z1107⟩,⟨Z1973,Z7525,Z1973,Z1973⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z5592 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),Z6901,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z7838 u46 46) u110 110),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u128 Z3295 128)⟩,⟨⟨Z599,(R Z5669 u106 106),Z599,Z599⟩,⟨(R Z1446 u96 96),Z7077,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2677,Z3710⟩,⟨⟨Z891,Z6054,Z891,Z891⟩,⟨Z1706,Z7295,Z1706,Z1706⟩,(R u53 Z2819 53),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5367 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R (R Z6553 u46 46) u110 110),Z1128,Z1128⟩,⟨(R (R Z2081 u103 103) u112 112),Z7633,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R (R Z6928 u46 46) u110 110),Z1326,Z1326⟩,(R u47 Z2406 47),Z3375⟩,⟨⟨(R u78 Z686 78),(R (R Z5732 u103 103) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1496,(R (R Z7141 u46 46) u110 110),Z1496,Z1496⟩,(R u53 Z2722 53),Z3787⟩,⟨⟨Z954,Z6150,Z954,Z954⟩,⟨Z1789,Z7360,Z1789,Z1789⟩,(R u128 Z2894 128),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5438 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R (R Z6659 u46 46) u110 110),Z1169,Z1169⟩,⟨(R Z2162 u46 46),Z7680,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1368,Z6972,Z1368,Z1368⟩,(R u47 Z2463 47),Z3505⟩,⟨⟨(R u15 Z711 15),(R Z5783 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1543 78),Z7193,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2745 117),Z3841⟩,⟨⟨(R u4 Z986 4),Z6270,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z7426,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2927 57),(R (R Z5123 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z6378,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R (R Z7475 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2950 57)⟩,⟨⟨Z304,(R Z5521 u103 103),Z304,Z304⟩,⟨(R Z1234 u96 96),Z6823,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,(R (R Z7772 u46 46) u110 110),Z2242,Z2242⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z5647 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z7020,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2611,Z3596⟩,⟨⟨(R u65 Z840 65),Z5982,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7253 u46 46) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u117 Z2784 117),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,Z6486,Z1114,Z1114⟩,⟨(R u47 Z1982 47),(R (R Z7557 u46 46) u110 110),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5596 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,Z6906,Z1288,Z1288⟩,Z2295,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨(R u78 Z632 78),Z5696,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,Z7087,Z1470,Z1470⟩,Z2692,Z3729⟩,⟨⟨Z908,Z6077,Z908,Z908⟩,⟨Z1735,Z7301,Z1735,Z1735⟩,(R u117 Z2833 117),(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5379 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,(R (R Z6586 u46 46) u110 110),Z1137,Z1137⟩,⟨(R u57 Z2089 57),Z7643,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1336,Z6934,Z1336,Z1336⟩,(R u47 (R u15 Z2410 15) 47),Z3415⟩,⟨⟨(R u78 Z695 78),(R (R Z5737 u103 103) u112 112),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1500,Z7173,Z1500,Z1500⟩,(R u53 Z2731 53),Z3801⟩,⟨⟨Z964,Z6174,Z964,Z964⟩,⟨(R Z1814 u103 103),(R (R Z7384 u46 46) u110 110),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u128 Z2900 128),Z4676⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5467 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R Z6675 u46 46) u110 110),Z1177,Z1177⟩,⟨(R u47 Z2196 47),(R (R Z7701 u46 46) u110 110),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u15 Z512 15),(R (R Z5629 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1373,(R (R Z6978 u46 46) u110 110),Z1373,Z1373⟩,(R u57 (R u53 Z2524 53) 57),Z3547⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5798 u112 112),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R Z1548 u96 96),Z7200,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2751 117),Z3860⟩,⟨⟨(R u68 Z999 68),Z6298,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z7434,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2932 121),(R Z5127 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5246 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z6402,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u46 46),Z7501,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z5538 u103 103),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),Z6843,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z7803,Z2254,Z2254⟩,(R Z3209 u110 110)⟩,⟨⟨(R u68 Z580 68),(R (R Z5652 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1429,Z7042,Z1429,Z1429⟩,Z2660,Z3635⟩,⟨⟨(R u65 Z851 65),Z6006,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z7261 u46 46) u110 110),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u117 Z2788 117),Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1120,Z6510,Z1120,Z1120⟩,⟨Z2030,(R (R Z7574 u46 46) u110 110),Z2030,Z2030⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,Z6911,Z1305,Z1305⟩,(R (R Z2344 u110 110) u111 111),Z3341⟩,⟨⟨Z644,(R (R Z5708 u103 103) u106 106),Z644,Z644⟩,⟨Z1474,Z7108,Z1474,Z1474⟩,Z2703,Z3741⟩,⟨⟨Z915,Z6094,Z915,Z915⟩,⟨(R Z1760 u106 106),Z7333,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2845 117),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5418 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1157,Z6622,Z1157,Z1157⟩,⟨(R u121 Z2125 121),(R (R Z7648 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5617 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z6940,Z1340,Z1340⟩,(R u47 (R u15 Z2414 15) 47),Z3430⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5758 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1518,Z7180,Z1518,Z1518⟩,(R u117 Z2737 117),Z3827⟩,⟨⟨Z969,Z6194,Z969,Z969⟩,⟨Z1818,Z7405,Z1818,Z1818⟩,(R u128 Z2905 128),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨Z225,Z5500,Z225,Z225⟩,⟨Z1181,Z6719,Z1181,Z1181⟩,⟨Z2219,(R (R Z7728 u46 46) u110 110),Z2219,Z2219⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),(R (R (R Z5633 u32 32) u96 96) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1379,Z6992,Z1379,Z1379⟩,(R u121 (R u117 Z2551 117) 121),Z3568⟩,⟨⟨(R u15 Z719 15),(R Z5817 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1566,Z7228,Z1566,Z1566⟩,(R u53 Z2756 53),Z3868⟩,⟨⟨(R u68 Z1008 68),Z6314,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R Z7440 u46 46) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2937 121),(R Z5152 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5261 u103 103) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z6426,Z1087,Z1087⟩,⟨Z1966,Z7516,Z1966,Z1966⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),Z6884,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2268,(R (R Z7819 u46 46) u110 110),Z2268,Z2268⟩,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z587 68),(R Z5659 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1441 u96 96),Z7070,(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2667,Z3651⟩,⟨⟨Z882,Z6038,Z882,Z882⟩,⟨(R u65 Z1694 65),(R (R Z7274 u46 46) u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2807 53),(R (R (R Z4431 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5349 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,(R (R Z6518 u46 46) u110 110),Z1124,Z1124⟩,⟨Z2044,Z7586,Z2044,Z2044⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1317,Z6917,Z1317,Z1317⟩,(R u47 Z2402 47),Z3355⟩,⟨⟨(R u78 Z680 78),(R Z5724 u103 103),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,Z7128,Z1485,Z1485⟩,Z2716,Z3776⟩,⟨⟨Z938,Z6126,Z938,Z938⟩,⟨(R Z1764 u106 106),(R (R Z7339 u46 46) u110 110),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2880 u64 64),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5434 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,Z6646,Z1163,Z1163⟩,⟨Z2140,Z7667,Z2140,Z2140⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z5621 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1349,Z6961,Z1349,Z1349⟩,(R u47 (R u15 Z2420 15) 47),Z3489⟩,⟨⟨(R u15 Z707 15),(R Z5775 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1533,Z7189,Z1533,Z1533⟩,(R u117 Z2741 117),Z3833⟩,⟨⟨(R u4 Z978 4),(R (R Z6218 u46 46) u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z7417,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2920 57),(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R (R Z5512 u32 32) u96 96),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1208 u32 32),Z6749,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z7736,Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z546,(R (R (R Z5637 u32 32) u96 96) u112 112),Z546,Z546⟩,⟨Z1388,Z7003,Z1388,Z1388⟩,Z2585,Z3582⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5843 u112 112),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u15 Z1570 15),Z7238,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2760 53),Z3876⟩,⟨⟨(R u68 Z1015 68),Z6330,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z7456,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2942 121),(R (R Z5209 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20401 ok20401)
