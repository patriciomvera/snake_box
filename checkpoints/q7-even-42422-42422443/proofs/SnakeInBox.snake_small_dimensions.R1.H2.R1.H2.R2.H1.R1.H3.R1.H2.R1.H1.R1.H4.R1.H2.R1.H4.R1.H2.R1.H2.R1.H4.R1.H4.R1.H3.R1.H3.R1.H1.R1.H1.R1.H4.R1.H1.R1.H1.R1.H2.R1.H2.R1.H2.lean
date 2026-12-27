import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s23276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026938371845161046) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 1144013269855240244) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 6789194529629104635916) (lf 1728595) (lf 1728595)) (lf 141304224719037)) (node (node (lf 1155211) (lf 113255335444508) (lf 1155211) (lf 1155211)) (node (lf 7583703057) (lf 8265105217603160948794) (lf 7583703057) (lf 7583703057)) (node (lf 16980386013) (lf 990895282047385620) (lf 16980386013) (lf 16980386013)) (lf 3244321)) (node (node (lf 10256777027746147745798) (lf 927828392173748254) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1135011022429913260) (lf 1022418279878557708) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 990895283926433840) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391845)) (node (node (lf 3422855203) (lf 11677630510) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 103366441852984) (lf 5973286981) (lf 5973286981)) (node (lf 16040714415) (lf 1153040265016705092) (lf 16040714415) (lf 16040714415)) (lf 1144008872278605868))) (node (node (node (lf 1204363) (lf 138547525812336) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786243596) (lf 13825343566) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974708232082422267924) (lf 140746884366348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140754603131118)) (node (node (lf 81605370723245044590043142) (lf 123152819290140) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 29140480991253) (lf 113257751642190) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690018385) (lf 7969822184643240591382) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 3825410069) (lf 1026907584512950302) (lf 3825410069) (lf 3825410069)) (node (lf 140200551768223) (lf 1022413882368851988) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807751456828358694338600) (lf 1153040263674527792) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359091)) (node (node (lf 125906229469349) (lf 8265069182209072152622) (lf 125906229469349) (lf 125906229469349)) (node (lf 1486230763019452426) (lf 114361826566224) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007251) (lf 990910671586295896) (lf 2007251) (lf 2007251)) (lf 1008905281503756340))) (node (node (node (lf 188423) (lf 1134993975837704220) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 14362280022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 972895731106496662) (lf 846777894545326094) (lf 972895731106496662) (lf 972895731106496662)) (lf 3547567)) (node (node (lf 663569) (lf 139646433427484) (lf 663569) (lf 663569)) (node (lf 9002857885867424759956) (lf 1144040757645852756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 843875) (lf 1153018272636338212) (lf 843875) (lf 843875)) (lf 3178821)) (node (node (lf 1532051) (lf 9297942734051098345516) (lf 1532051) (lf 1532051)) (node (lf 55531042021443) (lf 1022425977131155478) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941675) (lf 7674737348549831868472) (lf 1941675) (lf 1941675)) (lf 3441021)) (node (node (lf 1035920284480454790) (lf 1135002771931398190) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535523139655) (lf 140752723673156) (lf 44535523139655) (lf 44535523139655)) (lf 8389566517) (lf 16912523388))) (node (node (node (lf 1646727) (lf 98964099989532) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709622509721) (lf 1044913185855619086) (lf 123709622509721) (lf 123709622509721)) (lf 3260687)) (node (node (lf 1728659) (lf 102265185058846) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 1035951067114553440) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229124) (lf 1153040263003439142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260753)) (node (node (lf 12819095703) (lf 837764096744439852) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 124807187578918) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941677) (lf 108864268386374) (lf 1941677) (lf 1941677)) (lf 10604306462)) (node (node (lf 12416524455) (lf 837768494790950964) (lf 12416524455) (lf 12416524455)) (node (lf 130855776862350) (lf 140752723837016) (lf 130855776862350) (lf 130855776862350)) (lf 16577781975) (lf 963883575726948359)))) (node (node (node (node (lf 155659) (lf 1135024762902249558) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 117660227125306) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 1153018271025725452) (lf 14430134419) (lf 14430134419)) (lf 1153060609204256956)) (node (node (lf 1400971) (lf 123151745450012) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 9371909862027747311674) (lf 97318457409680) (lf 97318457409680)) (node (lf 69825498701903) (lf 8117423157731438084116) (lf 69825498701903) (lf 69825498701903)) (lf 3178789)) (node (node (lf 118208171532435) (lf 1035914782559600670) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 1022425976460066828) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 7674701315354766327856) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424615)) (node (node (lf 12013838499) (lf 126455514972206) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 1022425979412856888) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510795824) (lf 972886377472131142) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927837189676056622))) (node (node (node (lf 1597587) (lf 1144052852743716988) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 14362001492) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 6493929531958414721038) (lf 52232775720983) (lf 52232775720983)) (lf 140204243271870)) (node (node (lf 6420178585566483398790) (lf 1035953265466703900) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447603) (lf 1035945568885194836) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510321745) (lf 972880883672088598) (lf 6510321745) (lf 6510321745)) (lf 3277113)) (node (node (lf 5973155865) (lf 9371981904228622581790) (lf 5973155865) (lf 5973155865)) (node (lf 139650795946142) (lf 124807187431444) (lf 139650795946142) (lf 139650795946142)) (node (lf 1049465172316979368) (lf 1153049059767681072) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539315)) (node (node (lf 8412526037914533249156) (lf 9371873826633658515502) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906611409) (lf 12617277534) (lf 15906611409) (lf 15906611409)) (node (lf 2023603) (lf 140752253075548) (lf 2023603) (lf 2023603)) (lf 12483338298))) (node (node (node (lf 1237127) (lf 94566053412892) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 15033303136) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777753) (lf 103363623239694) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 14026940559) (lf 774706004842872862) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 139646433427540) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 140750106165284) (lf 1892579) (lf 1892579)) (lf 3293509)) (node (node (lf 6241361941) (lf 102266124582956) (lf 6241361941) (lf 6241361941)) (node (lf 97926681115941660810297348) (lf 1022408385884373028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857723248810) (lf 1153035866164822072) (lf 130857723248810) (lf 130857723248810)) (lf 3359103)) (node (node (lf 2751782949) (lf 12080283700) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 1044959921408114758) (lf 44535523106831) (lf 44535523106831)) (lf 16980549813) (lf 17046683655))) (node (node (node (lf 1646725) (lf 688156) (lf 1646725) (lf 1646725)) (node (lf 7010555477762724118670) (lf 16912449656) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311374549144) (lf 8117243013746342936596) (lf 119311374549144) (lf 119311374549144)) (lf 3227925)) (node (node (lf 83417800140907063963435012) (lf 123155906297886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 1144039658134306916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074083391570215076) (lf 7010591507102250238000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 253981) (lf 1135001672419770412) (lf 253981) (lf 253981)) (node (lf 127008023109831) (lf 140752723427366) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 118759873036376) (lf 7584211023) (lf 7584211023)) (lf 963857190736281630)) (node (node (lf 15637749925) (lf 1144013269855010868) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192777) (lf 140753059471464) (lf 62128917192777) (lf 62128917192777)) (lf 13872496543863466033208) (lf 1144027564110495822)))) (node (node (node (node (lf 548899) (lf 1026943869403299936) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 12483166266) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 990895281510514700) (lf 48933972369429) (lf 48933972369429)) (lf 14093884496544902529118)) (node (node (lf 9887652990688889487364) (lf 138546787287068) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959857203) (lf 113257751412814) (lf 3959857203) (lf 3959857203)) (node (lf 52232641437727) (lf 1153042460818767892) (lf 52232641437727) (lf 52232641437727)) (lf 3162407)) (node (node (lf 963857191877664902) (lf 8265105202209998159902) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4228243487) (lf 124803965763596) (lf 4228243487) (lf 4228243487)) (node (lf 66528037642343) (lf 8560145030894435418160) (lf 66528037642343) (lf 66528037642343)) (lf 3359083)) (node (node (lf 55528894341157) (lf 139649654702126) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 1022438074040942648) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 1153049061244076102) (lf 974947) (lf 974947)) (lf 1035923578652311559))) (node (node (node (lf 172037) (lf 927828389891653660) (lf 172037) (lf 172037)) (node (lf 130304007577765) (lf 917588) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 8117243010447808053262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304291885280)) (node (node (lf 7600842271574514024582) (lf 126451354222620) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103916265447573) (lf 1144031961552699476) (lf 103916265447573) (lf 103916265447573)) (node (lf 141302345474265) (lf 936831192174034966) (lf 141302345474265) (lf 141302345474265)) (lf 3473723)) (node (node (lf 12416393365) (lf 9372080983420424912926) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 1022431474555158548) (lf 466993) (lf 466993)) (node (lf 892971) (lf 990895284463304760) (lf 892971) (lf 892971)) (lf 3424633)) (node (node (lf 10846892702916925472774) (lf 95665565368366) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15906414733) (lf 17181728956) (lf 15906414733) (lf 15906414733)) (lf 1108019663920054450) (lf 13825531982))) (node (node (node (lf 598033) (lf 927837185984806940) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169894) (lf 126459138850916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882073) (lf 8117459183229922230286) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 1204243) (lf 783713202218582046) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 9371981935014948159574) (lf 8120639513) (lf 8120639513)) (node (lf 57731139018789) (lf 6789194543922755797030) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 2080563215) (lf 123156845821996) (lf 2080563215) (lf 2080563215)) (node (lf 1026930679425286276) (lf 124807187562532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8389501029) (lf 1153040264211398712) (lf 8389501029) (lf 8389501029)) (lf 3473791)) (node (node (lf 3288670245) (lf 12080513076) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 124808529166416) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523817079) (lf 1026922978548154426))) (node (node (node (lf 1384601) (lf 15435874332) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715618958) (lf 7896134307331279798330) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810525) (lf 7010555462912068419604) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 10604183582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819325107) (lf 1144040757646000230) (lf 12819325107) (lf 12819325107)) (node (lf 108203214782563847118798886) (lf 828759094768107568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293529)) (node (node (lf 237593) (lf 6862999539014284247086) (lf 237593) (lf 237593)) (node (lf 8486466157489772093574) (lf 103365905178672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8523735119) (lf 1044956072446328924) (lf 8523735119) (lf 8523735119)) (lf 1144001175697211422)) (node (node (lf 1400875) (lf 8486511179185817124916) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 6789068428839538032652) (lf 14027448521) (lf 14027448521)) (lf 1007675) (lf 123154228576340)))) (node (node (node (node (lf 1335429) (lf 1144039658738401380) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 13825114190) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327403610133) (lf 1153035863212032012) (lf 64327403610133) (lf 64327403610133)) (lf 115457101795695841518534718)) (node (node (lf 774698310208405636) (lf 117655797940252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 9371909873022863589454) (lf 12148170915) (lf 12148170915)) (node (lf 105785658228184424395685918) (lf 792716004097916950) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375405)) (node (node (lf 204823) (lf 1008893185466564638) (lf 204823) (lf 204823)) (node (lf 69823216607263) (lf 1022424877082640398) (lf 69823216607263) (lf 69823216607263)) (node (lf 62129454227529) (lf 1153030368069730352) (lf 62129454227529) (lf 62129454227529)) (lf 3408241)) (node (node (lf 125905424130211) (lf 837765195719196718) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564335817) (lf 124807321976894) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 990906273539784784) (lf 679987) (lf 679987)) (lf 1135002772535476270))) (node (node (node (lf 1220741) (lf 1026907583170199580) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 123159664394326) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804250415255) (lf 846773496498749454) (lf 135804250415255) (lf 135804250415255)) (lf 3162371)) (node (node (lf 5435957263) (lf 8053981212) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 125352379449428) (lf 103915996881045) (lf 103915996881045)) (node (lf 140752589652184) (lf 1044917583902130198) (lf 140752589652184) (lf 140752589652184)) (lf 3408193)) (node (node (lf 1302675) (lf 7895990184446622285868) (lf 1302675) (lf 1302675)) (node (lf 14161584323) (lf 1044959918052671508) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 8117423177522647384120) (lf 614443) (lf 614443)) (lf 3219847)) (node (node (lf 96218610196643) (lf 963865985285799982) (lf 96218610196643) (lf 96218610196643)) (node (lf 129756332327052) (lf 1022435875822960708) (lf 129756332327052) (lf 129756332327052)) (lf 8121131093) (lf 1089648))) (node (node (node (lf 79791760605869320014184452) (lf 98961684070428) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 139653278580836) (lf 105015240155303) (lf 105015240155303)) (node (lf 103971162662587912732344344) (lf 972855591146553358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293453)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (node (lf 12416614552) (lf 1144031961552978006) (lf 12416614552) (lf 12416614552)) (node (lf 134705812644037) (lf 8560118003799113007142) (lf 134705812644037) (lf 134705812644037)) (lf 3195211)) (node (node (lf 6375596047) (lf 11543707692) (lf 6375596047) (lf 6375596047)) (node (lf 56630687948871) (lf 140752723410980) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 972881985733853246) (lf 1941733) (lf 1941733)) (lf 783713205641134110)) (node (node (lf 7046832169) (lf 837768492375031860) (lf 7046832169) (lf 7046832169)) (node (lf 130855844044998) (lf 1022438076188426328) (lf 130855844044998) (lf 130855844044998)) (lf 8523800663) (lf 1135009369605242938))) (node (node (node (lf 1138699) (lf 17046683676) (lf 1138699) (lf 1138699)) (node (lf 62125695688749) (lf 963872580610719802) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718556701) (lf 7010591491709087449108) (lf 68725718556701) (lf 68725718556701)) (lf 3293463)) (node (node (lf 98966248267908) (lf 927828390294700062) (lf 98966248267908) (lf 98966248267908)) (node (lf 139100906021045) (lf 1144052852273938544) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288199) (lf 882808892869345328) (lf 135805324288199) (lf 135805324288199)) (lf 3277151)) (node (node (lf 10625756948515482959888) (lf 810743597954924590) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 5436416071) (lf 1022424879364341808) (lf 5436416071) (lf 5436416071)) (node (lf 16040911055) (lf 8117504245614475083838) (lf 16040911055) (lf 16040911055)) (lf 11543814188)) (node (node (lf 3959808043) (lf 1035926877858742324) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573265) (lf 7969660049559096819724) (lf 123709085573265) (lf 123709085573265)) (lf 1711436586065756252) (lf 138547525812308))))) (node (node (node (node (node (lf 90119) (lf 1035945571099918422) (lf 90119) (lf 90119)) (node (lf 12550774955) (lf 1144013269855305780) (lf 12550774955) (lf 12550774955)) (node (lf 5839167571) (lf 846773496364531724) (lf 5839167571) (lf 5839167571)) (lf 141304224653501)) (node (node (lf 11476770955) (lf 1135020364117164060) (lf 11476770955) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 963872582355566650) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332690001999) (lf 103364025892884) (lf 53332690001999) (lf 53332690001999)) (lf 3277089)) (node (node (lf 10256777031044749778950) (lf 927828392710619166) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138551150198964) (lf 103363489062924) (lf 138551150198964) (lf 138551150198964)) (node (lf 9076870068535266394278) (lf 103365904941104) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424613)) (node (node (lf 3422871587) (lf 117659421818926) (lf 3422871587) (lf 3422871587)) (node (lf 7047028805) (lf 124807187726392) (lf 7047028805) (lf 7047028805)) (node (lf 62129454063665) (lf 8117504250012521594950) (lf 62129454063665) (lf 62129454063665)) (lf 11677319173))) (node (node (node (lf 1335435) (lf 139646903238768) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 13825409102) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 1153049057351761932) (lf 1761367) (lf 1761367)) (lf 1153061708850118846)) (node (node (lf 113810124972175) (lf 123153356161052) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 1135020364117442638) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338137) (lf 828744801116946454) (lf 6510338137) (lf 6510338137)) (lf 3375413)) (node (node (lf 5972893717) (lf 1035914783230836766) (lf 5972893717) (lf 5972893717)) (node (lf 105015844126878) (lf 828743701940862996) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108541542600) (lf 990888681353740336) (lf 128108541542600) (lf 128108541542600)) (lf 3391859)) (node (node (lf 125906229502117) (lf 8486430111093989425198) (lf 125906229502117) (lf 125906229502117)) (node (lf 14832771269) (lf 118759873077336) (lf 14832771269) (lf 14832771269)) (node (lf 2007219) (lf 1153042465382170712) (lf 2007219) (lf 2007219)) (lf 1008905281637974068))) (node (node (node (lf 319495) (lf 783720896249823260) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 138552827412566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108004270019068054) (lf 7305739393590442262542) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3383707)) (node (node (lf 5436219409) (lf 1144052852273938460) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 8053981268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 811075) (lf 846777896021721124) (lf 811075) (lf 811075)) (lf 3195205)) (node (node (lf 1532043) (lf 9371729710346070769708) (lf 1532043) (lf 1532043)) (node (lf 55531042054213) (lf 1022431474689376278) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958115) (lf 7969885253729721565240) (lf 1958115) (lf 1958115)) (lf 3473789)) (node (node (lf 1035923583082487942) (lf 1144009971320356910) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232238784587) (lf 1022431477910601798) (lf 52232238784587) (lf 52232238784587)) (lf 7852564533) (lf 16912449543))) (node (node (node (lf 1187973) (lf 1144013269854748700) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 983152) (lf 105015105904783) (lf 105015105904783)) (node (lf 123159866687688) (lf 140747018584078) (lf 123159866687688) (lf 123159866687688)) (lf 3326223)) (node (node (lf 1220629) (lf 113260301500446) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 1135030259722158176) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074085041039229092) (lf 140748629196838) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342673)) (node (node (lf 12819095695) (lf 9371873825534146887724) (lf 12819095695) (lf 12819095695)) (node (lf 118211393151171) (lf 1022424878693253158) (lf 118211393151171) (lf 118211393151171)) (node (lf 1957999) (lf 140750777450566) (lf 1957999) (lf 1957999)) (lf 837756401169678366)) (node (node (lf 15637749927) (lf 927840487338524724) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1044959922884509788) (lf 1712209) (lf 1712209)) (lf 66527500640313) (lf 963883579015348302)))) (node (node (node (node (lf 286731) (lf 1144031961552699397) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 123157785346106) (lf 12550758563) (lf 12550758563)) (node (lf 1728707) (lf 7010591487311040937996) (lf 1728707) (lf 1728707)) (lf 1153060608667254972)) (node (node (lf 1155085) (lf 125351037141020) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 1135009369001164858) (lf 97318457376912) (lf 97318457376912)) (node (lf 53332689936415) (lf 8560145015501272629268) (lf 53332689936415) (lf 53332689936415)) (lf 3195173)) (node (node (lf 711652314142883974) (lf 86868935475230) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228341807) (lf 1022431474018287628) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 7969849220534656024624) (lf 1908841) (lf 1908841)) (lf 3457383)) (node (node (lf 11476983971) (lf 11677859886) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1022431476971077688) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 990900775981645894) (lf 974965) (lf 974965)) (lf 963865986829303854))) (node (node (node (lf 1597603) (lf 1144052852877934716) (lf 1597603) (lf 1597603)) (node (lf 103915460059277) (lf 15033172052) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 6789077437138304417806) (lf 48934106488855) (lf 48934106488855)) (lf 141304359002337)) (node (node (lf 7600770206283894702214) (lf 125351842578460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 117655261069396) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288977) (lf 103364160110614) (lf 6510288977) (lf 6510288977)) (lf 3359035)) (node (node (lf 10268893333) (lf 86869472575518) (lf 10268893333) (lf 10268893333)) (node (lf 4228325425) (lf 1022421578950361108) (lf 4228325425) (lf 4228325425)) (node (lf 128108541313192) (lf 882808893406216248) (lf 128108541313192) (lf 128108541313192)) (lf 3252619)) (node (node (lf 8412526040113556504708) (lf 963865983540953134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771213) (lf 127555966140515) (lf 14832771213) (lf 14832771213)) (node (lf 1859795) (lf 1153049062720471132) (lf 1859795) (lf 1859795)) (lf 12482723847))) (node (node (node (lf 1368199) (lf 1135001672419213340) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 15033368672) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287348821) (lf 140750105985038) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 11879456909) (lf 774706005379743774) (lf 11879456909) (lf 11879456909)) (node (lf 3825639465) (lf 1144052852273938516) (lf 3825639465) (lf 3825639465)) (node (lf 1859779) (lf 1153035864822644772) (lf 1859779) (lf 1859779)) (lf 3342661)) (node (node (lf 6241361933) (lf 113261241024556) (lf 6241361933) (lf 6241361933)) (node (lf 11953940565910847266820) (lf 1022413883442593828) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7584194661) (lf 8117540271112959230008) (lf 7584194661) (lf 7584194661)) (lf 3383707)) (node (node (lf 3288670247) (lf 117659824472116) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 140752723689542) (lf 52232238784527) (lf 52232238784527)) (lf 16443547829) (lf 17046757502))) (node (node (node (lf 1253521) (lf 14362001436) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651750) (lf 17046683768) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008925627905540248) (lf 7010501419716539875348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277077)) (node (node (lf 83418980732527781374738436) (lf 125354929586206) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819341499) (lf 1144039658134372452) (lf 12819341499) (lf 12819341499)) (node (lf 1892455) (lf 7674674293757002055728) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 6509813789) (lf 1144008871808729132) (lf 6509813789) (lf 6509813789)) (node (lf 7896134315035445444742) (lf 1022418282294476848) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584210991) (lf 1044953873423073368) (lf 7584210991) (lf 7584210991)) (lf 86870479208478)) (node (node (lf 12416589993) (lf 963869283820683316) (lf 12416589993) (lf 12416589993)) (node (lf 12396644407632502259728) (lf 6493893502061884063756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 13872496542763149099064) (lf 117653516222469)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353251962980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 12483231802) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076869) (lf 140750105968652) (lf 51133264076869) (lf 51133264076869)) (lf 14093884496544902529086)) (node (node (lf 9887652997286160605188) (lf 139646433132572) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959840803) (lf 8265105228598277226574) (lf 3959840803) (lf 3959840803)) (node (lf 69825364418591) (lf 1153049057888632852) (lf 69825364418591) (lf 69825364418591)) (lf 3211559)) (node (node (lf 963857191810515078) (lf 8486466131094915432478) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1044959917515800588) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243913) (lf 1153025970023153712) (lf 62129454243913) (lf 62129454243913)) (lf 3457387)) (node (node (lf 88253503491431971867082756) (lf 837765193840148526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399365) (lf 1044959920468590648) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 8117540284307098763344) (lf 974931) (lf 974931)) (lf 95666438012974))) (node (node (node (lf 303109) (lf 86867055984668) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 983124) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311441748119) (lf 675618015739559950) (lf 119311441748119) (lf 119311441748119)) (lf 141304291885280)) (node (node (lf 1187857) (lf 126451891093532) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 123152819290196) (lf 101716973625493) (lf 101716973625493)) (node (lf 141302345474257) (lf 1153035863883120662) (lf 141302345474257) (lf 141302345474257)) (lf 3522875)) (node (node (lf 14563877013) (lf 95669054717996) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652528) (lf 1022435872601735188) (lf 175926021652528) (lf 175926021652528)) (node (lf 909411) (lf 103366441812024) (lf 909411) (lf 909411)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 1144009971320127534) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611341) (lf 1022424880303865918) (lf 15906611341) (lf 15906611341)) (lf 2007157) (lf 1089620))) (node (node (node (lf 335897) (lf 1008901980485435420) (lf 335897) (lf 335897)) (node (lf 91277957943850287122169870) (lf 15301738596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526963769429) (lf 1153030365788028942) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 1543675923) (lf 783713204097630238) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 117655798153302) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280644) (lf 846773498109362214) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260743)) (node (node (lf 4228112407) (lf 125355869110316) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1022421580024102948) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 140749837156408) (lf 7315693613) (lf 7315693613)) (lf 3539327)) (node (node (lf 3825541157) (lf 12080578612) (lf 3825541157) (lf 3825541157)) (node (lf 131405666967751) (lf 1044959922079203408) (lf 131405666967751) (lf 131405666967751)) (lf 8121147495) (lf 102263507779642))) (node (node (node (lf 1646745) (lf 917532) (lf 1646745) (lf 1646745)) (node (lf 8781505959233624260750) (lf 927843785336537146) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 8117360107336654782484) (lf 68725987057749) (lf 68725987057749)) (lf 3211543)) (node (node (lf 83572884127876) (lf 138549069316126) (lf 83572884127876) (lf 83572884127876)) (node (lf 12819325099) (lf 9372081023002843512934) (lf 12819325099) (lf 12819325099)) (node (lf 108203214782563297027211302) (lf 8560118009296671146032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681)) (node (node (lf 794653) (lf 810743596075876398) (lf 794653) (lf 794653)) (node (lf 8486466157489704943750) (lf 855780692867924016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735087) (lf 140752253845596) (lf 8523735087) (lf 8523735087)) (lf 1144001175831429150)) (node (node (lf 3154485291) (lf 8486529193584326639668) (lf 3154485291) (lf 3154485291)) (node (lf 15101206735) (lf 846758103201513484) (lf 15101206735) (lf 15101206735)) (lf 2072701) (lf 8926396500)))) (node (node (node (node (lf 1597573) (lf 1135033558861054054) (lf 1597573) (lf 1597573)) (node (lf 11068262641749675245580) (lf 117661569302606) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132995510293) (lf 1153040261258608652) (lf 51132995510293) (lf 51132995510293)) (lf 141304358953199)) (node (node (lf 1171471) (lf 1144031961552699420) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1008919574282502222) (lf 12148170899) (lf 12148170899)) (node (lf 1843297) (lf 1153018271696814102) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 3825410071) (lf 1008893186003435550) (lf 3825410071) (lf 3825410071)) (node (lf 105015911243935) (lf 1022431474152505358) (lf 105015911243935) (lf 105015911243935)) (node (lf 66527500738601) (lf 1153035865627951152) (lf 66527500738601) (lf 66527500738601)) (lf 3441009)) (node (node (lf 99517413499043) (lf 837765196256067630) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 107764756799556) (lf 15638077641) (lf 15638077641)) (node (lf 111830139851395718072385586) (lf 1153042464845299792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1144009971790233646))) (node (node (node (lf 1351813) (lf 1035914782559158300) (lf 1351813) (lf 1351813)) (node (lf 130304812884109) (lf 125358687682646) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211661586583) (lf 7010555459613533536270) (lf 118211661586583) (lf 118211661586583)) (lf 3195139)) (node (node (lf 139277) (lf 138546787516444) (lf 139277) (lf 139277)) (node (lf 134702322458773) (lf 1144039658134208596) (lf 134702322458773) (lf 134702322458773)) (node (lf 140752589652176) (lf 140747555454998) (lf 140752589652176) (lf 140752589652176)) (lf 3473729)) (node (node (lf 12550660235) (lf 8264925065921484406828) (lf 12550660235) (lf 12550660235)) (node (lf 14161600707) (lf 140752723279892) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 855785090578890808) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375485)) (node (node (lf 127005338427555) (lf 963865985822670894) (lf 127005338427555) (lf 127005338427555)) (node (lf 129757137731724) (lf 1022438074846249028) (lf 129757137731724) (lf 129757137731724)) (lf 8121131061) (lf 983045))) (node (node (node (lf 1187975) (lf 1008905279020367900) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 15435956326) (lf 97318524477583) (lf 97318524477583)) (node (lf 103972048106303450790821912) (lf 1153040261392826382) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162383)) (node (node (lf 14161191059) (lf 810734799982854174) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 9372081014206750490710) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644005) (lf 140750106181670) (lf 134705812644005) (lf 134705812644005)) (lf 3457359)) (node (node (lf 6375858207) (lf 138550008840236) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1022413883576811558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 140750240579646) (lf 15906676909) (lf 15906676909)) (lf 810734803405406238)) (node (node (lf 7046897705) (lf 7896044232040197341236) (lf 7046897705) (lf 7046897705)) (node (lf 114363102445710) (lf 124809066037336) (lf 114363102445710) (lf 114363102445710)) (lf 7986798679) (lf 1144016568860000314))) (node (node (node (lf 1006739467) (lf 102260219002908) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 102262098264122) (lf 7583703087) (lf 7583703087)) (node (lf 1843421) (lf 7969822183543728963604) (lf 1843421) (lf 1843421)) (lf 3326231)) (node (node (lf 1237015) (lf 7896134291938117009438) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 1144052852273938552) (lf 139100906021037) (lf 139100906021037)) (node (lf 135805324288167) (lf 891816092124102704) (lf 135805324288167) (lf 135805324288167)) (lf 3318163)) (node (node (lf 1335331) (lf 810743598491795502) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 1022438073504071728) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 1153040264614051902) (lf 16040911023) (lf 16040911023)) (lf 1026915281966759980)) (node (node (lf 3959775267) (lf 1035926878395613236) (lf 3959775267) (lf 3959775267)) (node (lf 15101206729) (lf 666609716973174796) (lf 15101206729) (lf 15101206729)) (lf 1711436586065690716) (lf 139646903238740))))) (node (node (node (node (node (lf 155655) (lf 117656804786262) (lf 155655) (lf 155655)) (node (lf 11745452195) (lf 113262180548666) (lf 11745452195) (lf 11745452195)) (node (lf 1761491) (lf 7010555458514021908492) (lf 1761491) (lf 1761491)) (lf 141304224522429)) (node (node (lf 1171595) (lf 1144027563506122780) (lf 1171595) (lf 1171595)) (node (lf 97318457409704) (lf 963872582892437562) (lf 97318457409704) (lf 97318457409704)) (node (lf 69825498701911) (lf 1044938477575929876) (lf 69825498701911) (lf 69825498701911)) (lf 3293473)) (node (node (lf 118207768879251) (lf 9298086841542593069086) (lf 118207768879251) (lf 118207768879251)) (node (lf 138551150198956) (lf 124807187365900) (lf 138551150198956) (lf 138551150198956)) (node (lf 8781695141208057757862) (lf 1044938479454978096) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457381)) (node (node (lf 11208532131) (lf 123156980039726) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1022421581366280248) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510992464) (lf 936857580453101638) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 11678031918))) (node (node (node (lf 1597579) (lf 139647037456496) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 138552290541646) (lf 103915728511147) (lf 103915728511147)) (node (lf 48934106587207) (lf 5534689832924518449166) (lf 48934106587207) (lf 48934106587207)) (lf 140754603131070)) (node (node (lf 113810124955787) (lf 1135030259721961500) (lf 113810124955787) (lf 113810124955787)) (node (lf 11363716797751741530148) (lf 1144027563506466894) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510338129) (lf 1153022669743390742) (lf 6510338129) (lf 6510338129)) (lf 3424565)) (node (node (lf 466969) (lf 1035914783767707678) (lf 466969) (lf 466969)) (node (lf 139650796044462) (lf 1022418280415428628) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108541542568) (lf 1153042462697816112) (lf 128108541542568) (lf 128108541542568)) (lf 3424627)) (node (node (lf 6641602578041397330052) (lf 927837188266770478) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15906513093) (lf 124809066807384) (lf 15906513093) (lf 15906513093)) (node (lf 2023651) (lf 140751984640088) (lf 2023651) (lf 2023651)) (lf 1026919680013271092))) (node (node (node (lf 581639) (lf 11543085084) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 139652339056726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1108004270018969750) (lf 7674674275065304383502) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178761)) (node (node (lf 9731956877) (lf 6420241643651337650206) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 139646433362004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 811043) (lf 7010591500505180471332) (lf 811043) (lf 811043)) (lf 3227973)) (node (node (lf 102265185779850) (lf 98967589650476) (lf 102265185779850) (lf 102265185779850)) (node (lf 11953868501719538221060) (lf 1022435872735952918) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1958059) (lf 891813887597920312) (lf 1958059) (lf 1958059)) (lf 3506557)) (node (node (lf 1035923583015338118) (lf 102266661453876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139599) (lf 1022435875957178438) (lf 44535523139599) (lf 44535523139599)) (lf 7852433461) (lf 16912539772))) (node (node (node (lf 1253509) (lf 12482723868) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 16912449648) (lf 105015105872015) (lf 105015105872015)) (node (lf 1008925627905540248) (lf 1153049057485979662) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3178773)) (node (node (lf 46731190542357) (lf 10603888670) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357364863026) (lf 9372081019704308629600) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8707908163813707907236) (lf 1153049059096592422) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424597)) (node (node (lf 105014031999119) (lf 963864885774172204) (lf 105014031999119) (lf 105014031999119)) (node (lf 127007486173379) (lf 1022425978204897318) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584211047) (lf 140751448539216) (lf 7584211047) (lf 7584211047)) (lf 927828393717252126)) (node (node (lf 11879653541) (lf 963869282075836468) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192783) (lf 127558583386206) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164312) (lf 1144027563506122757)))) (node (node (node (node (lf 548875) (lf 1144031961552699399) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 125356808634426) (lf 12550758539) (lf 12550758539)) (node (lf 1728659) (lf 8117396131735627300876) (lf 1728659) (lf 1728659)) (lf 1139544861982818492)) (node (node (lf 80999653353768227677749252) (lf 126450682986524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 1144016568390189114) (lf 97318323159184) (lf 97318323159184)) (node (lf 69825498701855) (lf 1153035863748902932) (lf 69825498701855) (lf 69825498701855)) (lf 3227941)) (node (node (lf 7895918115861830975622) (lf 86869472346142) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 1022435872064864268) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243941) (lf 8117423173124600873008) (lf 62129454243941) (lf 62129454243941)) (lf 3260777)) (node (node (lf 8338730055520019054755) (lf 11677925422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 972878681226281016) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1153042464174211142) (lf 958547) (lf 958547)) (lf 1026916381478387758))) (node (node (node (lf 7158066364012550996100) (lf 774706000279355420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 15301640276) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 846759202847375374) (lf 52232641372183) (lf 52232641372183)) (lf 141304291885280)) (node (node (lf 7600842263877932630150) (lf 125352379449372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 117655797940308) (lf 101716973740181) (lf 101716973740181)) (node (lf 12986944728738600517712) (lf 140750106050582) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 12416393367) (lf 1134993975838375966) (lf 12416393367) (lf 12416393367)) (node (lf 516153) (lf 1022424877485293588) (lf 516153) (lf 516153)) (node (lf 128108407095464) (lf 936852088934760504) (lf 128108407095464) (lf 128108407095464)) (lf 3375481)) (node (node (lf 8412526040113757855876) (lf 1035923578652622894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906513037) (lf 127558584074344) (lf 15906513037) (lf 15906513037)) (node (lf 1859763) (lf 140753058463838) (lf 1859763) (lf 1859763)) (lf 12483354682))) (node (node (node (lf 1630343) (lf 1144008871808172060) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526426882133) (lf 1153025967741452302) (lf 66526426882133) (lf 66526426882133)) (lf 3293449)) (node (node (lf 14026940557) (lf 9297933719155262193694) (lf 14026940557) (lf 14026940557)) (node (lf 8120639541) (lf 9298167937122211463254) (lf 8120639541) (lf 8120639541)) (node (lf 1859747) (lf 1153040262869221412) (lf 1859747) (lf 1859747)) (lf 3162439)) (node (node (lf 51129237020685) (lf 11543412780) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543875) (lf 1022418281489170468) (lf 15369543875) (lf 15369543875)) (node (lf 8389533805) (lf 972878680890736696) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 3825541159) (lf 123157382692916) (lf 3825541159) (lf 3825541159)) (node (lf 52232104534031) (lf 972891875365814352) (lf 52232104534031) (lf 52232104534031)) (lf 138554908639412) (lf 102263641767994))) (node (node (node (lf 1384593) (lf 15033171996) (lf 1384593) (lf 1384593)) (node (lf 8781442908838841073806) (lf 139654889193596) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123159866572952) (lf 6789194534027151147028) (lf 123159866572952) (lf 123159866572952)) (lf 3293461)) (node (node (lf 83418980840614172431630340) (lf 126454441230366) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107379) (lf 1135033558256975974) (lf 12685107379) (lf 12685107379)) (node (lf 57731273252903) (lf 7969822198936891752496) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 6509813777) (lf 1144008871808794668) (lf 6509813777) (lf 6509813777)) (node (lf 8486430125394151096454) (lf 103365904982064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 140751985410136) (lf 8523735143) (lf 8523735143)) (lf 86870479274014)) (node (node (lf 15637815465) (lf 963869284357554228) (lf 15637815465) (lf 15637815465)) (node (lf 101553901350691461298454544) (lf 1152999579327774732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1024123) (lf 117653516222471)))) (node (node (node (node (lf 1138821) (lf 1135032459349426276) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 138550948364346) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 8117423153333391573004) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544902398014)) (node (node (lf 11610988683) (lf 1008923970718318620) (lf 11610988683) (lf 11610988683)) (node (lf 3959840787) (lf 8486466157483194499150) (lf 3959840787) (lf 3959840787)) (node (lf 69825364353055) (lf 846773497035620374) (lf 69825364353055) (lf 69825364353055)) (lf 3227943)) (node (node (lf 1253401) (lf 963857189729648670) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 140752723214348) (lf 8523341855) (lf 8523341855)) (node (lf 66527500755017) (lf 1153029268558086192) (lf 66527500755017) (lf 66527500755017)) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 7896044228741662457902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 140752723574840) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 972891875030270032) (lf 974899) (lf 974899)) (lf 95666572230702))) (node (node (node (lf 565253) (lf 963857187447488540) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 16912449620) (lf 130304812916909) (lf 130304812916909)) (node (lf 135804250415303) (lf 8559964868217642598414) (lf 135804250415303) (lf 135804250415303)) (lf 17249059040)) (node (node (lf 1140973581) (lf 1135033558256893980) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 1144037459110920276) (lf 134702591025317) (lf 134702591025317)) (node (lf 141302345441489) (lf 990874387702579222) (lf 141302345441489) (lf 141302345441489)) (lf 3350935)) (node (node (lf 14564139161) (lf 7600842279266732589100) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 1022438071625023508) (lf 4765294659) (lf 4765294659)) (node (lf 909355) (lf 1044938479991849016) (lf 909355) (lf 909355)) (lf 3473785)) (node (node (lf 10847144904496058220550) (lf 8265105211006091182126) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 129757137731780) (lf 1022425980218163268) (lf 129757137731780) (lf 129757137731780)) (lf 8389599349) (lf 14362386518))) (node (node (node (lf 598041) (lf 1035923578652311580) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 15301804132) (lf 105015240155307) (lf 105015240155307)) (node (lf 66526426865737) (lf 8117504219226196017166) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 10134659219) (lf 783713204634501150) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1135024762163953750) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 8560081975002093977638) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293511)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1022424878559035428) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389500973) (lf 1153049060304551992) (lf 8389500973) (lf 8389500973)) (lf 1089564)) (node (node (lf 7046766629) (lf 138550545711156) (lf 7046766629) (lf 7046766629)) (node (lf 114912858267791) (lf 140752723771472) (lf 114912858267791) (lf 114912858267791)) (lf 8121147479) (lf 102263641997370))) (node (node (node (lf 1646761) (lf 983068) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 927843785873408058) (lf 1450033) (lf 1450033)) (node (lf 53332555767837) (lf 1153018271562596372) (lf 53332555767837) (lf 53332555767837)) (lf 3227927)) (node (node (lf 810731505810817156) (lf 139648580960286) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221098) (lf 138546787582064) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407277777095) (lf 1153022671488221232) (lf 131407277777095) (lf 131407277777095)) (lf 3162463)) (node (node (lf 794649) (lf 7896017207143898185774) (lf 794649) (lf 794649)) (node (lf 1646665) (lf 1022421580829409328) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 17181409374) (lf 7449731119) (lf 7449731119)) (lf 783720902088310828)) (node (node (lf 3959791659) (lf 1026919678603984948) (lf 3959791659) (lf 3959791659)) (node (lf 14027448465) (lf 7010429357724455305228) (lf 14027448465) (lf 14027448465)) (lf 14020088513050675347548) (lf 9060614228)))) (node (node (node (node (lf 1138823) (lf 1144040757645852679) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786292772) (lf 125358150811726) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 990868890144440332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358953151)) (node (node (lf 81604190059559036492267526) (lf 1026943867054456860) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550824099) (lf 1035941172046774350) (lf 12550824099) (lf 12550824099)) (node (lf 53332690051161) (lf 846777895082197014) (lf 53332690051161) (lf 53332690051161)) (lf 3359023)) (node (node (lf 5972893719) (lf 9298167906335885885470) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 1044959917650018318) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642313) (lf 8117540266714912718896) (lf 66528037642313) (lf 66528037642313)) (lf 3457393)) (node (node (lf 125905692565667) (lf 927837186387722286) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 124807724630084) (lf 15638143177) (lf 15638143177)) (node (lf 2023669) (lf 140751447769168) (lf 2023669) (lf 2023669)) (lf 1144009971924451374))) (node (node (node (lf 1613957) (lf 86868935032860) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 126458199326806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804116066455) (lf 792711606051405838) (lf 135804116066455) (lf 135804116066455)) (lf 3416479)) (node (node (lf 5435957261) (lf 139646433361948) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 126451354222676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140752589619408) (lf 1153049058022850582) (lf 140752589619408) (lf 140752589619408)) (lf 3522881)) (node (node (lf 1302667) (lf 783720900679024684) (lf 1302667) (lf 1302667)) (node (lf 1017928977795809475) (lf 103364160151574) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1958125) (lf 8560145035292481929272) (lf 1958125) (lf 1958125)) (lf 3391869)) (node (node (lf 783718705347707014) (lf 9298122879135705120814) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 129757137633420) (lf 124807723860036) (lf 129757137633420) (lf 129757137633420)) (lf 8389566565) (lf 1089656))) (node (node (node (lf 1253511) (lf 1026919677798285340) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 15436021862) (lf 105015240155279) (lf 105015240155279)) (node (lf 103972048137830297584074776) (lf 990869989656068110) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211535)) (node (node (lf 1237139) (lf 8486313008707584557086) (lf 1237139) (lf 1237139)) (node (lf 12416516248) (lf 8486529217773582450784) (lf 12416516248) (lf 12416516248)) (node (lf 128108474179749) (lf 1153025969352065062) (lf 128108474179749) (lf 128108474179749)) (lf 3178833)) (node (node (lf 52228882882575) (lf 139649520484396) (lf 52228882882575) (lf 52228882882575)) (node (lf 98531217785703672605851654) (lf 1022418281623388198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2072813) (lf 140750643232836) (lf 2072813) (lf 2072813)) (lf 10603446277)) (node (node (lf 11342766245) (lf 8264979113515059462196) (lf 11342766245) (lf 11342766245)) (node (lf 130855844044942) (lf 1044959922616074328) (lf 130855844044942) (lf 130855844044942)) (lf 17114783975) (lf 1144016568994218042))) (node (node (node (lf 5033271307) (lf 1008908577555300380) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 102262635135034) (lf 7583703085) (lf 7583703085)) (node (lf 16980386013) (lf 8117396136133673811988) (lf 16980386013) (lf 16980386013)) (lf 3178785)) (node (node (lf 10256524826167014998022) (lf 8265069173412979130398) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139100905971885) (lf 1022398488668962828) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 936852088397889584) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 2617548835) (lf 102266258800686) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 1044959919931719728) (lf 7047028807) (lf 7047028807)) (node (lf 17114718415) (lf 140750239809598) (lf 17114718415) (lf 17114718415)) (lf 94566926385196)) (node (node (lf 3959775243) (lf 9371981916323250487348) (lf 3959775243) (lf 3959775243)) (node (lf 15101206673) (lf 1153002877862707212) (lf 15101206673) (lf 15101206673)) (lf 14020088513050675347548) (lf 139647037456468))))) (node (node (node (node (node (lf 548871) (lf 117656804851798) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 12482936890) (lf 12550791339) (lf 12550791339)) (node (lf 14430134467) (lf 8117360102938608271372) (lf 14430134467) (lf 14430134467)) (lf 1153060609204256988)) (node (node (lf 11476787339) (lf 117653516222492) (lf 11476787339) (lf 11476787339)) (node (lf 797232803100295312) (lf 9298122885732774887482) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332690001951) (lf 140750106034196) (lf 53332690001951) (lf 53332690001951)) (lf 3326241)) (node (node (lf 118208171548823) (lf 963857187447930910) (lf 118208171548823) (lf 118208171548823)) (node (lf 138551150149804) (lf 1022424876948422668) (lf 138551150149804) (lf 138551150149804)) (node (lf 9076843046387410583718) (lf 140750106263600) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359079)) (node (node (lf 11476967587) (lf 125356003328046) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 1022424879901212728) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510992432) (lf 1153035867104346182) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 11677319175))) (node (node (node (lf 1335443) (lf 138547391594616) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 139651802185806) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 8117234003248553295886) (lf 52232775721031) (lf 52232775721031)) (lf 140754603065534)) (node (node (lf 113811198828687) (lf 1144037459110920220) (lf 113811198828687) (lf 113811198828687)) (node (lf 11363716797751741530132) (lf 9372081009808703979598) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510321753) (lf 891816090379272214) (lf 6510321753) (lf 6510321753)) (lf 3473717)) (node (node (lf 729113) (lf 9298194927933650157598) (lf 729113) (lf 729113)) (node (lf 139650796044446) (lf 103364025933844) (lf 139650796044446) (lf 139650796044446)) (node (lf 1049465172316979368) (lf 140749300285488) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473779)) (node (node (lf 8412490009117514285188) (lf 927837188803641390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027366541) (lf 120958896332892) (lf 14027366541) (lf 14027366541)) (node (lf 2023635) (lf 1153049062452035672) (lf 2023635) (lf 2023635)) (lf 98964972896308))) (node (node (node (lf 1171591) (lf 94565516541980) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 828740403070435342) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 11879456911) (lf 94568603549726) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 138546787582036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1876195) (lf 1044938478649671716) (lf 1876195) (lf 1876195)) (lf 3260741)) (node (node (lf 1946329101) (lf 9371756731943835041836) (lf 1946329101) (lf 1946329101)) (node (lf 11953940559313576148996) (lf 124804636852246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859755) (lf 936849883871707192) (lf 1859755) (lf 1859755)) (lf 3539325)) (node (node (lf 1384489) (lf 113261777895476) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 124807858077766) (lf 52232238784583) (lf 52232238784583)) (lf 16980549861) (lf 17046741118))) (node (node (node (lf 1384581) (lf 13825064988) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 17046683760) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687640) (lf 6789077440436839301140) (lf 123159866687640) (lf 123159866687640)) (lf 3195157)) (node (node (lf 46732801187861) (lf 117658348077086) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414197357364863018) (lf 9371981942711529554020) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 9003056068993060733092) (lf 846777896827027504) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424599)) (node (node (lf 104464276177038) (lf 9371972904725949218860) (lf 104464276177038) (lf 104464276177038)) (node (lf 127008023044291) (lf 1044959919260631078) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523751535) (lf 990910677894529112) (lf 8523751535) (lf 8523751535)) (lf 86870478979102)) (node (node (lf 12416524453) (lf 1008905279020630068) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434513) (lf 17181728862) (lf 62127843434513) (lf 62127843434513)) (lf 13872496543863466164280) (lf 1144027563506122759)))) (node (node (node (node (lf 286739) (lf 1144031962157006934) (lf 286739) (lf 286739)) (node (lf 6862972516324592599178) (lf 126456320278586) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933972369477) (lf 1153022669072302092) (lf 48933972369477) (lf 48933972369477)) (lf 2089087)) (node (node (lf 9887580933094851559428) (lf 8053751836) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 963883575726997582) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 990873288190951444) (lf 69825364418639) (lf 69825364418639)) (lf 3309861)) (node (node (lf 963853893275631750) (lf 1134993975838146590) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 1022438071088152588) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755045) (lf 855780692532379696) (lf 66527500755045) (lf 66527500755045)) (lf 3309929)) (node (node (lf 1351717) (lf 138550143057966) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1022435875017654328) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 140750776680518) (lf 958515) (lf 958515)) (lf 1035923580733145134))) (node (node (node (lf 106501) (lf 10603446300) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 15435874388) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 7305586271203111387150) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249059068)) (node (node (lf 7600842271574581174406) (lf 1144039658134208540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447589) (lf 1135024762163740756) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709890961617) (lf 891795195900248086) (lf 123709890961617) (lf 123709890961617)) (lf 3440955)) (node (node (lf 14563877015) (lf 1134993975838441502) (lf 14563877015) (lf 14563877015)) (node (lf 516145) (lf 1022425976996937748) (lf 516145) (lf 516145)) (node (lf 909421) (lf 972880885953790008) (lf 909421) (lf 909421)) (lf 3408249)) (node (node (lf 1368103) (lf 95665028497454) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 17181409379) (lf 14832672909) (lf 14832672909)) (lf 1728691) (lf 13825515598))) (node (node (node (lf 335889) (lf 11677319196) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 139653010145376) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526963769431) (lf 1153029266276384782) (lf 66526963769431) (lf 66526963769431)) (lf 3326217)) (node (node (lf 14027202705) (lf 95668115193886) (lf 14027202705) (lf 14027202705)) (node (lf 8120639529) (lf 1035945570093285462) (lf 8120639529) (lf 8120639529)) (node (lf 1876069) (lf 140748494979108) (lf 1876069) (lf 1876069)) (lf 3211591)) (node (node (lf 1302559) (lf 117659287601196) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 103365099675684) (lf 15369576645) (lf 15369576645)) (node (lf 7584194605) (lf 8560262128882793775160) (lf 7584194605) (lf 7584194605)) (lf 3441023)) (node (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 1022435876628267088) (lf 52232104501263) (lf 52232104501263)) (lf 2023543) (lf 963872583899070522))) (node (node (node (lf 1646737) (lf 15301640220) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651726) (lf 927843783457488954) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1802450) (lf 846773496901402644) (lf 1802450) (lf 1802450)) (lf 3326229)) (node (node (lf 83418980840616371656237060) (lf 10604118046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12685107371) (lf 1144040757645934694) (lf 12685107371) (lf 12685107371)) (node (lf 108203214782563847118798918) (lf 8117396151526836600880) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145)) (node (node (lf 794655) (lf 98967723868206) (lf 794655) (lf 794655)) (node (lf 8486466154191170060422) (lf 124807187660848) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 120958896291932) (lf 7449927759) (lf 7449927759)) (lf 1134993976576671774)) (node (node (lf 15637881001) (lf 8412724202890844700724) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078722576) (lf 6493920523659648335884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1040507) (lf 117656804573268)))) (node (node (node (node (lf 1204357) (lf 1144039658604183652) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 139650460008506) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1153029266142167052) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544365527102)) (node (node (lf 11611021453) (lf 1035945568885194780) (lf 11611021453) (lf 11611021453)) (node (lf 12550840499) (lf 963883578008715342) (lf 12550840499) (lf 12550840499)) (node (lf 12913153249393488019486) (lf 7010555464011580047382) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309863)) (node (node (lf 1677910037) (lf 9298122870339612098590) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 103363623280654) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642341) (lf 891809489551409200) (lf 66528037642341) (lf 66528037642341)) (lf 3375473)) (node (node (lf 88255274414891845003001860) (lf 8412553062806469427246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 104466221916222) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 1153040265822011472) (lf 811059) (lf 811059)) (lf 95666438078510))) (node (node (node (lf 1155205) (lf 1008893184392282140) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 17046683732) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311441649815) (lf 1153012773601722382) (lf 119311441649815) (lf 119311441649815)) (lf 17249042656)) (node (node (lf 139279) (lf 1144040757645852700) (lf 139279) (lf 139279)) (node (lf 134702591025301) (lf 1035953265466703956) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709823844560) (lf 1153042460952985622) (lf 123709823844560) (lf 123709823844560)) (lf 3375425)) (node (node (lf 12550660243) (lf 783720898799976492) (lf 12550660243) (lf 12550660243)) (node (lf 13356277955) (lf 124804502634516) (lf 13356277955) (lf 13356277955)) (node (lf 811051) (lf 140750106329144) (lf 811051) (lf 811051)) (lf 3187075)) (node (node (lf 10847144907794660253702) (lf 8486466139891008454702) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 120960239304844) (lf 1022431477776384068) (lf 120960239304844) (lf 120960239304844)) (lf 8121131109) (lf 15301910628))) (node (node (node (lf 598057) (lf 12080021532) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 138553766936676) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426865689) (lf 1153035863346249742) (lf 66526426865689) (lf 66526426865689)) (lf 3260685)) (node (node (lf 1220755) (lf 9297942726354516951070) (lf 1220755) (lf 1220755)) (node (lf 12416614568) (lf 1144031961552912470) (lf 12416614568) (lf 12416614568)) (node (lf 130307766132901) (lf 1153018272770555942) (lf 130307766132901) (lf 130307766132901)) (lf 3342663)) (node (node (lf 4228112399) (lf 11543642156) (lf 4228112399) (lf 4228112399)) (node (lf 56630687899719) (lf 1044959919126413348) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980484325) (lf 936853188714823742) (lf 16980484325) (lf 16980484325)) (lf 1105948)) (node (node (lf 3825606697) (lf 139650057355316) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967695) (lf 990910671921840216) (lf 131405666967695) (lf 131405666967695)) (lf 8523800679) (lf 102263642062906))) (node (node (node (lf 7379454317793767374980) (lf 16912449564) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3288719405) (lf 9371873833230728282170) (lf 3288719405) (lf 3288719405)) (node (lf 68725987057693) (lf 846777894947979284) (lf 68725987057693) (lf 68725987057693)) (lf 3277079)) (node (node (lf 98966046916740) (lf 837756397747126302) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399665325) (lf 139646433427568) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407277777063) (lf 855787295105073200) (lf 131407277777063) (lf 131407277777063)) (lf 3244383)) (node (node (lf 794641) (lf 8412526041208705155118) (lf 794641) (lf 794641)) (node (lf 4899528773) (lf 855780694478536752) (lf 4899528773) (lf 4899528773)) (node (lf 17114718439) (lf 140753059151976) (lf 17114718439) (lf 17114718439)) (lf 783720902222528556)) (node (node (lf 3020251147) (lf 1026919679140855860) (lf 3020251147) (lf 3020251147)) (node (lf 123709085573321) (lf 7674512144379207122956) (lf 123709085573321) (lf 123709085573321)) (lf 1711436586065756268) (lf 138547391594580)))) (node (node (node (node (lf 1204359) (lf 138547391594608) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292748) (lf 126457662455886) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 1153042460281896972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304358887615)) (node (node (lf 81605370651179753903570950) (lf 1035951066443415580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1482805) (lf 9371981930616901648462) (lf 1482805) (lf 1482805)) (node (lf 6510338141) (lf 7305739397988488773654) (lf 6510338141) (lf 6510338141)) (lf 3457327)) (node (node (lf 204821) (lf 8486529181489698734110) (lf 204821) (lf 204821)) (node (lf 140200551866527) (lf 140752723230734) (lf 140200551866527) (lf 140200551866527)) (node (lf 66528037642281) (lf 972874282844225584) (lf 66528037642281) (lf 66528037642281)) (lf 3482023)) (node (node (lf 125906229436579) (lf 7896134300734210031662) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214667) (lf 108864268427334) (lf 5302214667) (lf 5302214667)) (node (lf 2007267) (lf 1153049061915164752) (lf 2007267) (lf 2007267)) (lf 12080685108))) (node (node (node (lf 122887) (lf 86869471903772) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 14362214486) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108004270019068102) (lf 1153018271159943182) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3514795)) (node (node (lf 401425) (lf 138546787581980) (lf 401425) (lf 401425)) (node (lf 9002857885867424759972) (lf 126451891093588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 827491) (lf 846773497975144484) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 1532063) (lf 783720901215895596) (lf 1532063) (lf 1532063)) (node (lf 1613893) (lf 1022424877619511318) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 1153025970560024632) (lf 1941731) (lf 1941731)) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 8486511175887282241582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 1044959921273897028) (lf 1695823) (lf 1695823)) (lf 8389566549) (lf 16912449541))) (node (node (node (lf 1384583) (lf 1035926877187244060) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 123709622509769) (lf 1153042460416114702) (lf 123709622509769) (lf 123709622509769)) (lf 3244303)) (node (node (lf 1466515) (lf 9297969747952281223198) (lf 1466515) (lf 1466515)) (node (lf 101716906541208) (lf 1026943867859796064) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705543946405) (lf 1153035864956862502) (lf 134705543946405) (lf 134705543946405)) (lf 3244369)) (node (node (lf 10671546511) (lf 837764094328520748) (lf 10671546511) (lf 10671546511)) (node (lf 98531217821732469624815622) (lf 103365233893414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484269) (lf 972886383780364358) (lf 16980484269) (lf 16980484269)) (lf 10604290078)) (node (node (lf 11879653543) (lf 8412553066105004310580) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416623758) (lf 140751984681048) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 17114783959) (lf 963883575726948357))) (node (node (node (lf 9597722763) (lf 102262098051100) (lf 9597722763) (lf 9597722763)) (node (lf 7583703081) (lf 1144016568389894202) (lf 7583703081) (lf 7583703081)) (node (lf 2072797) (lf 1153022669609173012) (lf 2072797) (lf 2072797)) (lf 3211553)) (node (node (lf 84023517438318590189256710) (lf 8486430102297896402974) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916332548268) (lf 1022407284762116108) (lf 103916332548268) (lf 103916332548268)) (node (lf 135805189808295) (lf 972880885416919088) (lf 135805189808295) (lf 135805189808295)) (lf 3490145)) (node (node (lf 2885984291) (lf 113261375242286) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 140752723509296) (lf 5436416069) (lf 5436416069)) (node (lf 17114718383) (lf 1153030369411907652) (lf 17114718383) (lf 17114718383)) (lf 94566926450732)) (node (node (lf 11745468587) (lf 98964100481076) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229322158224) (lf 8117243009348296425484) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1711436585663037532) (lf 1008923973335646294))))))
set_option maxRecDepth 524288 in
private def p23276 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166a327c7270b351936390859a87431b641d040598c9e0162323c64d00b1191632380588c77191402c40138c76004a719c565098238ca31fc5ef0c7d0ba62f882e885cb17c417245fd8bda17f230cc5ef0c31135625f84d49cef012473b4e53808e394a731c04d1cc539262bf8e489bff07746ff4e018096380204cc0cb01311c462638710858f01341634e37840638da231c04908c538b62b88e2c9bef07746fb40f1807203c26f3c0811bcd06f602581bc837f012c0df41c1809607020e2c04b03890dbe026836e86e701341b9436d809a0db21b5c04d06d50dc602683708387012c0e141a78076069a0c6c4cd03190cf6265833c81ef00e407b40f3807203ca056c047015902c602380b08a1313242844dcf8072373a086c0490219043e024810e82270124089411180920442057c047015d02a602380a88157011c05540f5807203d2085c049021503e601c80f889c7131c27144e7898e139a283c4c90a0d141626485048a0713242814501899214020d2c03b034906b601d81ac835300ec0d441ab807606aa1a8c03d06a1139626384e489d3131c2744e97993605546934e9588f611ba31cc63900253a4e13b89569aab0cc46aa40878152021c2a44ce599ca160c66f496994ca09ec4c7494192d209ec13e894092d3270413b896886770dbc265833b0b6110262038409005938f669b83311a0d33762b684f0991f154c0c8821c991301342204c1d8662354a60acc4d049633725fdcc15028e322216ac13505a9247648e814902962fea48ecc8f028e3072420c84102d205bc4524841923a05cc42045f78bda17da701c5bd0aa2382a34dc71f0d3517e62f685f89b7707e46dd45f78bee184e70186128db71c7c36d47058e8e190419946a78bda38f42fb42a5854a1c1438f86a69d231a7c358469d8e961a72747c19116a13a360e48b669cf7016473d80928d6f371c35b4e8b8e3e1c12744c56d09dd1926395864900b11a1e37181790d6a1a1a743c3ed1033206402c4e6980b239a40c94e858b7a154425f82c3031e13542fb87038e061ccc3a04e83825a01da740c259037d39fe37486718e6e19c2391c73f0e46166a738c1791ce219d273ec6eb0ccf1ce43334e7b8ca6191a73cc0d301fd39de097810a9ceb0a444ea47258e661c942cd465b8e6e196a739c1790ddb1bb4738c72b0d0139be1878a148ca71ce43294e6d808219cc07f4e6b80b20654734c68b0c8d2066324872b0dbd1a36395868c902f205c40c80769ccf032403b4db39b660cca732c13500ed398e202833b06d539860e881929cbf15f471cc6290e93169c23745fb8aaa17ea385c57f1c711b9e39986e68d7f033c03b46b38d7e1aca355c71f0e15184e3a486ab05c717bc309859505c539766e3873a9cb706bc2c3827504d5396603a828c9caf38bc2a44e558bae15b43084e53818e02aa728c35909dd393e28685869c9b07ac16f4e4b872e01da325c64b00b1392618e86269c8f13f429447138ace184229dc7130a7539162d0846e9c87177c3104e4186b2363a39ec40b005918f631e873c9c7f029c1ee46ff840e0c742bf82f50b5218a230bc5ef0c2d18fe2b8861688cf18fc37f446381ba044a218c44b08610a26231807308cd0a16144806d050911162f685fa888311142d384408beb17bc2fa8e3d9c2a38ee2f785d70ada184a279c4c109e517fe2df85fe9c730c74311471183c6077427146438c861c4429d4e3785f6157c11f4e3584fa161a719c50d09e138c6384874e9c5f132c266802c9c5b176424786109c5712042ae860a9c53161c713c73d0e7e1c62712cdb10e2d388e2a78e130b0e1a743a587169c4315846f94e1f87c60f7270ec5671c3717bc3094e19898e171c2ab84e29c2f081c1374e159c061d22384c7330e11384e0f9827904a13846065828a9c1f1c1c321873b1c1b1534705c5ed0bed38162a1853d1c0918462f786109c130f8c2c24e0788e211ba702c5c709c5380e3a5873a8d3f1c7c34f4e01837a15ec0e04dff809606f42bd8dda8d530164354864b8e2a192a163c33706d90af615e85a3058d026601b8233013137f633387390cfd036606d80d90b6137ee14b82f49bf300e409880769bef06140d34df583be077411f4df3840615226f5c04b1bd537c602581e100ed37be191857f064d002e005800103a6064a078c0d7026203c26f6c1ff0ac215226f5c1c100560dba6f4c04d072201da6f3c2371bb9379615782d49bc7035c15980f09bc337742b0823e9bbf0bac0a24ddd806e0262345c7390d15375e0258dd69bb7077402581850381376612c8dd49baf070400c80769bab012c0ef81c280070034001800100b20d6c32286cd8e6e1b326e9c5570b8e18226e8c39b00ed373e06a80f69b9b01ac2324dcb8b020f826e4c139027a00b26e3c74b0d551bf637e84ac9b8b0a5c16244e1898e13826e1c5410c191af60fa82e68c83190435e46fd9b621bf26dec5fb0a620b8a6dcc34d00591ab62f78dbd0c861cec6dc86ad0c7a1d3430a86170b1614bc2fb4db985ca163c6dc4dc18e9a36fe39f86ac9b7b17bc355874905ca165430a4dbb85220b8a6dcc2e70a6217da36ec3970a550b6632d87370db90b5e16c807105ad36de22785d50b760b342f44db584ee15cc18983330c2636ce35b8db18e961d226d7c40508dd149603580710519148e29180750a49) (q (ReplayFast.packedGroup 6 0x1b14627852b18ca0e0c6da80070f2214341a34651819a01bc01f809d0cbe197432980931842127c60f83a3182e00d432483830a56308a048ce9f1d0a108c24d80911f2e349c2518d2107320ffc05980c9019a30fc604816f02ea05cc03d808f0caa194433a865b013e0f3c68c84370206326a048ce9f1d0a3b840484e7781ba39da7cfc1950a1a06d27cec0d501e538a62a68e28812302447cccd27094a346a048c17702e605d40b7828504220244145807500e2071c0f681e503be0fa42528d9f1996337c01980431aca08cc7cc8c19015a009403c836d011a361c32a8f9b86fa19221f4c21102ee05cc0ba8d9d19c60fa40218db51aea08cc610409180de01ac06580c71f3236746108c6307ca01ec048809e9f33108c25284a31832315c6cb807b011a195432886750cb6027c1e78d8706da10dc0148cb30e5603cc6464f97819e0ffc7cac07505153e4e2a68f918b82382a7c7c55f0b9218327c6c3ad0a913e2e0f78f209f13048c069842b02013e1e1ea80ac9f0b1a440d9446588ca0fcc1b54f8381a603aa7c0c36b07f211aa7bfc4af08c90aee0f4802701b20aec26dc4db03513df60ee81bc9ef713742964f7987aa0dc2336c4af08d9196602a805100ae064c347866d0cb23dde074800901193dd621b810e9ee7035c0794f7189ba0d42048cf6b01211be633086f89edf1a3c3364f6d80f6027c0478f6b8ca619727b4c55b0a9208a42714f6781d23cc407f4f6589b20d427b1c07f018a02aa171cdb11b8e0b8a7b0c5f10b2214ec358875105c516462c885971ebf386c7aecdc105d13d6e0f281a89c5338a42fe4f5983ce069a7abc5bf08e617e2725c03d1c953a1e1c284ab01823a1a7aac6e50bcd3d4e2978e1a9ea316541744f4f82620ac416f4f4d870a2f4a7a5c68f0c8d3d26039807505b93d060368f409e8f10142214f45825a0b72501cf45140617145644f458b7216ec4f444098812110a7a1c5d71c7638c43944f4180d60b7279fc1f904a53cf603982dc9bc70e2c6f14f3b8402152279cc6e50e9d3cde09980f89e6b38542224f3381d23cc633386729e5f15e42a44f2d81ce0a9a795c5b50bf13ca614882e495a701ac1454ac395862aac2298ad29587113c2258ac28c13157c17d86089e4f157c3044f25831e1352791c5790bc20da42804f21873a14b22e1c1910b86135278fc5c90c113c762e987249e37172c2d84f1983fe152278bc57f063a18a278ac4cf068d3c4e2fe8e150c293c461f98ee58af23b92787c5591e1b172c2704ead8b823ab2785c44d08393c26095810a9e0f068c2714f058a16140a781c64d0e7510c620184309e0304bc0884eff83c2070a77ec50b09c5395e0a1814105e6395a77dc29705813b8e24a8ee29df3068c2ad84e89def01ac2364ef58ab20d42779c2f90c193bc617583269ddf080c17a4eed8aa216f42fe4eeb840637ea774c0831bb93b9e1f9847b09753b961b483d89dc70c5431f4ee18bba15dc31045558aaa382a76cc50b06a61402283c5010a0e14f42bd87111db206f276fc50b1dbb11242f24edb9c2a382a76cc18509c53b5e19b836a9dab382c72e82e49d4712047514ed383c606f2768c5570b8e181a767c7370bca3b36383872c869f15641a784e09d970b2415f4ea78aae3a9a764c08501513b1e31e872e9d8b11e44394ec381ba3b06096810a9d7f04d42354ebd826a11b275dc1ef0a4d3ae62db850f0bcd3ade0f7852a9d6b191c34b81b09d67081c17a4eb18d7a255a757cc1d1a4d3ab62aa85fc9d57076c0e687329d53004c32e4ea78b8e1382752c47d0c0d3a8e2ae86069d4302140554e9f8afe390a74ec57f0c4d3a6e2ae847f0c0d23be477816910e53a260fc8e889d3311f42374e898bfa397417340af819202ba742c57d1c853a0604280b09cf707940d64e7983da149a730c0dd021539462dc84530bc9388e0fc82e89c2707b42954de5818e02ba6f1c33706dd377e2be86209b7b18e431d4dbb889a17926dac02f1cf533762f68e848e9717b46de4087808e021a39fc2791c451ce62f78db48e6f176c728473389823372398c5f11b751cae0208e788e531304744472780963a0235ec5f10d791c860198e608bf717b42fd471f8ad6384a38ec1311bc51c560f38de48e1f02046ef42e78be20b9a269c4bf09a503a601880e889df13042774195806606520cbc033032d064e0198192868f00d41a34345806a0d121a4c035069102460178090811b00bc046408f805e023a049c02f01250406020810081ff010407f41038082040a07ec04101f903b601880ec813b00fc04e409f807e027a050c03f014106ce02181b2836b010c0da41b1808606c2077c03101dd0d2e01a834a836f010c0db40eb806203aa1aec04506b90d7e022835e86b701141ad4361808a0d8230ac5ef0c2913c626084f08e031cfc380464d8e961932383c74b0e0d1b1e38a86c68caf1c5432b470d8e2a1c32330c7150cc11b8638a86e08da71c5436946c58e561b1234ac72b0d2919d639586748cd31cac33446d18e561b4229dc71f0a751bee38f871c8dcb1ccc39846a58e661a92365c7330dc91ad635a86ca8de71ad437946e38d6a1b8a36bc6b50dad1bd637d870e8d431bec35046978df61a5a347c6fb0d1d0e8639c83a080271ce400946c38e721b0a31cc7370c711b6639b86f48d231cdc348459b8e52) (ReplayFast.packedGroup 6 0xcc45be4b7b969a13445c34b3597220cc45bd4b0f9f7a2c3c0a38f3716693ef60a581491e6e2bf2450c89f0a1a22825e3c13d178d3eee0f381a8978f04e47174b7f972a0cc45bf4b47978e2f6c2158b469f732f8c0a4814b16722c4c7dbc0d7010238ba7dac5ab08dd3ece3a68dbf1e513ec61ce8f609f5f0e6c06783fe9f5b171c3064fab8ace174470d48518b962142723c3911c8d3dd60978f749c8f078c7234fa9866e0d427d3c4df06a110f627f81c0887710ec21e85b09f4b07840e04fa381aa04ac087429d830a0692105c29d04160bd27d0c5091da614027cfc4e903d21382627c5b7189d3e16105873d08dd3db60f381ac9ec304bc236473789821cda7aac6371d093d2e2aa8e271b013cbe2fe8ec70bc93b3e2b484c10a223b3a383c7070e753c963a186fb0b093c1e035810a9db73b6c70d4eff86d2178421f4ecd9db61842765c5170bc93afe2ae8e6b88fe1832380c7010bc938d62f28ecd09dd37ae70d853505d1376635286e50e4a0a9c20885e89bab179c6e2c6e50e35369e13e821c9b2f17842804d818a9e38d2327c53b0c9d354e0f481ac8db7159c1878f6087a30d64716848f0ea21b6c1e846b78d6e0cca6a8c27d0665352628582750b0d20b62b385d10a2e20b470d4ce587e60ed2670c7510e9e3a2c37284d50bce063c7654cdf8b520afa47dc8fb0ea1333e14b8dc5057e04c40794ccd8a9a1112665cf550e9d316e28b84d50e02179a627c51709a51c06380872e98433a2c7924c1d9b62386a60dc477088923ee37d858690a3156c783482d9c4a1612204c4730bfd04160138021020a10223c8c36f1e5e0daa350c07f018a37747b180a90d1b16046f646638dae198a344c57b04d51a1e20b80d301d919ee1d985488ca3030434383ea8a3313b40d944f986a215642a4448b805e02f431d43e989f210d41b743df8a820eea141c6d70cf5096620b817b866a0d120bbc5770c5105d632386a105050446189830b142d001e088817500e601d40038d2705ba3072003c17500ea01cc037811102de001c145828d0afe215416e86271aa6096467181cd11ce23c41f4844f073236920bac111000e3b8424d81751b3a12ac6d2822508d636b46a8807100d604d4693828b051a354c2bf81db0c4e09641f44175822205dc0b9817517ce001c770849b02f6349c0678e1307fe36b42be86271bb2338c245807103ca11ac6678da5094e0e246d483a907be1524108825505090f7e0e7804317ce0f7c1238db518b63082245c28b1bda0a321efc043006605f462781b30d221a2431d8519032905ee088817702ea001c770827b04fe09f460e8eb71aea36b416b829f055e333c01983df19c607846f581c11b1e05ec022837d1e961c821efc04302fa1c846278f850d110896666852a8223001c0888225094a128c328849f066205cc0ba816f04fa0a0413f8ee109360f7c1ff848b0afa377c42a85a51bda20b2328c49b0f223afc6cb448b89361a34038846b0ca23bfc75b848a8d1b126c0e1852b0512122e6d38ce11b46010c1d583a3183636041c18db487bf126c036806b08d60b743284225822201cc03a885100ea01cc088839905ba0cc43284111800e044424183e509160f7c112885511cd0f7e08883bf000e3b8424d837107be0ffc06780c91a320f3c61f43df82220f941df80070936346c6c3817302ee128c24f83cf18ae031c6ea80ad05160a146728079038e07b40f281df042230640468d9f1996337c3468654844b01bc03a828b1a36128c1cc8d208223001c24d822502de1294251849f19ca15fc31086270b4a04441ef846b1a92095429282331f1a3592088c57f0c421694313811107bf34846cb82551f19044642a8073022215fc1cc838f1a36361c6598dd5085a0f7c47d4ce599ca39ac037807507320a2c68d4e6b88d601c4035828b1a9334941d58d1a99cb34846cb8be118b53336038846a98b70a147cb82270afa3e32112c177044a3392569c07115a52c7e07e800f036108966668007093605bc0b984a50946127c6a48f6d163e315c62d8c5f044a312a6a4cb151832306c60f8c13044b033c1cc83ff075215f42a4846b044a1492666c49b1baa0a146668b15094a304c60c8235044a3e5c2be8548999b05cc666468d8d1a1a540be8f9e999b031c6ea828b00ea001c770849b02ea12942518ccd1a9137562bf825d0c4d352670983ff06e2365c6cf8d8708d601141be81350a4a352410881db1b69333601780c71dc215f4313825d1baa0a14145821100ea01c40e381ed03ca024c2358ccd0caa33846d3817d0d1a010c0ca85190c913396003849b09460a2469048558afe0c8431348438a7a0eea048c4831b49001e048827d050209fc13d8e9f1dc2001c421817502e61e440f081ef03ce339442a8d519b3a160c6d64855808612946cf8ccb02fa2154627c0330a2614347354c178d2206c2421c007012209ec74f8e8502e61e4460b88431b39305e25284a31b2e2fb609a82dc90a30b743c8484387ca21423c8c3311a92129460e40079d0a126c36280068e2b101421f46c580ea01b41ff400781220cc40b9817502de126c742827d050209fc13d82751c86151429e8e9f000e0ffc1c6839908823d1460e865189463542003cee100d60334003865100f6303c60988430e2a0902003c0cd019201bc6318bed093e024c62f86550746))) (q (ReplayFast.packedGroup 6 0x36467d82d7053e0a6c21e80db18de13fc1628f71056d13fe06d8c6f087a0b5c14f80d919f6037464a81c70052172c81b82b799f2014c27f40db887a0b5c14d81c7004e2dbc06d82b7202616c4669817b89f60702029c0530d0e105c33586c702f510f60e380271a0a075465f843d034e158406e8c9501b233ec16b80271a0a075465f81c7039e334c0de8e01056631bc21e81a7207233fc0ff8243204a037464a842b00ae014c0278b6f0dda19ec68044ff97da33fa21ecd0503aa32fc16b81a3038e0b7401380d9038e34140e78cd3038213ac16b80dd03aa32fc1598c6f053e33ec64a805700a6013c068806b026a33fc215843d1806051c07486650cd61b3432b901506bd10f60108ddc855713f40e040d9838e009c5b7903919fe0aac06c8c6f05ae0a7c14d82c5087a34140e78cd3038213fc81dc0e10b6110f606e8c9500ae014c06880291ee233e420b86870cca19bc33886f3087a2c840b78458887b037464a82db8852340a06cc1c7004e2dbc09880d905b6404c21e8cd285570b5c2d0859d16de0aac2e58cbf039207546698e471a0940e60e38bec82f7015c0bd5037872e0d4281ac135073a11a2819c0ab187140c60a8902f81ba3252816c5df1fe93cc61bc835a93ef045c79889f6a05701ec814c0b5013d409e1c7836aa04b2dbc0a781510d4230e2811c0d31bf9408606e810ea03f01b416e8e3ca03b10b41ad501b896a341a3b9c0d51ee91dc63b9877100ed40662be8626a02f07bc16f5015801a023a809c1cd0392339c1598cbea02302046f04fe981ae3fa27cdc0451f35403e00b801f00ed0ad606c80f285570ad415585b0a01b0de41e383ea9d4b194c752500b8012023a804c52503fe2b4a803c2ab0351401607a82ad056e16c2801c155164140062bc850281e30ac40784083810615227ffc3cb02b2027a7b8c3971ee10a76127809c83bb077414e4fdf80623f7a7fec03102460e147ef435d866a13b41ae4ffb82c63b227fcc0c51bb93fde1eb85489feb15f43144ff386161cc27c7c5b51c150b8e18781f505c5098617e8f8e84af095c13085489fe30dd43608258844310ac07f421b843614c41104f7b872e3dea376c4a7029210540bc86ed08b13fbe0be80430c8a191c3458697032609dc0d84fed8d2e06d27f5c0eb1cfa11627f4c13301e537360378dcc9fcf07240be81969e633cc40754dfd829205e46fe80ea9ba3033c6e84f1587363c542934fe5856e03c25f2cbdd09462f927f1c0851c5d2286450889c96532ca45c14ab78a222ada7dfc11713ef034c07e49f5873211b24f9c4c7099227cc4fb851113e93a367df8bbf06fe2f4a5a4cb491d1a2d5a7f0c127023e2cca7efc64b0cd603aa7eec0c500fe02a23d0c55f0b3e1e847354861975a2e0c59488609f3b151c2d684c7099a167c121823f1f6e3e727ebcb8306622dba7adc4c7099a3d6a7e9c13308d93f4679e84469f8f0e541a84f9d858206a279ec12b1f3927ee1908628911322244fd4b2996520a8c5a84b7b8992131c0f78f3d0a51218626384c916f621825a4c1d5039e2d227e2c03500662d527dfc38707062eda734c17d1cd13eee0988f729eef02ec0608b0a9d4b199c7bb4df5818e09741454bdb960a051c5944bd985661e8a5e8c131172b07ac16e4b9180fe02b25bfcdf503812d6e32486df07d52c3e5878b7d03962d9a587c1d9039e2d6a570cae1179e128c5e84ae1895612945ed4adf8cee03fa55cc89f17d127fe036806b05bd27c6039807505bd20b62a5882c913f131c264889e8f431e842cf855f1f7e3a9245ccab90a1a2afa455c0ff1cfe1162454c0d701ed227e45c88ab1117144428b88a8911314344ff485b816a192a408c2cd10e91e8617e82d70f411e8e26384cd1f751e867e3888b0f42216c40882fd09921e8c3028b951e6e22244f882cd1602051c5924889898e2b7a42dc4c70992227c287889c8f472c3c3d1814b161a178c58047a39722178c5ec47a190223f344458fc705fa157c5898ae111122e4c1668be90f461e8442d8b358c0a3ee2444c1eb1e9e0b7c59c8073026a051c5ee8fc9177e105c4444ae18a8e131c26682411f763ef2408cfcd11163f1c17e823305ae20424f7cadf13de2b7256fc50f0a222b7a408c4c916fe3ef43028b351022143c4f7c51715c1204626389ef113a204416681491f6e2c92445c4c70992148c4454b7b90be143c42e4b21823203fa458c6c70ced222e7e3888b0c0a3f4a445c2fd098e13347e888b107323f1c2368071035204d479b84cb06a2157c7e28b2116f62e1c5928b91083605244454fc596722efc7e28fd717c52c8626584c706a20ef41198fd9059a2c8459a4fd986622de2590cfd706622c827ebc41b02922162458cfc71fb23f344588fd71fb718145f44fd99f8e131c26488b10a462f727ebc4a717c53f565f48b9597c2178c5ca4fd19f8e3f4426484c70a463f4e4588be89fa33f1c3028fcd1fa222c67e981731157131c26488b10a1e22aa7e9c4c70992144428b817311513f465f184a917a53f3e05183dc9f9b131c26485229f972f0420b8be09f93131c26583509f8f3ed43028fc7098e132429188b917d13f1e0b98a4a9f6f00e47db4fc596ae2ce41518b929173131c26488ad915a22e428688b29577131c2648abb158a14345604fc38e9a3f066df82e49f7f18147da4fbd9726) (q (ReplayFast.packedGroup 6 0x129402081550167192c34181788127024c67d838f0022008400f8017005202cc06483d500ee0dac1b680ad026a10d42bd8ce70a0609941968cf6816731bc0498cfb071e01f40088d05003e005c61c80b300ee406c61c80b7007e31bc09a8ce7025e325406f80e10052340c0bd838f0062014c0688b6f0512108c21a90030b6219cc33b86670c9603a41c182a319f23e9c65f40b387fa02cc64a80cd180601ec03580b7206200a4681817b071e03440d483bf06d6108c12290028353027c32f86751b9a108c39540b380d60e3c01484371f01024e8178c6f012633f40bd839900fa0044682805301a2007c00b802716de036410a80b3017602dc03b8c0301fa30e409a86790ce6339c34b866701d20a7c1518cbf075a06941148ff71722091c7c682670351085606c8c6f002234141be804500fa00c402980d1036f18ec33880fc82f7051c0a48c0307563402049c17b012506a666984ed036d05ee817814f008a0044682837d18de00c403e8053018218ec33882188127011402980111a0a0df403e8c6f00620304325866b1f361954340817b025e04d464a8ce7035233e40498147029208546014093818201f463780d1004e03a414f82a3197e0694108809318060ebc8128d01095205e20d4cc6f006201140088d0506fa014c03e80c10c8a1b0c0d4417b98de00c402280111a0a0df4029807d01821914361817b201e0e5467c81a9866a0d1c0228053002234141be807d18de00c4060864b0cd618ec36680d1004e2dbc26784d1197e06a40d3829f01d2051c0a48c031a021a8421e8c39079238041ae8cd282f7011402980111a0a0df403e8c6f0062030431d86711f361a04037846d01ba32540bd816904330a6c395417b893605e406cc1551a0501f66378117205d0046637811f00fa03640bd8cbf18de007c00b801119fe0e7410c807708d202cc0628423187240c4122872b205d0916338867d02f208f624d846c843304bc09a8c9519ce0a8c06880e90cca19c4376401180fa0364637805301a2086407586650cd61a44363823d19f20e0412c834b068a33ec26780110722391c2948cd309d606d211ec0d10432118402983a719fa03047fe4219882e105467c8215875e340203ecc6f01b2300c03e80d101ba325408b80eb0cca19c408b868680fb118406c817b197e31bc018805301a200a45b88b6d16de08f467f8123082e106420a841119f234041cb835109b20e8c67e80bd070a192c32286491b6a19ac32986df04320854074808f054201f407080df0b62173c255864f07de15a41f5423d81b205ec65f8c6f205e045c068823d01d20a7c1518ce7026a405a11ec8b10cc903968018d0281b331bc06c80e50062014c06881470292300c68080dd048a3254020902501da33fc1d78cf9075633f41bf864b0cee2c842119035051212c471e40ed882e0ebc67c40d982f632fc63780d901ba32540a381491806340411e8cff048a03b41c2838119fa0e8c67c40ed822e0104018805301a2192c33580ed053e0a8c16b8ce6848b03041d58cfc847b045c068823d0d0e04d43398ce70cce0a8c076423da01e11b4258901e844308f42a0824481b340bc1ce8cff02460e5c67c839119f60cd41cd8cfd00de0344010842b01b21b343388f3104420efc1e482ba82f705ec8174461804e01140218cfb0556334a141c417083633fc3368d0082f731bc02980d1004200a408b828319f60e440bd8cf909ae0dfc67e8d030cba1a1c33c869708c230e41ea836d015a13ac27e8247036e334a230c117070233fc068802906fe33f468183910cba1a1c33983e9004e2dbc32b8c03075a11841e985490452038406f81a51e36069a230c0171bd20e4401484608caf01ec32b465d82aa0dfc67e8051022e03240668c391806051c03d86570cfe19743398179013e120c8014657828e0144329808e89af0a0c67d8c6f022e0104018805309ae195c059863b116319c43434657822e01040188053002e00a46f486870cee195c325468781a2340c0aa80fc8caf0e4406080b719fa30e41ea846186d611841ff44d7850633ec0bd8cf918de009c67f86570d0e069445884d7099e105c1c88117008200c402980d1004200a45b7834b0d821b0c33886451e2a08a43c8842302013c566018243017a02d40ff8cfd1f0e30e2458c417022e0104018805301a202cc31d8fdf0ce2051c60186eda04a03f2343c657099e31bc0bd8cf9082e045c14f86870cd61b1c1a5465782f633e4637811701a2009c0d4829f0d0e199433882db02010aee0a7903285070a0c1bb817b19f10a0e6378117006205ec67c8283053710b46814283866a010402980d102020a0c339867709d61b0c32580c11e2a33f2141c10105060d7a0bdc0291ee103661cb8ff119f1014e01381c700ae037464a80d919ce074c0ed8cbf1a0a0a6c1c8839d072e33ec67f8cf902f631bc029829f0352133c32b417b81b2339c0ed8d0503a632fc0e68cd3038e009c5b7817a8537036467381db1a0a074c65f81cd19a6071c0138b6f053605ee0bd82ba8537036467381cd19a6071c013829b0381195e20b83351f1222c41a4429b81b2339c0e98cbf03b634140e68cd3004e071c14d84fb09b62dbc27fc0df20750a6e06c8ce703b634140e3829b0582172c296443d845219ea15bc4f70a55036e14f82d681b3037464a81c70052) (ReplayFast.packedGroup 6 0x181482280238e92081c17d82f90aae171c263819900de01d4821828d004615242c0857b015609a46ff86dd1c09066610382fb05f2155c82485810af60bb415b8711031a066466982691a0a0a34067884299a73c6c75080c910851c462ab85c71bfe1c4482342b78af6155c2e384c7200a0adc669803d04d2011c2d884ff02861cf2824c4c70a91394e1358e5304e5334e2e385572086384c6698e04a08f14ac702504591ea0c444c84f9f9f3e14ac27042b783ba0adc7025043a00a01d41cb81a509c540f681e9041827e18bc37f903ea07b0c24317813f207a40c481f4d4b889a352a81ec13f207a40fe4798311131d087e2a7821ea07b18bc81dc30912b6299413e81771e2e297c2e785df203d40e62f39033859a2752818c2030ab605dc2bf8f170b3a408c1358ddb205f1c44812c4e30dbb1b7427450238ab608b427184e9072e384a80fc56514d2256c52185b90a22153c22685871b8a179280dc2dd0585405e0d08ddb04d640561399013818e0a32807ca6514d2297c52182678b72099a803cdc51b0136e60cf8db8a00b13a47cf81a4a00317442ec8aac9c7f160471f4fff9b02190c38b49f7890227da610c5170b6e152c47d8fab04ea1d44610823e99bf167466f4ffd940e0c3c51b4d498af609ac6a485029ff3081c6fd4ff784f623ea051c0a307b5043606a810c9fe3145c2304ed59c061cec6e38db10b7a154476a82e70b2a14d470d4feb8aa216f426a44618ad611827f2c40b08dd3f7e01d80670072019416e82bc9f5b066c0c64fa98b5615227d3c5171f43332c7d54f9d93e207bc29648fb8ace152c7d5851711f53e4613b81f3191d37f639d85351bf9393e13d8e4e9f13101474a4dd59baa161a7c3cf391f551cc67c88e5d0e612ade28b8ab68cd7047c335441982ae10627c2c1192045014e1c580529f0704c4802420d841a3e127c0c53f1f3911961c684649efb0e341ff4f69898e3da2743c1271d0d0cee026833a9e1301ac7b944d78a9a135a230c54d08c109662e88258820b0194082459181aa3c221e8c57107a108961ce82248a6714cc2c8473f8ad61cfa73ec5771cf919b6090866c869711fc1a54f7b81723ffa1aec38306b90ade0f182b68a33073c28c4eb98ba63ae2682c0cb1a090f4e1c883d285b70be416d44db83d2136a7b2c1e7200d3cc60f48f7a8557078c1554f1f8bbe3c5a627c54b189d1cde2b787369d57175c75547338bae1cca395c1170e551ca62eb87288e4f077c393471d80721c72379c0c50de53c6e03f8ff89e2b0e2c7d44b91818a2e42786c3951f9105de2ee81769df3172c77c4ed787163b5a6ffc1851bfd0b1e1c582c69bef00ec6fb4ecf8b02029c1394e7d8bba3e82700c27b1c0139960a88155188d1c1613d87051f25391e0918fea9c030c2c35b8ff29bfb371c1744de985fa3c7a6e8c47f04c114c629785311ebd37361ce846c9b8707ac7324d898af61412682c1e5045e0a32669c1e5034922c609888b0997f037c1a84c59870a030c31d4b71873211a24fbc55d0c1922c67f282b48de701fc7b1858101511bb60af86ed0b023b22376c15f1d411b5e0d28f0d034d1b1e0f58ad305b91a1e06582828d03031c76442d9816a01ec1e584a51ffe0b641f546798a8a0f82336c2a301dd19ae20d8dfc8cbb14f42a2823e8caf07b46e8464f8112152227ac14f02890f4e27a83d306d9188e0c28f7c8a83050401644f98afe0c84311408784ae031c04344d784fa1554267ce270b11118613d858688b7132c26485ab0b4a10fc21ec38d06d910d62bf86210b4a152220cc0b70cbe0c4c05042718cb619c404f800901f909a6138854504d110462b5825287d315f42bf857713450d2e2ae846f0b4218321a2c5571f590b6e6fd85c91b8508a611483b48577103423742a1833a063214dc02500520512141c0811bb9099e2ed844d1d9d09662da8ecc848b31646ca83c91b1108a62b08ddd076d08660c88cbe836f034c4fb41a9822e3e0a0bdc64b02db1bbc22e40e587b6378c2bc83dc80a70cdc27c4011a05e014c0088075084601c4072846919fd03b61b5900106dd039616d805281c301ec05a808e81bf156427140d984521522049c3c71e61014e020805301a200a408c80e101be035c637803101b233f406080930c9619dc07240d981ae31bc08c80d101b205ec59086730ce2199c33e80eb02da33e40768d0282db00440388075050503b61d383a31806340405d849f02f1036e01a837f0c95024e1ba838706f2341467d8b6f06fe0e1467c8cff1eca0fa42d8401181ae0374008407d871a0f541b54011802234140498cff071201f4637805301a2325402081a901b633e420b8fdf05b603ac33786f30cca19c41c4872b02da116206dc1a9192a0044682809319fe01f463780d105b6036c07586650ce2036439540db882a34041c482db008200c402980d101da300c05d81b70c96339c33580db01d106de1c4805301a2178c10c81b7082a33f41d18d00836f01040db421981d639f422d42158dae01620dbc48b0ce204020d4cc950352340c0498cff00fa03442148100835301040088d05012633fc1c4807d18de00c402986770c9603040bd8cfc812701f40088d0518de00c402980d1012633f40608387035203740a38c951806010481281b683530044682809319fa0e1c03e8c6f205e00c40298d030182)))) (q (q (ReplayFast.packedGroup 6 0x7d435e827d06021ac2154c62f0a4a180c302895d10f20aa413e81f50d3a33bc7c48a451bfe352a34ec27d0b723e2452285d5089a17a439a83018d36052c10f42a992ba1f2c3e382c91e820aa4157869d061a0c2c47a830113211a7613e81f50d720cca292c95d090227dc1a285c914b2334c16b89d70322145c69a8d5319850c062378fe5081a04f4141802d077a0eec102818d072639640dd871106a10a9e2928b9484a7037c2dc82530be20c0466982d713ae0a4443c80e7054e1a8c7c48e95148a22a420085d516461932180c0df128e18ba129c0df0022285a06fc0110c5624bc35b80df14ca0c0416b884b04a60a144a08ce681bf29a45328a1501be094e2bf832102ee18a42e785df14be256c13e901e81bf16e44a08af7131e07e42b5896914be15dc2ee895b0f861efc38f86b10d761cd417483330b2a0a4c16782d101be1cfc6c085e5036a1c5c22a86910d3a18ec05b825281bf142c28b850301be295a38fc56b0d3e1bec38f88cd1b0125a6288856512b63604311c0b10e31037e31185cb01bd1ade3158a65125e1adc45fc57f06421f1631485a71d291ade3158011125e1f144258a1515ee263c73a86b68f8b1f1445f49678d3e1bec1288587119b06bc78247c58c561f142bf832102ee18a42ef900f144a029c46646b783f209ec35b82e88f8b18ac5328af712d2263c3e287c103f215ac17386b10d3e09440d789670e792dce28588508e7b3a5409e81390e79259e14c896695ef0c2c4c74a038aee17742814a01889a107a4eac57d119925b62dc8dd892d717747fa496784023eb2497c62b11e618ac0b48876922f08140dd818c91bf00ec01b8220917f18ac50a46b98d7222d66df82e687f70fec1a8419987e60eea058cdbf0d79008e6408147182100460cc80230c56004445f831d12d1004631580b100220c74493884b05ae237c45486ff02ee08cc81885231169237e0588011063a249c315891691af235c65581591859235e0aa815118911b1e7328ca302b230aa008c8bf0c3e02c417582f111be00443638ad31ee60af416082310b3e37ca008c2eb063e18ac479801111ad237e45f82eb063e18ac454884b05ae31dc43b80e702d2237a45fc92f016122d66058d3d117e22d2497c9270c5622a416b884b18f221dc07389d4917f051c63c48b5917622fc28888b4924f0bdc775491785ae212c67448d79a0605540ac8c951872042c0358ffa909b14442c3484ba06629a2058c62b0162212c37f8940909718ac425831f109a21da466c3f307b921360b488f2909702c437f80b1050a33da1e6c5cb09c502c6315813f01620f340b4884b04fa22ea1e6c92d04fa2332058c3cd0282050c09f862b060e0bac177884d0962343c68580b11e2e177c0898c9702aa10a448b40b19a1e05dc058902d08c6325c0aa88f2909b05dc14b82850a4a15fc78b8f730b3a25aa1e6c2ef05d618ac09f81431cbe21341e689410afe3c5c13785df1d4201bc03580c908d212da426c2850afe3c5c72985df03be37fc7d443cd85d605dc72f8143027e0bbc3158d0f016215fc4b340b196ee2dcc0588c3b02b224b4466892f11ae241449383cd109925ae5ca82c3202e404a4b3c26f1a1a3c6c602814b10ed21360f9854f0ad63ffa1d8c3b10a91008e011862f109a251e23e826090c7152c62d484d88fa22a417d8a0305ae0d147f289471a61008e011862e856f14f41da402388fa06640118a67109a218c29282b7052e17240a08ccf01e6079416e82c0856f0adc4ae494798ee106c20a8d2b1f8e34ba15bca030a4a393413a80f91a6231dc19981490d763a2c15b48c18aba3392426c47d10c6213445ec5c913ed2136454884d118209f450088bd05ae280c0738c7691833404637841b082a33e467f88af872a3f941a8484d92ce25ac4a3896d109a145c07382cd190a3e7463b48638c0a0be446085251c9a03e41758bfb15ee22bc4318bf5032239ec6624af78a4a03e47268a031a72052463c48c185d622a45fd88c1140222f45748af701ce06441668c6b1eda31e2460c8a904fa34346388149082a22bc4608bf51a16145c6748f8b1a212fee4b3896b128e25b4426851701ce0b346458f9d18f10ade2a788af1182218c28b85c28047008c15b862e89c715642708db909c50c6e18d8ff88047008c17c862e8047066409f8023060d2fd643182cd1181270e5fd814902962fd236ec5d5089a17a2011c2eb05ae280c36e860500451b76194828519d2270c36e896a9407334c53541998332280c315904094070664536830914063acc2d78e9886cf01341b3802c9cb701d42344a03827e41120ccc1991406401c81d82f7040604fc81f857f061229a45328a570b72152c28b81770c52297c2e7856520721cd435586fb1cb638ca7ffc5111ffd40f60668282a07740ec81e50139bee09ac13981e5202540f609f903ea00f280c5364fa9851a033c25b4dff8a4a37fc2344d4383da0a324e1c27d04ee270a501c62b05f2280c17d86050c0604fc8228a67040e36bc5358d431cb33ea42374d43948a175482282ed8b0215ec1768a6099433534650842d1a8538162888ae69bff01bc72c4199833240f2669c2cd13ad258e024804702cd250e1c88f9e833304fc0cc4843819e0a3236ec27b12850bb62b28511089a099c2f2900712c506660cc82b788fa0d120ccc62b0612) (q (ReplayFast.packedGroup 6 0x15fc6f64209949218dc23f855d1b5e0984144886d041226143e28285061628e42268d1d06022542104c2e10afe38e4190846f1cb21034104814492d30c2c4da89a104ce05dc4df493b9922051c60f49138bbe0c2431248dd8b923a6a469cd7518960574656484d827e23a23e2c27d04f624ea38fc71f0e691e0e3c1894e8f770c847fa478785f63bba3c1c8c70e2a24ca09cc2cd02711d762bb85008e63157c3d08f188027004c08b8e6c8e2b177c28344e98aae13a2352c27b0d491aa61668e008d4b15ac2c44597807a00ec2744595859a2732283c57f13f513ae2018a0089c3179420984d2883b130478e43fb889a0a94128841c85db115422b80b285d30eec1fd83bc85cb14dc2cb82e885a70f8c25b42cf8376352214ac4e319dd09fe2c083dc84a3142c19f84e083470e1c1f5417187e638fa029c121083d004600880530be618ba029c01100a605c453182e10b7e17cc0d18ec50bf21d0436586a50dca262c2bf88ef064205dc3148a5b10e616742d485df05da28fc4e88403089a1a8c152841f0592142c28780e314a60b044288304834716fc76288970bf105c6008805302e2068c185830904fd068e2df854d1c161d0c34f86fb0e8e19040d1887504a209fe14a898c84a316fc2a68e0b0e861d1c320869f0df6068c4c6832105e9068e2a681f904f61cc42b58f3f08c209441998589007e02dc0e787bb024a0b4c1c386a882e3004402981710b7e153470587430df61d04372827f06160c242df854d1c161d0437286a50d960b842f98177131221c42bf847905da18a44e7859d0b52177c51e8403089a1a8c152841f0592145c07182c1058629440d1830484ff159446e41fd8bca103c6274171802216fc029854d1c161cec6e387410dca1d0c37d86ab109a05c40fe8b230d7a24cc4638321122605dc4aa41fd8b7e1534705873b1b8e1af442241718b7e153470587410dca1d0c355817102ee07f4591827f052b15fc3e2427f89d626220fec8d30afe25a20b8c61f02e20c8441784790eba091c2df854d1c161cec6e387430df61aac3a082e50b320b3c4db88ec82e316fc2a68e0b0e821b9439d8dc70e86234c59186fb05ce3ca417285350a7225bc2ca829502e2161c285851710a2261a0b8c7870f0609fc1408171066207f42f38b73130d13ae27585650a22174c27785070bca0d4c38a4b2388f22bde2df854d1d11234e469884e909b00442df80530a9a382c39d8dc7109a1af40b48844909b00440298b2302ee21342bf8af6909b16fc2a68e0b0e76371c35d884f131211e44264b23829e0b8430f832315ef05a44b4c5bf0a9a382c3a086e50e861aac4b48871136f13246f649698aca14442e984ef054a17941a9886b0e2b112438a48dd8a221c441958586859f217c02182ce91a716fc464c54d1c16225e39d8dc70d75218e025804d0a1121362df854d1c161d0437285650a221c441988e28859f1b942a685ed0982159428885d30e22217c39285e51c52161416782d10306305c62c47ad8aca2132283c98913061444152405380a6141c508473f919209dc469450780a6100609f88ee80a7014c509813f080223c2271c32d1a1910060b4887485eb05a4478405380221cfc16682f51f123a542d085a70b56103420085bf0f5a1ea44e28949141215543a086e5054a142c28b8511141a283c2ac84e309c215dc283808900a5100674a84011f1215342df89c51412113443284790bfa1d0436586e5083a0a9419f85171df2283217ac54d136e0b3417a854d1f1e1d043728e950b4e3c5c09f86fb0d5616fc4318177112e244c4c4489788c214444b488ec90c73a542d3847b0df60c2430f889705e639647f884610ab214444a9871f14a1217e2b285110ba613c217ac54d136e080c2b0854d0b7e1aac37d847b05ea396409f82f70aee382c3a086e510c623740b4885e936f1d0c7c7496982d221c2489c5650a22174c2778d810bca0a941a984490e2a253a44bc31d063e25a446748638b7e159428885d309de11842f282a506a61124431892713961c562ef871490c7187418e871513051cfe008873f1f122bdc3a086e50d46282239fc54d0b7e1cfc431830902ee3e3c3a086e50d461c447c4813f112e05a448948638a9a16fc70587410e8e1b94320871110c51cfe2a685bf0ac2080c39f830902ee11ec7c4813f1cb215fc70587410dca1a8c38889b70622244a39fc2030ac215342df847b1f1239642bb857f1c161d043a386e50c821a8c388873f136d2bde2a68f8e85eb080c2b08e951cb216bc30f82f492d305a4427492f91c205a443248639aa20ccc13d8862919b156c2724863926625542ee8f168e7f09ec19947118a22174c2f340df8ab21392008c0df002229aa36ecf8915ad1aee18581f905cd0bb616682ec8d731b6424c401181be004453346b780560d3480242a58b720a92351c5b90db91a762018f0a83fb152c25f85f11d1614ec62781fb03fa0d0c1a08dbc8a4b16042a442ed85223cb2154c58107b10a962ea8dba84a73f946e441398a9e064428b886309aa1654152401181be18bc0088253142e149417f862f0a4a1814301895d0b7221e415481391f122914201844d065a09f40fa86bd0d621abc34d86cb043e051c20f413992ba1f2c3e385b91f1229142ea8301061a0c2c47a89911fca2f1c09c813d005a081417685488603) (ReplayFast.packedGroup 6 0x13e453185670e7636c430b84f9125604fc1878a12925713e418a88f09197172453444f98b4213e4465892b1d2a2a6a495ca6b0b9216842ce891b9bbe3a5431b48cb89f229ac2e4859d093618dc6ef8007154113e62968ac70aa229ac27c85b30b42167c6e2890d125615a474a891b07ca11cc77687430df6162413d84d711aa0c044654dc58b4205bc57ace9514952b8e2868736958f17245638ccb15ea29ac2d08e9515c5370666586209aa7225c70144f994d6354c27c8563802228ca27cc52d0b92167427c8ee10c42158c5318a69131a29742a58e4f0e3235ee31e8e029aa7172431b8a63000e292a571c00715c514b62e5852d14a9332e008863696e71aec72e8f8e8a5b172c5168ccb0b96354c2968d89041211cc2298d7b0a9a102439d87451b62119c3898b7314760da450e4dbb8ba20cb430a487d8b66168443e4d3f9c7e12cc237452d9aa634fc6dd820900223b821c8c39103d214b26dec54d081126867918eff134225a26ddcd3f1aa6172424d8db98c6e3b82309c57303f20c5c3098c7a9a7f172c52c45158022172431b44558ba634fc0ba851508aa17926a9cd531b2f08246c4c5a11d29354e6a985b3199611cc2298d511af7172c5294d538b9629426a8c5d30a9a14447974d4b8a9a217c38385fc9a93182c6e086ba9a7f217c28881b10d2228e2665c5c90b96295a55bc5d11996244a4d4c5690ad626a245ccab7117134ae3a186fb08c1343630780109a170e3c1b74cff859a0cca67cc2cd0b76179a389c4850bb21c4a1fbc0a71c7e372c1fb836e99ef18f47764ce5840a14921b1c0a71b920d8c6e54ce1940a3c8c5044cd3839239a258fc6750d2a2c7a667c07b01393316119868699870cbc69f4c8b80223a8a381cfeb0e063bb2640ced71b111c96263872498f716fc29b46b78ab21ada5b8c3131fed041602e81048b8717645b844f38bae13ca2a9c5530b8514f6315853c831306247b24c6f8b6e3382635c0331fdd316e2878ae893bb1f1406381668a7b11f44ee853d0e9218823aec5dd0eb927ee2ae89fa98930f8c1dd4c3b8c4237bc3124c17982e3bb22cbc5570b2d15e628b8c1c86d315e41b44c178a1e305a616c06f1ded30ae0538dca983f152c28b8c051b8a30762b483e50b09305e7638e5096ef034c7b349698bc22dda1b4c36912d130462b38584981713242bd8dec91431cbc396863d1b622282455c11d115530162db8eca8c7f122431f4ab38abe37a2280c209156512b622784ac86d30da42804bfb8a221cda5fac45304112f1e17082fe96ef0da42234b7389120f942564b718ae2123c30c4b2382c2111a566c231026a12e2540c5e10af6140a118c4b916e212ea111c2230462152251cc5870b0a31642f242d38bca161422482d2869b1564016834d07690fee2dc83fa941714c476d47318b021cc2500c57b1b2d27ee23f89dd9c8a181a275c5b909d527362a685fc937f07ac6fc49b7897e3c0c77649b583fa3eaa4b4c40512d10b3e10282ce8a0317842028447087e14044d0c1071b9926166ed826a8e03145c3808c4e92db11fc6d749698bc20da477f8e77088d246628884ee9227174438948e99b823eaa392c4c90a462fa21fdc40307f5094622684030b721b2c37282510841193e18b857303f23d7a128c251054917be327814483fb145c25f85d10bde16e43a8874f1d161b940fe872491433d4c2fe47338a1e1cca43ecf231dbe3bfa279c56d09e510be2ea844d08061b9c372842f1db20a92436c5df09f221b2356c30f0d5921b64d08def1c851a661718698909b0b342e88738908318dc312410d82560432305c31311290b1e053826884132284163886d08fe157442085950412182c17d884d10fa1d4c320833312a209f4524487d8ba2386c2b182ef1cb1182e23f855d0c6a182a436c8a1108227342998a0a858f210416b8595041218c469b88a1058e210416b8595041218c409f88e9062a0bac69f42c790820b5c2ca82090c620b1a420c9131232244c4508841109b0c54426484190da2284489813f10fa210248cc55d0b920be4735491394162284104886d1226293431a88dc92270c3c2dc85370e7636c47d58a488b3717bc2cd48a18412293a44ac5731c3521f62dc85370e7636c47d581691231214e2b3854d1db51abe60e873a8a6f11e42fc4533861e17442f782cd052214cc4b686af0a6d166e299859b0e4a1acc29bc74f1bd514ce29b85328f8b059c04280ac8e470e54236440788861104203836c8c4f15c476d420984120b5c2ca87c505121c8c31388a9027e2774540887d01ce113463d472384121f141448a390be2165416b85b9080611342ea86a3171a1cbc391829113991f16104859505ae36bc23f88a90c6e31fc4d08e9f0f8a214c09f89dd01ce21f2429c32305d634da3e2c63705c20b1e1818d3684130824163862790da05a447442c7827e282a104ca490412237445082c70c4e0c24526898510d9189e31388950afa25a2163c9b51dc21f142dc8e850bbe36bc2028e431342244c238856302c2111c1638ef910a629344c2cb23130926d617083231342225418688e8912b0a246bd844d112926862ef8624914315fc72188a10ac207fc21a48a185120b841828a39089a35b2429c85304f62282452c06f1f29228645288a11c5122565668895164626d23e2c2e1060a1f141428d068603))) (q (q (ReplayFast.packedGroup 6 0x1922109c5e508ae2fd415285ed04263e2440648199fd6060428d8033000a191c3478d8103250e7e1f588190dbe3c4440e86488427161406180331472191c31c868f073e064c109864290330fac3f388188dbb028c3a086e50b6618442f28bf5054a060c36e47c38c2216cc27880a30e821b942f28bf5054a060c2fa8569144e29143dfcf1114c113c6296861101461d0437282a503061ccc10484f10aca1b72278c5b30a5a028c3a086e50c221d0c74585510ba6138426985e508ae1ccc1048343054a1bec0c184f10b0a1b72278c0a30ba618443a186ab09e21d0437285b30a5a3a2c75c851b1fd6060c14f87bf018638a453347bf808600cc3248c6b0dbe38a41f747338ba611cc60b472f830e083a297c47b076910fe0c18a671b1214bc296843f0aa218440c180a30b6616841048bf5081211cc3a18d510df6307453089a1144d14be29786a783062912297c1830b9229b42d085c90a5a028c0c18611054a1cbc31e86a70a9614ba353caf90aa214ba313c183146d185668a84d119811846051852d0a2e17d60c18a66891b120c442443f8306172453643d98e5e18f47038eec83fb05ac10441838306168405181fd07b2123422a43d9887e0f64308443f8b6614b405181fd06320f640c185d10b4210fc7038e950412121460b892307b21684473853511c510fe0fe81830146168421f43d9814607f40c185a107b210fe244845487b3185409f85f50b9239bc05181fd0b423a545fa852d0b920f6456a843f0c4d185609f852d1c061d0437285b30a5a028c0fe83190bea174430a8af5041211cc7288c170a163384507462795aa2a8c29a8aec87b317441ec4615861e3b5429645f58306168405181fd090a11522e5ce091c7d14d67918eff1e223ec44b4443f814614b428785d10b6616842ce843e8a4b0c3c76d43d99f0e30121b1c50f1c690c662a885171c060a062b385d10e861d0439d86fb0dca36c42c385e706563eaa0fec28103fa28aa140c0a30306174429685a1091a12144518281063211bc238813f1dda1cec6d8860b07b10c6646889070c1636bc3a6847119ed0a0629688a30aa2060c2428489091a028c2e885b306320a0447c89071b5e11c445085f510fa242218cc8a30306122409f836314de0c3c18c4363827e228c0c184850146183c29685c90b42167c2378e3f0d1a30ac23883a9060a013477685250e7608146d88fdf1ffa0d8c7d58aaa83fb07f429a852d1146154405181830ba216cc2d0846f08e23bb439d8db10c16172c468813f07b30f644c945cb89260c544d586a71e2226b20fec5350a5a228c2a880a30ba216cc0fe85350a5a228c2a880a30ba216cc2b88edb0626260229ac5cb114614d4140852d0aa2028c2e885b30c2a189c47c46158b96060c24a8a18887f3d0c71d83530e9e10fc3728edc8b97228c29a82810a5a15442d985a108de11c42fa85cb145e3b940c188e5092628a22e5c0a3114614d4140852d0b4211bc2388eed0e7636c47d585510b6617d40c184af12162af477f8493147d14d63078535027e3ff229ac52d11463b5429a80a30a5a04fc71f83e3105a29ea29ac8a30c1e04fc7fe83198a5a154405185d10b663b6c2b88a1885030c5447241fd933a15cc1898eda830714b4051831903fa060c140451b8a36074c7f5452f8812115674a82088633228c051852d0b92168418c88cb14c90c6674a8bf48503172450a852d1c06060c29680a303fa1cec6d889131421060e09f818283fb174456341838a6a2a84051852f11aa082429685c90b3a07f40c186150e9e0c642bd842f1f12290a0feca8b119611347c48a868307172c29185351542028c307852d0b9218bc0c18a8b0a2e36b20c1c6150632091c30a874f0dca1d4437d86ab0a6a2354051852d0b9216cc47787c30f7e297c2a585670a2e232c0fe8ab71b021ccc755858708ae060c14084548c2b14d405185d10c2a172418a88f289ab172452143198a6a028c29788d50412183c29685c9137a135417b862f065225041428d13063223ca26ac7510a6a028c29685c90b6615cc37d8e8b11de152c28b8ab70b0e09e426a82c904ea256c0c782bd0442080c54d49bd8e9e1b944e08517054a3e244de4535814623542e8852d1af611e429a86151b770c544174d7b8a5a028c776873b1b62244c4774af59f122a0a563ce030e7636c4187861495430b8430785c9061e0c9c3178d7c95373c2480848d58b9228d449288d511c924962388e4491ab028c2e8852d0b66154418a8f128a5f05bc29748cb8ba2244c79c8c049147172451a46118b9223ca297c52d0b9214bc3a6863d1c0623ca297c5c911e6028c2e886110a5e228c2048c1b1065228e05185b30e821b942e888e508a636ec2f446179c2a185a376c551081114d66bd874c89f3185c30a85351ea10aa67df80d31e65028e51986ed1446168474a8a4b09f2298c2b3852d1196228c2d0846f08e23bb43a186fb0d563a542a885b3091a1214051891506d2249428685d70bea38cc71485850e5209241f1835305522352051c8a309f2121452085a109f2298c29688cb08de11c477687431d2a15441b48a5d0a1a028a495c50d12491bb627c88a30912168457a43d9861e3b52051c5670b42167435586fb0e5216141a983e307b2111c1ed80a30dd9228e4658d890a5a298c2a5892b08123bb423c88a29257) (ReplayFast.packedGroup 6 0xd0c29385bd16ea2d2c0c889d705f20b0c1928703805a09b22dec7a112ba09f4533423f8ff6131c52c813b0b5a13342cf881d047e29b43d0895d06860afc3f8423f8a16132453084c714b216f4381818f047e09d453385651c51207629f84710f8e1f2c2a184cd1732094c72b83268ff7132453084c714b21fec40cc50f14d51fee3e387cb0ff629b45d686051f7221e23fdc5f30ff6126c31847fb949e004451b423f898e296409d85470b5a14fc2cf823f057e25743f8ce8f13ad1c2e26384c90a461c2a3e4c4c9099a077c0e0402d80721334265808501ae00b23e1c2eb0605149e2938d428f7f132426681e303811cce2b2858687170e2c7e4470b8bea2fa209dc13b1e923f222fac5f5098e13245318c5b15dd1bb63768389070e2f3a376cf4d17b917a62f48be88dcf0e0c1c48bb88c5b13242668fa48c4f189c44988c308e6229a313c627156a11e4572462788ee11d456545e996d213b45e545b3896a11b209dc4cd098e04ec0f381a70f421e8c15785b30c662ec22d9c5e90276079c3d182b3157616cc5f686268bd31334263813b03ce069c3d08b7b0c5e2fa209dc5e90bea04ec5bd8bbf0c5a1b9c3178b7b175a1fec3fe8b348dcf04ec5bd8bbf112618b65bd8bad01e22ce420b841b17ba2f8c25886050c5917a609d863502760044562413b96f6131c5f48bc116b213442f48ae8826f04dc09d8e2e8dbb131c264839b1d751a9e5f084a317cd190e0f683908bcf131c26685e68c4f3f2c59d41bf83c606fa30ccb53170a0a8c59546118992132c21b836e8c1b2e942f18b82814b02941ee45f78aca15a454f4527898e1324037806d0a4d17d626485e90a2e143457845e9898e13247028aea845b131c266822d0bcf07940d345c981ba3f8a2d9c01115751666616859387320ffa2c6c14902962ff22c5c3991ccd13ce72a8e3109e515e61048a4a8aeb2c540a38b3a8ae708243f8456f84ee09f43c9453597ea17a2298c59d0b42111a297cd9918ba0f246c5452d80ba0184234452998ae0f3c6c3451b809a011c20745158b6a354227ccd9d1b1e0f2463144f180ba018423544e180ba018423644d58aee177443144d39c7e102461542818a9a16d41408f8e80530e3c7ba843700520daa223c049009a111a243cea9013d1156477813f1421114e213842b197510fe1978d5a8863157c306419b880a14d2051c19b014510be2b98368883f0be47fc440f8afa0f82204c38d06dd0fd62ec84930c310fa613a826887b318dc42a43a1880617642cd439f814a0f821c8c4c9098e14a21b4c5f706d2163c7ae43699c36162c2fb4363861e13e21a1c1e9034d0aa63018efd0b0d084e040802c83fb16642c9858d061e14c45058dfd1c15060e1fa8fce82ff002c033803b0072019480d40a3833e37dc28483910a05024613e88c48017060c051817f03fa0244005852d0b9216842ce8e95123608241098343055224121a1c5771d2a08243768741085e121c4714213814605fc00585a11d2a08242ce85c90122246c296816f04250aa60b58882830714b4051817f03fa0aa414f85b31b2e113420185d5090611cc37687410d961b9c372841f086217a4090816f03050aa6051817f0b42115429680a302fe07f422685d50122172460f892d02d622ea0c1c1730551024609f800b030615f42ce8507014607f40bf852d0b92168474a844d08460824144863701220d0a0c1c00b02fe060c2e4859d1b810d0e4bf8a05144a15445b941fd8016172429680a302fe0d0c6c481fd04121bb43a186fb0e6636e47f88a5a83fb07f41708d890686091c00585c90b3a0d8c191884086c717240bf8d890016060c2ce884106c6297c6658ee086c70da41a185c902fe028c1d08a250aea36245fa852d0b6616842ce85d306c60d4c59141fd8b9216740058d89142a0e7c47980a302fe07f443b43a18b92002c1b48d891ea90e7e18f884086d313541a180a30a5a380c3a186fb1fe228fa1a1c369068628fc4c5800b0b3a1c2c436436982fe060c28a43438b92060c0bf8ccb0686002c2ce898f0afe18821a1c5a11d2a17240c1817f1996028c296854b0016167410486ed0e661d0c37d857907d2377c7218a1a8683010c6694213920a1ccc47f41938c6e001a0bfca31014614b445185511f1e05fc005859d0a0e23940b48868830317541ac856f06c505fe28b87430df611844c0400b8016189a029c47b0a5e0ef41fe8282801717240c1800b1186028c6c482090b92060c005843f02d624c2005c6110306028c29685a10aa2002c2048eed041211e47c4889b07b20a92005c5f5014613c430887410dca0a9421f800b02fe082402986a703060da4494816b116d05fe35381830f7e014e2b48183144d002e05187430df6184429685510016307410487410dca0a940c18f891489002e05181810b2618443a086e50d961d0c37d8e8b0e76060c296829f0b66249402987c90aa2161c2c280c31fd6074426983430066192436f83eb08a6002c2f5405388ae014c2f5400b8aa2161c2c280c31fd607442698341068600cc2f684bf0c8e19143478d810326002c0bf83a10c850606278852d0aa218442d987431d16134c1a083431fd600cc05187410dca0a9437d873b0bda060c25f829f09c217942f38e5117ea115c207851b136e060436e87c31c521614061881904260fac1cf86df101a)) (q (ReplayFast.packedGroup 6 0xb640078fb505da0d0c02a8b328687178c1a0c47b14950cee7b98b3085db051c44f42d9801e3ed41d18ae0847f2bfc5ec8b00847b01140218b648427049c0928b8e839308244f34191899227cc0e481910a2e27e20e4c4c9111227ca086c10d149504de5e983c91791042e08b8b76814b17a4401408d968e02342138429168102365e2842d1689015606b8fc900e603ca007c5ab001e11ba016cf6b0119003e0078b2d098e13247f48bb9005a0e241ab402d80aa00b409b8bb6805b003c5968fe90216003c596802d16322ef41e5854307c60f745dc80d7014a16942d580fb08861f8c7db82d9160d04de2598bc082230e647e9410d898e13244f740558b5601542374099893e052c08c817880ab2ef40078b2d00aa3fa42518bb880ab2ef402a8099177204440078b2d07562c1c016810d163104860388f72805b011c01641118846109c0718bb4821b2ef426484cb021a116c5498373079e2ed2086cbbd077e056411f86f9092d038e26484cb081102660078fe9165901560868bb7177a003c596803901ae3fa45dc8127014a038c374865b0ce2015402485c91c5e2c6403c8f7a80ab2ef402a800f165a035c2d285ab167e110c04c8b20821b2edc5de800f165a12847f48bb881331ffc4888099005a0444583410b9e7a2cfa071cbb7177a003c5968385017a04dc05280d5167d02f622c8bf508b902965de800f165a00e42a184c90996108c09b8427167e2ed4024810d06e602947174055801e2cb401c815502b22cfc58c80490b91003e0078b871fb201542a98147160d026626684cb006e084a02ac00f170e04840718055017e02ec05b8b79160e2c6419d8037198a011c2e48b29177a2cfc09b815516ed01560078b87024200c426484cd065a0cc45ce8bb316f208b4662872716aa2c1c5b182a302fa01541238285042219641a0400f8686194c04c80bd16f2042c05f823d023e1a2c333832f17662e7417581c90506379c10887a116aa0c0c14f8721001e03a20e4c0bd16f22e741978bb305d602fc085811f0686199c32985470a7e2c1c2fa808d1d4a002414f81c904820bfa11ec0cd01922c1c58c85f502f701ec04640bd817a042e04c814702922c1c1d58bba817b02f42a98b06817b02641a18653017602f458c807b047a023205ec0bd0686199c0238085023e03a406880d31c5e2cfc032815f021502f605d829f0f462d5404c86dd177e07541a1865307da02340048bbd1c9a02f41a186670062045409a812d01d62ee43738b3f094604dc0aa82ed02f50fb604c823d842205d60f58842817b010c3168b62813302645bc862d16c600c402180bd0396047c5db8551065e2ecc0ba824b1632091c21e86490dbe058c7fd8e8100de01ac1df8e8707da08f45dc4175976e10f42a8853f02ea08445e08b9d05d60ed430283048beb131c2668211042e3d645aa409981322c642a98b070686194c0a380e08aa733145ce40998132093e29f83b8817b2edc06180b9017a093c5bc409981322e722a8c3750aa10d0e3168343167e19cc2a9810181a6045c0804551898e13242a84553826e2ef21a1c3430a4e2de21a1c0bf16c6072c5b180430062131c264811f0c8a0dd41a18ebb177d154675d8e8c8a4f07ac7a2443d898e13242c183578a462efa14ec0c102f104de21184c9099610a42168bb91a162ed2050c0c704ba3fea02ac125053a01540e6813700862d547e2817d1d6901560e684c709920dd45e08e7906ae2cfc02a805106ea2efc74686e706fa033c25a8bb507fe0efc1ea8bbd163205740508b1f0cbd0d5e26384c906ea0d0c73c8bbe86870dd4373837d0c222ed219dc5ad0b3e08b41608f5a853b02fc5bc80b70176093e5ce8b19160e026603f809883932f643d18b2d053e051c08f80e8826f08b45ce4111963202d401f814f001e04440b08b3f177a034c08c8b2d047e197c34a81c9026e2d8a11fc07b0992132c7bd9029176e0efc1e7843d17690726017823f03922e1a11fc6750b4a16b4264859f039a06d4324810306ea108c1ab833b176907260788b9c826f18b43e48fd9170d04462a18547022209cc3e4826e82232c645d9823f00f602d40a7829d0cbe1a5400784c9099a07145b18111167e034c59681b1039a07245c3871d16a9044658c8bb3047e01245d985a50a8618a40888785026e0c3c4be423f89921334123824f047d0a7626484cd013a0a74123823f838a2d8a0c8c50f0a1a298a09dc5871c4e3832088c70b0c5e0d0c3d085270bea0d0c3d085e712ba08fc18485430a8e1f24088899104e61f2c2638a59027616b42cf8b570322275c01682c28687132453084c714b208fc09d834310322e4c1958b7c868708fc18485430a8e1efc135899102231f1c3e5823f02220c4409b88f4847f08fc385432585d60c9211fc4c914c2131c52c87fb0a160d0c53685511c061d0c37d823f04ea1ccc533423f8aa6131c52c834314da1fec2858e030e863a2c7f5818f0f96151c29f82411f6e131c52c834314da1fec285823f1c061d0c7458feb031e04ec2d6859f19ba275c18182eb0c31154e3e584c714b20d0c53687fb0a16380c3a18e8b1fd6063c09d85ad0b3e25742a989d70586151c2a185270f7e1fc413b870313211fc61a187fb047e149c5ba85bd85d60c121a1c23f0ff61efc3e584c714b204ec2a185470b5a13342cf87a112ba) (ReplayFast.packedGroup 6 0xafe00582be858b002c16242c180160b021b7c00b0b990d6e00584da86af167c2d0859d1f050cee0058c6e863316dc38041398b7604e2188c54f1b4d0bb619884e285b317447d042c38ba23e9a13cc33708c903a606980e8801f0304007400d82ba045c069842d001a2b7a00dc4a1003508f611e8d7d02ae318a11ec15b02b23132110c2f906890866215824483ab32bc1e48cb0837b3a54731838d071e12da0bfcdbd1c2a1c4a091c0dd1e0e3b2206fc00b0585027e73980bc801b1984369809f001a0d6a034c15902f1019e1ea80aa80cb04cc39140638266075201ecc87028e304a01dc331198500e60b08ec2806f047407f401b824610a40ae80bd1cfe1caa00cc01500923a0a00ac0150f0a006400d87a880330dbc00c803d061600dc77c817f051e388c35987471c061eda01bc01b00320d5c176401b867600661ab80150032019c034801b0a1600dc40f80df102a14340de881a806f006c28580df062200dc3be877b0a2e1dfa01bc01b0a16037c00a80370f261e3428b8796806f006c28580df0f3e00e413c856b03e6170401b803d09ae0f8c1db847105b100e6188801b0a16037c00a806300ce0a2c3cf83570076204c2b783070431006e00a806300ce0a2c3cf8357047a019400d83110efa15bc16f80388037006c00a806300ce0a2c3cf8357047a019413d822105be209c3fb82cd199633d2188c01500c6019c145835707da0e6a110cd2b1f25006e00a801b0f3e0d5c3cc87930f1217042b48f4b0eea0fb418182208037006c18c4069847a1e7c00a879b06ae20a44118f930e76371c7f987db0e861bec230850b0d360194031806700d2037c1f688171f221e0200dc7b90036005413d878480370d5c3e0879f002a018c033828b06ae08f403282df003600e653182cd19ea332c3f9401b8f3e170400a8f930e821d1c372864100361e5c166871106661e3c184896a80371e7c7c987430df61534033806505be0054031828b077e0d5c01c803708c21a941c3801b0e0a33d46368c01062218dc0a3811f093619421cdc30311bd0c6611e87c685b33ab43a1869b191e1eda0dec1bd140509d6303855f05fd023e0478d34847b10bc1cd87bd0ba2110c3a68dbf062608f416c84090fa609d435e877c85b308f43de801500c6019c145842f073600ec71b877d109a10f43d3423d8f7a00540318067051610bc11e839b063200ec5b8845b05b238dc3bd884d087a1e9222dc39b0f7a2dc418985d108861d346df842f047a1aa43d282750d7a1dea221c60b073510f617c8fde881317441cd87d308121e9a217c3190f811026148864e87df0b346d943b983f2225445a874c84eb0054031806705fa0a2c46f40df807600f406f42218ac2153401b803b007a088413a83bd077211c41f184cf13990fb600a8063006e00ec033856104060a2c120439b802a1e121c5c31703f210ba18cc7b30b7e00543c283130f7a174444a874d0c7a14dc3aa42dd8ace161a00bc5671b0100563dc806700ca0b7400a836f0f7a0c642da85550e7608442f9860f00c6159c13e862f051a0b8c67a87a90676005a18cc7790f7207fc00a836f0f7a16d401b803b007a159c2a68319048209d470687430df6161c285851709ca1eda18cc01506de1ef42da855b06321eda1b7c7c106af157401b803d08fe0ef219dc29702fd0bb61828fde84d712c4310401b8f7a005e166879e802b1f1c3d9826b002e005427a875f00d2019438a84690f7a09ac19d80110ae60bb4226806700ca0b74190871500c6006c034850702ee16a46eb836f02fe0d0c3cf87af059a120c6a64343814e19e476743418bbe3d1a19dc017002a21540a242ed8ebe1c543da42d98fa208f43ec426b8f661f1c2bf831d040e0194031806700d23a7437f81771bae09ac665806300ce0bec146423f9d8e17aa11ec5c70b2d08b61168769091e1d92116c493092a1f8a109c02f007e216a0eacf3700160ad2047c2a3190901ce0be804f1fd901561cd8642801f0de43254003801e3c3400784c7099640dc0018073039e01543168b0f0c5a2d241168b6080e7000c02a80730f460abc5d640738c5a2d22001c0551f76000c0ea8bc500aa08f40078fb507462f3c0608bdd0dda3f8459980311f36191432a8667075e01cc586400385b2003c7da83a304263ed400783a30dda01540ea8003011e08fc7dd8b2e847f0e8c7dd8b31078e2cda047cfb5001e0e8c376805503aa08f409380310c8a016432986670dc601cc1d7800f07462c2c584900d162101ce02a800f028e023c00480e9053e27c47e44003847a049c164800f074600f47e4806100e60ebc7bb823f0c8a016432986e307d62f0c585833b028e023c0708003163610ac2e48b42847f00c4019802f047e2bf211ec62d0479084e1d78f7683ab0e2c0074055801e3ed40ea805504260ebc5894213801e3ed40ea805507460ebc5868b0b1602178c255834083ab151c263853f099213340e3821303b2076c0ea81cf16d62d345ae81a7045a2dfa109c1c7099213345c981cd03822d9a02ac213001e3ed41d186ed05da015405d800f098e3f2478a806f00ea2f240228db51f7a08441464055801e051c02a8b3885db003c1768343028e01545924343801e3ed41d182ed17160b6405d802f04261bb41c58b89008a3e6c36f8fc900de01d46da83ef042209f41468b6a85db))))) (q (q (q (ReplayFast.packedGroup 6 0x692316c54d099e3832310c0bf0cb108a648e862102aa08a2310c15902aa0524612436f83860dba30dc38306fa35fa2cac3cf18a90ed67488f3e85ab07ac16a436f86de073c01783b48b070dbc0a3834c89ff18b436f85830cf1137e0a38c08876b134435f83b50cc202ca115c561045615221cec39d1a5113660418ddc87770cb467a43b78ac2090a1dac119024a32921ceccd709da3462117c22f11990e5e12e8de486df3024611858318310d3663a8c930b06323219ccd9b1a4a160c6d542bb8c2a34a211fc2bb0289089e680814b1805055e310877d1869023e04782890ef20a0c25a84b102ad069e41d8835106620c4133883e82af0edc1ca83bb1fca3bd204bc097029605245f740d99a06055464a4097980e051c63940958582069c15e408f9fd20a2425a84b10eea14b41da8095011e0e742958f21072217742bb809709fe0d341008396812f136404b408f8eaa055c1da8775051212c4047861f044e18ac25a852d047e0dbc06c42278ac2089c72c40d99f02036404b83391d2908fe14483b5011e187c6c48f68811f0a241da87750a5a055c3aa81770c5612c43078449047e341470882bd0afe18a42ce8f690ebe1ccc047423f82ee12d4258860f1f0208fc2ce861b1ed2165211fc0950c52197404b86af09be067427f834c811f023c008854b112208fc51946af915e025a11fc23f13910ed67f48157051212c4307802307630044434423b9fca409a0abc1570a7e3c3411d84b1096a0ed211dc15704671e8431b41578d5e08ac11d823302ee1b9c29581568467187c2a441578eaa0a247f486af046612d425883b10d4205dc0ab43b1851205dc3bc86af045608dc119860f0ef60ec446685958ebe1652357c289096a12c438541578d5e1cf4363833102ad1cf639e859489a30104268477f8d8e0cc434e477d82aa31823bac0750ee91dee2bf861f0afa1f1214cc29901bd1de6037806b08d114ae1ce852b0eeb01c4234475f802222e23aac1351cb62fb237fc8a515a611a219cc395067232fa357c6ff0d5d1d2e1978d38826f04dc58e474783da031a114cbff028e31a204bc095012e08a2357c7470d5d1bfe36e81490dfd1d1e36e832f029235e20c0c7330301023e047885c8e7b20ec288883e830320ec41c88351062060441f473782d20312399cd7102923212011c0230292052c5f94721863e059a38ec88b11591c4e1c783708d3305dc2bf89848b2b165434c470b8ac20eea382c331065a343a381c8e1061e23d22fbc5670bed1c062bf826e847309f44a240d984720362327c64f1a591bfe14a85830b291b9e09790208dbb1b74373408f811e331a37ec54d1e4a3e4a362c1e5202a0a12327c32d1aad134602284d08b2b0cbc1988d3c8a471b1442144e98b2a292a062c0c51242144448f40c58a2e24aa03fc0c500fe193c7b1409184f602420f4c52b0a4607a427446f98afa0f72376c3cf1a811b76198832f18f119d608f86748d3b1b7434e815919311b9e638832d18d902660aa80988dc7012c0ef80768dbf30fc0a88c9a82af055c36ec69d18510d961b28e7c8da701ec7bd466181821982063c047018d1afe35f8d9f06fa361a35fc38706f23642359c6711f7d1abe675832d1a111a760a8815518791a66679832d1a2119e662b8151196519d6092811918cd198605b8c5682af055c0a88c968cb302ec05b8bea8caf12a468d413b8a9a16d409d465584fa09ec49a44d1807e30ba10bc21709a100b6016902a8c9f141c0564643825a4082316ccbd02a23192310c15902a232e230cc27d04f61dda308cbfd17ee12d45fc4607825e11aa0e7c607039e07640e58cd8839f181c66881cf19e5181e0e681db03ae33522fac5c70aae250c753423f8b6a0b3411f8f8e801b0f3c00645eb906e001c41e45e98abe0a322e6cc3f079234622d4c4f907960f1c6294323848e0c8a2adc29710ca156c2d485cd0a0e0c2c42745cd861e21e22e4c5d910d5156e2ad830d105d156e14b8864872f131c2ad8548802b011c00a41a586f240720c3c1870349062626e8189072e16c22e0c0d320050f460058ef2804f0f442c1850c8043009c010820e8b73112c38984850df9031e06380768b3f012c0f180768b2f15ac2b485651345134626889528b17098c2a445738e9a18f463d41a78532069a2b7c1f9062e0b9a212c6af18f510762ea87090dca107427784250bc914d62dc85348743171414883a08adb15b429b445d861e3ecc70d42a184020a821cbc39706720d4208ec11d08ba39fc01b421f83ea159c13e8699043d15560fc856b04f615344b386b10e86388c2a9c58f1c1913ee27d8dda888b153444b84448aa3153479a87128a8300bc019827d043514de1878e1b0e9a36fc31e85f90b1e1d2a286c7371c6238b227ac50d09dd0db62b0847b1e76094a0e2c1c3038a01d4015836c802b00542c5434d802a0d32271c0151b910d9e00a8366879b00541e644db802a1cf2129c01504a5135e00a8540899700546e1420d802a0832250c0150cad119600a8df080ef005403b445b99fa33ec1e48c388817102c2028372823700541cc86be81fb046c07e400f808a003a00dc3850035026605d8098830316dc0c04209841228aa221c5b90d3910f62da8d4a858716dc16140e9822e03a2033c0c900cd10be24088c08813159c4d443ed816a333a1cdc00b1df5) (q (ReplayFast.packedGroup 6 0x144412c84790bfe04ec24b8515087a1d0c36c845703961bec62c8c10852708c4176829315e62a9c57c8afb04ce2b2a149c23105da299c1498a77141e2a341338a7e85270d6414983710e861aac5fd8a6a86e331ec70685b515910d662a68af10b6a382c3a086cb0dca2b042ea8479089a0a9422184eb180a142c19f80e715ce3c3c4fe42938a9a17dc2f68a9f0fce1f9455285db0b6a144409d8e0b0e861d0435586fb0dca107442f85850e22179414981cd08a23164348827b03610cf66b08d5f0852329a176c20904620bb4512848f14be0d64317833d1b1d0bb6118820906e21154507840b091e0d6428684f30a1606bc31781bd05d9102e50785d90c3629d21b8c37114c628842478e2d0e9a18f47958c7b08e23f941b9840b15790dc62ec85f70a9a0dc42478e2d04b23b343a685bf0c7a33342388fe506e62afc205c3590c5e363a1b8c54d0bb20dc430d830f084a2a421b8c52515390cf6389837306e2102c19e84bc846308c45228a43147e28242b38a2908f229042e885368a4b16d42924231841208c433d8a6c8ae711ec0de85728cf7285c5338a370f9611e422289911d2a06f426d85a70a1115ce6c68da9085a0f3c65b815f18bd08c610485730c5e28942478d75060a11ec6058acd04622b4c75745098af606ec28445738bb219ec2b9854d0ace281424782591d9a16fc53e457394e629ec2b98e2c8cf70c3c33d8a21091e1ab233dc5d90a9a159c70e8edb0e9a163c7e0467997f61c1c7c7455586161552330c4790889077e0ef88428a7335b465684291ae9009e29c80268c4b09ec310c5110275186e2a685b50ace383476687430e821aac372861a8adf0c5c474856e8c37144439484270bc917fe2a685fe8c230bec21845838b7e14920e1c1c31ae515b62b6849d0b05093e001833f049d17ae16688f08bd316b42f382c48b53148c1808f968b07160c691443f887e341a2cacd59065a34ba016c07b00590cee28b833a8b27112c44c458d8b1a223a04ac223012916362278886818b03340624583894e347a0c3c1dd030e3b3a2b6cd230946347219ec393071a0cf2136c1bb04d91586045821e8a5314a42b0452b8c16264a27fc4ff0ad9144e289852a8ac3158425184a51b2514a624f85288adb359c2518d6e8ac336642558da08a57368c2518da889ff127c27f4513893e144a294c4a709523652289c4a71b4913fe2538d6889f3043439244ed81920ffa176cd8f1b5a13b4671429585da1d2c14a44df859a271a26cc047009a0f6a268c5d70ad9133e175816689770c2c7114435861e0c4c4cc436f86de31fa1fec54b1ba903860708f6b07d9097e097872284ab095412f8548844b089465a815118b90eee2a684cf19990ece1cc8f6084bb09746e5424d982a09241268c36872f0cd41bb835e86df051c607434d89be31d219cc67d0cfe19c4329900b01fd01a605b8068855307b42f441bd88f606f2091c15f02450a762e382a884c719c4395422582aa056461840838106089211fc5d708b908f617e8f1a84130824525403b80760eec68941c589fa071211bc0c90b2508be0a486dc845712a414e4225845637720d6c70519e20cbc69d41a79c3a389416e4181823e03aa0abc27b04fa24e204ac1e5012903161d684d8815f152c2a78952812b02540d640ad81923b22012cfe90049023e2ca8d82804b1b9c012808f015e02b41d981a70dfd02b60478225011e3b8429580c5004a02bc0568397047e0e9c0ab80cb1dc20a0c11787370e3903160478225004a02bc056808f1dc21124295828909760e9c66280cb050608bc0628180834f3a7412a8434815f02b401280af034e0eac04782371ec61bcc7ee8ddf2032098c2d2867a846f023c770852b09fd069e11f81a7011e009405780ad1ec608f446982eb046d08fe0478678844b19e40d3c3f3051102be0568025011e02bc0d38ddf0b4a1a841d586f8834f009405783ab015a3d8c0478ee10e2611c422482250902069a112c08f1dc21c4c11f41a7839e1982057c08f1dc20894057871307aa275414440af811e009405680af1bbe1694350840e815f08940478025015a3b847b1852b074e08dc05781a705d61d2431241a78386069a112c0ad011e3b8425d82250bd60d340a48338847f073c00388fc846f020411f41cf8b5214a427c40ad811e21543aa86ff011e38f401281cf011e02b44fd8305060608dc06f41cf8b5e3a5414440ad90aa0c7c0568720815f02bc64841c38292321a057cdab1a4a317c65b8da91b1a186c05f800c815b40645c840258dce009404787750ef21bfc1468e9d04aa158421a4025804a11ec1444025811e3b8429580ad0512160c25d83fd07e63b8456681c3015e02ac7248e9d04c610d4012855d039e38f20e1c77f034d02b604788550dfe0a240e1808f1dc214ac23d885509760fcc1fe80ad0f8a009418f8acd1c7a073c2ae8ed105d1073e18283030ac2214417441c3811e21540a78ee10a560a2424d89d50e26160c0e184af0eea2fb41b741c38512023c25d83e31dc214ac2c189d50e26134424d862110aa053c224877504622b340e18115039e163405985131aaa34a22c6c031005e18422c1c583095e163449d45138a3a144c4594397872e3a746f246af85d638f233cc4bb0511198648289030a2a23fa32ec7491bbd196609f830284eb09d418141a5878e) (ReplayFast.packedGroup 6 0x1ba41e586b880df18dc24d823d0bbe183c0a7806f063e187c181807f02c60d0413584b500220b5c12880b1188202e469640b185ae09446988c9d1f0a31da03fc0f901ee3cdc082406f85ae08f438a85df02ee02c40b387c513ba01fc03784070962025c4e1832b02e1099e665825084a735a42158caa84a30b34519423d82e603b2118c48307ca12b2102c4d50afa1524100836509c507c631a89fa837b109c2168ca88333066467741bb9802052c6774199829231b20b8c17118fa051c60641718292052c5f8413d84ee259209dc2eb138503b609f80a28163373c07c806b0f89028e104813b0a7a082409d8053014603941ac80b1151208c454280ed0e622652076ca83062609ec30587530c8233fc07289da816302c4559817081631cc409e82311422251c05880ec827b004453f40b187e610bc26c833f027a0c4c4cd80b1089a0c644cb413d890238743a786cb027a27844b88b710162277a09ec40301ce17142108449096d03b653d899314fa14ac4ec831304f60fba051c209027614f4029813b041203b40518a6708fa298c2e88d49027a03941ac413d84c21cc4299897881db028c23e846f1fca169c2d58ac50fea2aac12985d91a9226bc0538581185638fc1fb8ce5071a0fe410281bb055203b2051c0a301cb11f42ae83f3085e06641a5823d01c9028e051813d02e20d64398801105ca26ec2998974827b028c23e846f0b4204f413a8e2a827b0d64008856705ca1764398813d089a0fcc21784d9067e02c418c845d12ed06763bc84b6827b0c3c14940a3827a2ac42b380a313ca400422e417188fa11bc71585a104e904f609e80a388fa11bc7f282610b5e169c0b885811856134c02684e30146245a0b8ca3705ca15740cc8561126d04f60b8813d159227a435489b2827b159c2ec82e508ba25ca029c13b041214f409e8053142104f6029813b041204f41aa8a7e827b014c104813b14122814716874f0dca1b2c3a886fb0d56123c2ae82310ace27ec1a58601027a06f40ce825102920fea0cec34b13f61f3426d80b105fe06744af41bd869627ec3eb84db01620bfc4b0819d833e153c13e829c827b12047f2855d05d228341a58cc50dca12042a58ae3141e04f42db851705a504f674a85a7037a1f5c26d850913362e4413d86a5187a0f2468b40b19d2a16bc4fd834b0c02136c266855d06da06741508e1909ee40ba029c13b041214f409d8209027a014c00580b080a704f423e826100a6298c2e8830f144215c470d874d1b7e3ac2029c13d08fa0984029856706860dc418781f103ea153c13e821f0c461b6c2c4808b07860f8c48e8fe9096d07c623e8261129e0c3c23e826106e2170c3a68dbf0aba3a542d582e703e215242bd83a104ce25521d0c26112b10dc650d830f0bb238743a68dbf0d7a252a1a1c47d04c240041878e1d0e9a36fc11fc6bd129904f609e8a67047e0d0c4f5853314c50d0e4e88343047f286451489c905220c3c7e185c2827b08fc09e4355802227ea11fc05306aa08fc1acc2ff069508fe2b3823f0ba2302c187845d1f561d4435589cb17f6273a11fc56718160d644f6823f159d0d662ec845d13a50d561aa856704da271a1aaca9113c62a5c1a1c30f07410c5e2c4808b1891014e029847d14c6299c2e88435077226bc4d289b91c5a0e843a689791b7e098435e893c80a7014c09ec34b13f61804058cc8b146d014e23e84090aba3a54206813d05ca0c3c05885d11f5611743a8874f0e9a3a2c3728dbf0d7a25bc1308053126e24e43bb833f054a313c28583cd12a502c64d389bb052638b4130874d016224fa172c3170ade0ee42ec8a40852725ec4dd83a1136109b62e8845c82770824172829302750816102826c85db2b4c25042e5841204ec3178ee68527275423d81631cbd09662d38d3e846317442ec8a84835f1594288885f09de06bc1a98342836317446a4413b836204ec5218a6504623b8452f8a69144a099c51a42318c1e332c51a413b836208c4504813b10aa3b8451f854d04b23e3c3a186fb147a1444230898284b326ec3308aac8277183c09d8ccb155504ee3078259064205dc6658aad143615a409d42598c1e09642cb8ccb05262ab409dc7eb15521fb409d42938b2e2a5c4cf86251529096630785770bba332c2aa89aa846308240d8823104b23b845078a110a9a281433c8a1284b3183c12c8ccb14f50966307854d04b20c840bb8a0f1996281433c8a7c84b315343078a05199629f47c787430d562fec50789930a9a3e3c3a186fb08c2142c0de875c846308240d8823104b228c451084790ae5096610481b10462183c6658a30846308c445f854d0bda165c12c8f8f0e861cec3558dc7052625fc5fd898885271bec34f81f9061609ec35282e50f5a3cfc29d83c5143d09664c68661146508c677085dd0a0e15dc307855503f7332c4c041b184620a4c12c8ad715b62a24405880d15322b442fb8ad9027713042f6854d0b6a14442e98e0d02761d0c3a086ab0df61b9442f84ef0b0a1c442f281cb06aa0f9c1e081290c8e14ec34b81f903f606c212cc29314860a4c1188259150629c45078a850bee15342da851105da273423c8a7884b328fc0a785f70a9a28f42eb825906b2160c55643598a9a16d42888e0d05db1cec6d88e550e861bec35585d709de0f1c60842598a9a2a5c3f087df151e))) (q (q (ReplayFast.packedGroup 6 0x3c41fc81e7198200cc036807500e2119466b804307f6346c06081c7080e1914345814f1fce0a7c03780b30813129469344078232049c08f8c9b1a421dcc63a43fb99ea07bc07883a703ce09c41d684e50756035c69282bb1a4e127c44e43f99a520e1c1c18d1b074e3452078ccf501e20fe469340f1869a03c468343f999ea302405d81e7198200cc036807500e2119466b804303de34a40e3814f07ee0f9c69043f7824e0e2425180b287cf01d4038827108d90b9621c843305c90f863738c9a84e311ec01c424f82f208ee359867c837f0cdc03e40399a4a0f840df83f90476047c1f381bf026a09c406b83ef0072190c64d80e90cce19fc0bc877507ed00e600584230216326c01c84330872344c2ad824e87f33eec63a43e79a4a348425383e687ef030405b8d1b002a30fa1f3c4b9041109c614f823b85ae06fe06b83ef105e00ec67a812501ae34941f7816302c230fc64d8d27016e0f9c33e86711a4e09c408183bf079e108c2148d190476348206bcd25037e052c6838c0901e2035c1fb870f00750fde0df8d251a0e03c401d82eb1a4e127c6d780a287df3a5c0a78d2702b2056c61f8d1301ba3b0404286af02890f9e24f806887c3127c69343c987c2311c6a383c91a890f861f08c43078e31121f0c3cb0dd90d661ac8ca083ab075461943dd882a11621e6ce85078b00941e1c47b09710f061cc85b28773034c20d80ea876b012464443a186160ed425d43918a9e09f414ec69b0df60a721b8c5650c410b1e315885484730b3411c4187830e07740f282c686df16d42e8885286db11ec25b43679b7e18f42a984ba8623144437e429d8622063c14e4365874a09721acc42b0852351219ec02511dd094e6d98faa837b0cf40de825286ab05a447a420581923a82001c00304090d0e00185a8818b000c0624095800602521a0c0030bdd095600182548107000c041433f8006162a0c4c0030311088e001822280c7000c03140878006021a180c00306010cae001868c8633000c71042e9800622c212bc00304ad0ad600182b485cb000c7c142d5800610ea167c0030d410b1600187908553000c7c6425d80061522127c0030b61090e19a835e82db1c340b64241827e219211ac5670c2e3332119c5d30aca246210bc011121d06ae0088890832301bc47741759996243209bc5e1059e0d9c500410d861e2192071c13f00a50296001823504a9027e2e885d912290236224856c810312d4751407f8c56299a016c0b500590156093809e800716ac237800300aa0aa402680490b4a16ac26384c9088e13c404688070ffe2004401850f17c9015600182a9009a012c02485a50b5613242238055095e12cc04680a480ab150c0018047009a0f842d585a5088e0aa402484c709920154258808d100e200440187e30a1e04da02ac0030b561694223805d00c211a425e4003821a000c040847b0b4a150c2d681ab03221e842f3805502ea0afc03f80e3050a18d4291825d0c5106461a081aa80ab043402a82330006020423d8ae114962f443068bac821b000c040821700aa08cc23d81910c0a04320c8c637021b3f543538a4a80ab08cc001847b00aa2b841044003832206ac302810d0756000a0d5cfcd035504361198fcd08f62b840868bad08f63f341198ae1021a3f6c0c84233810211ec2d285ab05123f4c1c78fd08323064411980039f9a020417485470a7e090c0014233810211ec2a18fcd03561694318862904660ae43e142338b4a150c31481910a7e151c12085bc8357020423d831902222f9c5f48be1094604320c8cfb7010311ec04081ab04660d0c5ed81910f42179c2f488610f4217a426384c902ea0b5457082e5175908ce02a824e83570204343847b0f420eac31b83188103151c29f8fcd0686020412181ab000502067e68343010206ac3d0819186820cfa040cfcd010216b41a182c1165206445d6408186863f3419f847b010208cc0d54081868616b4162808106550d0e19f8605068311ec31b433f9f9a11ec18c83ab0aea2ae218cc4f917ce12945ea41758f4205d20d5c5ad098e13340d5831905810cae2a387a313fe378210bc1eb1e9d0346068810e80072dbc00184c7160a2d4410b8bac8633000c19f853f099a079c36b42e997b23f5a173c48509121f8a172c9ef14950b4e00f805d01e50aa6030805f07210a862c880de8533024439f42958e5e0a6410742938bd6236213ac8f10ba223d2135ca6315861402037c2d700dd036e17582fe80df036c03789fa84a305cc10440db847a3e2432c80db1b9e09ac0378275007a070c27483ab04a1036e32c823d00de22a41358423029e19d413a803d1a0a070c01e8cad190e33241d583af00821cac0e98d651aba19dc06080da84eb0dbc6628d3684d709ac3e1806f007509ae0378e3c84cf0eac01e42519aea12946b241bf98ea052469240f989fa06fa037c0f9047a36bc037847d0c5d08be12889c881f301bc31a408f81f2023a0e4c22f0529041626f8a2281f30f1c1e58c5081ef03241ea8f7c817334c40a48c7680df08f403780b192da36bc81681630afa0f74259863680df01bc058862b02e6072452540b180de183c66589c880df01bc6d7823c80df01bc302834a80df196411e8daf047a01bc0b0815f0c6e0b5c24d860f0846053c25884b30c9e332c2ca8267024e0e1422c8d331882) (ReplayFast.packedGroup 6 0x7c00e805f028a0b6c07a875b010206bc17d82df0bd637740b8419382ce11f4016416784a21d5a016c02d0325012e0c18166805b07cc02d806107fe00b428d804b104a1f5441081830ed61d5c0268c2b04021e52025c04b03f304844b1404b80b601841ff802d0a3604841f1818300ba012c023805f0ede1dc43b181670a9a159c1c583bb07d21d62016c05b00c20ffc0268047081e016c090804b008e017c319802d124e0a3413481f8805b016c03083ff03f618cc3ab818300de0c1c3b5832b005907ee090875700ba016c025801f008e017c319820f01ea249c7fc828703f3003412686190f2904861f1805b00c207e41ff81fb0241083e13381c283f7146c3ab806f001601346158309027e03840fd83251d7d07ee3ab81fb104a1f543ca88210403184c3fa41fb841207ec41587dd0f3a1ff43138af683f71d5c0fd87ef0ff211dc2a841fb8eae11d42dc87cf0f16184c404412183f2016c03083ff07c6060c02e804d003e0074023804900be1dac0a2820905d6103c3b884e1069604843b384410b721da20fcc01f003a07cc0a282eb0eae11ec16981c3096a06ba0f9c49b0eae07a609f81e79f12028a0d7c183009a012422081bd0ed1064e0c18760805b00b43ac418382d21d5a0bec1cf0f6105ee03182c082df0b9c10441678eae11e43b341218ede11cc3b340818242020209ec27b0c59048602e80610a6211a2079c27b0f15005e1718717002d039610c8d8481c30174030846d0769036e402844b0fe9031600887fc805b016c02f824704f600b2047c08f0a5d029e13b8846811b04f44dc408384f6213a015c08d1a3a127c68f40218c0613fa001c0030f761c54053859d0b9e1774010809b0e6200ac52e895904fa15942a7827f081e0fc41f183531bc61624070871b14aa1c2427a402b8056000c3dd85dd0e2a15f442a80210642173c041854f01b628f4227809b004a1cc42ce80a704fe157420783f1018a378c0f483bd01c2181452885171ad5020e001871506421eec2ee802101361cc42e780a712aa036c057840f1bc617d2015c00301360b1c104402182ce08f44394003813615f40b3812101ca0a24104816f0006262c518887304d611d423f82611d263472001c1210016026c0108f490006059c2be818301ca08240038eb71d7e002c2ae860501060abc1de8fe5197d008604d812102ce039410480070016000c2be855d04ba060c0bd8ee902fa181417c83df077a00841f88de3073e1cbc1078295005603cc1a88071204905f604d812100163afa0bdc09b1ba204820b7c00b15a60a145ca822305fa337c15a82bc8243000c0b3806f05ae0224012886910e2213c42b886b10ea144413d844d059a33b46a788a51c25022603788728007026c2ae8003013605dc18f81210afa157412e8089041d048604d8ee10c5605dc18485dd02ce15f42ae825d03160804281850b041205bc0b9886b10d2213c43a88450e3e0a92058c06f10ad026e2be80b10242026c524816f82e621ca090c09b0936043e07688728137026c42a87bb04b218da04dc57d021e048404d860f02dd026e13d809a82df07ec0038e8501da213a04dc54d0ad60c2c0b78e0b0b1e0e8425d809b0d621bec70f86a482df07e43a1869f0df61044352809b1c3d0486090816701da21da0b3c57d016302c4721410f821e048624d8192821f04fc3078a0719963a14076886481d301bc43240e18ab23e7a06dc5650a2206bc384871b0b95035e5fa859281ab159c2a7827d05c6087c38b8316813f23bc7c4809f09020c3c70e874d1b7e1af406a8261118d03567c4809f0ace117446c40a982de082203ac315142d00ee0f9839080730354172810e805b0a2c006401b84ca0614769400d81ae341c00d8d21073209c42368039024200341f783a9003634841cc802d181209c4035813500760bac03a8c3f010a13b41eb833f015101d619180e0805b00e409083ef001a09c41d58d1b081220da00dc27101e2349a006c17d00ea3e640068c3f0036005409a803b001a058c61f400d805a003464d8161087d0036693802d02fa3fa463a80b704e238f409a846d06ea0e3c0068d18805b00b4211817d00723fa463a811f024202dc04d814f1a4e03a464d81670e56042c3398671053e194c33e8179094a036c68d8211075605ec60440e982fa006c0b08bed007500b60be83e11a4e03ec138820902fa00e47f48c750242026c0a784a5099e346c1d58c09005a0efc1e784830912346444d8ee10e2500b6815802d0cbe084433482ff053e03a20becd271a42128c03a412988321262090c27104a103c62518a4b17ea28aa036c06f109d01960c282aa803701b40908c7500ca0f9c6908129029e09c40b081631936349c01c8c3f0852128c05b801b0b82346c33883ab0cfa0d340bc40d79f3201d6138820880db0194164803a80cb071c038806d00ea053c67a846503ce07bc66b8cc11a5205f407883f907f6346c2038d1900ca0ebc68a82bb066a0d1c36486c10d2e1b3428c835d048e0efc5c885cc80cb0e7468d80c1198200cc66b804304e2349406b865701660464093811f1936348463a80d500ca0d5c15d82b709ce141456e4407829e33d41fd8d1b080e079c6608033038e07bc07883f900da01d4038846519ae010c060864b0d061074694840b075e185220ecd2501ae08aa205ccf503de)) (q (ReplayFast.packedGroup 6 0x45af8071173e033c07781d703a22e045a7818506b613ec0c440ef808a02fc08a84c3098218ec366835f084e2ea2067c02f01dd01c619b83d3074a01c2000c1cb000102f60a7800516da02fc08a805706f62e7c19b83d3074a2ea4251807116be018434986910d1619f40bc8331018e02560378b81028a2c9a038c2ab03160972030c4c5098201c200cc00516da00640308bab03de0152038c1b30492092c5cb8165162d01860e3838900022d7c0f0805586622e02000c14f017e04540008b1702ca00ce1978b968003010c26284c1049606cc34886950c76197c000809c803301c47304005800a00643738ba2803300cc00c8b81000a3e8c59380c700c20e8c5d3841500aa2d3c5d480950dea05f47988baa812b04543428069162e01ce0af846280ab074c0c18f6f0cd90016019801917020e4c02a8ba3000a0186253805f87462e9a02ac0cf025e017c02686e3038e07945d58b5f00e62d3a00cc1eb00310016019839300c22c9c2118005010e0e245d5804d020e0152043c115017a0f7423d8ba680ab0b2459380550066045402b837b173e0cdc1e98ba9074a02545a781830d1619fc0348087162d025619b83d309ba0252002c44900660e4c03084230de21bd40be8bab009a00141bd8b9f066e0f4c8048364800b01540198005017603be1d38b0280c3108c06781150256018402680490dc62e045d581c703ca2d7c5a780731746178c1c4816d02f9034679e8b26818f051c0a48b0307562e9a02acf3d164e051c0a48b03075e2e9a002cba3022a2c9c0028ba708f601540a78e6100e20cb45cb8ba91bea056458b4005806210541ee8e470dd61bbc00286670c960b2c077409388f60822019cba100662e8c025c4ab030d00ce2938b81174204bc1ca8033175607b43a3804b162e032c58184690986108c21b8ba9173e1b4c3318092806704bc0608115098a130c0ed838700662d3c0f28049018e032c58b8b03007e00bc245807b024e034431c403383b600cc09386e680e700cc2608119024e01cc36a418786da082200cc393019e00620c1c4c5097e0a8c0cb417d898212fc2f181db071214820b7c4c3097e105c1a4416787323dfa093c437173e011408a811906fa085208cc4c30982108c21b8b9f06fa0d7a08ac119167a047c59381251702049c5d181150071051626284bf053e0acc0cb8b4e8243005c424411b9f261cec6d880e782360b8407381210bae21c409f882f1dc6066c43341218ace048470d40e78ace17240738e1a823721941878fab10e9039e18a8241105d005e43a854f04fa17440738017034e0c4c08d884e81cf145c43781450a1617442a7827d0ace38640c780e7021a386c3a8869b043a07d443240e7828a144428b850b0ba209f4108860f10de21c40738e191d4e03cc0ee82530e720c246dd884f030e2a046404145828a04341b78876828b21dc1b78121827e36ea08dc28110ee21942a7827d0ba2069c184841f0a9e09f42e882dd0e361b9467c8856820b10540a681a8820716ec18782cd05b103d6326872d0a6903ce43a82cd10ad039e17c80db0c6a374a02ec14300b9027e079809f00de0d5204fc1f1013e251c03780d501ce05a4478853311c1039e037816911b1027e07a85a30f0e002c037832906560bec45482d70206274c04f80e718ee0a4c08284951905040e07a85a30f0e002c18485c705f6080c2af8c2102d201bc47540d78412035c2c640d5813e035207ac2fb0c1227dc31a40d590d228dc29e81731455027e04f860f03e1027e24080f5013e03544a6826110b201bc0b488da81ab12042ae80d5140d027e14f886900de05a404f88f681eb12042ae83d110d201bc0b488e4802f159c00b40f380160bf42188f2708fa18d2072c54d088a0d9c38c84a90d49038e2da8e0f17f5038608c8e710205017e097805e81b70be41108dd3018b12cc258836c811f09ec0064081800e082203bc2890a51007600e82ec80c300744df405f803a046a02ec01d09ad016e00e84ca80a70074106404d803a1282025c01d1c95012600e8076808f011c104401f8be6007a023c173105d00b623c88e4803f23cc00f860f1996239200fc54d1d0a197477088e708c623c423888ed0b6a14542fe84530e861aac119401d8eae012c00e802d0c56094200ec04902ce1d5c0c1801f0ed201bc023804d003a0f6c3f188050096016c02f849b00a60be418d828b01e6116a024c04b008e013400e83db003e060c3ab804900ba1d94037808f02cd017600e804d008e073c071805d018a038c02e882504120204070405d803e007402e804d008e018424780e501ea082406d846b0489036e00f80da81eb1d5c037804b008e013400e83db003e0124047c49b00a6023c17c81bc81cb011c026801d091e1d5c037800b00960f6c00f80e10936014c17c89f681c3007c02e8061041211ac07040e3808e013400e83db003e060c02e805b00be01843b8822d003a060c02680470eda023c122844d0ecd023e00f852c8097012c023804d003a0f6c3d8404b83060394104801d009a011c071876f009611ec04740e38eae007c0728047009a00741ed80e281cb05cc3ab40e1803a0134023804907ca03940ea40818936011c026801d07b6007c0b7880f09061fa2016c04d003a011c1ed817c803f3e24070401d8326059c0fc802d0242060c3ab805d00b6) (ReplayFast.packedGroup 6 0x35946b98d6d025e059a00cc019003635b200ac0c1002a359200dc0050dcd0066224801387860822002cd75000a35b42518012800b04bc0028d75002612944fa8d6480270824002c0050936004c6b284bd018210dc6b1804506f200646438031023e2d6c00984bd08be04bc0e380490036004c73b84bc80370064643811f002612f421b8d631aca126c0a7801b007a0584065843e80370de400286508033004c25e843900c5004e1e18015093639dc097801b08460064009401b9ee6083a00cc12f024a047c69b8039190d00561f980188027053c0028d7502f219f436c8496800b001400a8012800b0f0c00240138026006c1df8d75086e358c1e782051895006e00283c31e0200141df8d7502be312c1e583cf1aca358c1c6836b078612bc7f24013800a0efc6ba8d65097a0f1c00940058412006c6ba84a5094635940028d6c803735d400d80f11ad9006e1df8d75086e358c1e383cf1aca08dc6254015802a057c6254019817e02ec05b8d071826312c5c883ad04ad00566ba83bf079e004e0148d62801f024c6b9400983a634da000c03300022cf400d8b2701a6004c5d18015006e19cc0008b3d00362c9c3338013174600245cd800f074e2c0c082805e8027006400d8b27001e031c01a8b03017600cc0098b9f00022cf408a849b02f22ea433e842d04c50066007800917360e8c5d38209093e2ea2009c0351606000459e801b164e034c00c80091736010426284c3066e2ea400e9027084600bc58b807b02ba004a017c03f00122e6c19b80351606003c5d4801d204e108c1d18ba7005e053c102403f806a02ec581402f80362c9c0a68001167a045419c8098803b000459e801b164e034c00c800f00820efc1ea8b17016a01ec0ae801c803700bc099801b001d00be007800917362e8c01a8b03005e017a01ac00f00120e9c5cd402f805e12745d4402f802a000459e80330176052c070401980122e6c067800f974203040078ba300122e6c0008b3d022a130c00c8b0300662ea42528035164e034c0a381790cfa19fc34186cd0ce21a2c37081a516422e7c211802e8033000459e8019174200245cd83af174e003c5d18fe9164e05240008b3d022a08ec115402f866e3b5c1df86510346015c5d58f71206a00ba01ac00f1fd22e8a00ac001002a2cf200ec4c50986121a007cba10892012a004c009003a2e8c25f84c307020d242098ba708f62fd40078a4a805f2e040c18b4e803b00bc5d08001167a3fa459380d30012130c25f8033003a126c2578ba7083619ac02883488067000400c8b3c803b00bc5d08399003a3af45c0401d9fd22c9c0178ba1018e000459e801d174e106c0db401d805e2e8400484c3097e0ea41a3838317560cc41968b6d172e095400e402f898612fc004837f068d006e1e08bae803305545d44009806a000459e86c90d821a5c32d800906ea015c1c0837f07060ddc5d18ba117562e7c00c8b6d00362c9c01780c9019a2c5c581815107da40ac123824b077e07145af401b8ce2000459e8041098a130c069801b0c72053c0a8807900ce2c5a017c4c5098204cc2cf81b516bd00660048377173e0e0c5d5837f17420e045d186b50cde1b0432d8001167a04540268133164e031c1dc8ba7095e3ebc1d580f7077e2c0c58b88d7205500260048ba300323fa45934019806a1ad400c86c10ce2006e0008fbf167900660008b3d008204540a88153162e2e5c0508b6d017e01640e581d903a22d7c5d5801b169d002635a866f00022cf40048b2701a6105c0c080c702922e845d384ab012500262608001167a1b04366802f173e00d435a86710cb61b2437a868f008204547b9806b02622e040be8bab003201640e981cd03ae2d3c5af8b6d030a13f407c8727048e096c5cb8b1702a603f4004809c805f10ac1cb4019898a12fc02780bf01762db458182831a0a08440ca8b4e802b10a45d440019752000400a849b094a128c5d08ba3000b0e643034001802a00140008b9b0986130425f842302122ea42518ba31eea2e7c1bb82430d9e1b0c1a34015800a05845cb8ba900322c9c7d1802f0846005200cc0051752057c58b8001173600645d18381022a05bc361867f00d2031c0c3402f9f46373c00582d5055a0cb45c04019825e40842118437175200565cf800117360ddc26082430da21bdc002814f02be058458b8b97079e04a2002c0051cee2e8a002c0050b222c9c0008b9b022a0e0420b816f0d861bac22c842308c500160028ba3001f128c5d44005800a2e8424d83b2800b12945d44001802a16445938031000a2db40008ba1018604547618e7708c62e045d184230956075c1c280870de21bbc34786f5001e192c0c1817d173e010c5a78bab00ca2d7a00ac00516da0584019400180022e8c73b80150936000412f8ba2802b03440a78019173e00145b680bf00022e8c0978115018e05e433e86cd0d222ea4810812f09861304211811906be0d845d58057079e018458b8b5f03c6005200cc001174604bc21b827880030e4c0028b6d003200bc0008e61025a0152017c031005e2c9c581812b019a0122000c00117560e240028b6d03b2053c00c80bf072604540778b9f066e2ea425180710846041c02480cd01922c0c58b8213007e1bbc32283f70662021c345809480e304547d1807d164e2c5c063803f016500060028b6d017a)))) (q (q (ReplayFast.packedGroup 6 0xb1201dc54f04fa159c02185d1018a003c7d588fb034e1d443a9803d0a16147c28e869b0c820d1470c803b0722063c199854103ee086c16682d1008e036c02088d902d203ca023c08b017627143d582b90c92005c4e1865f02d2051c0a5832702c602746134043818a0c3c0fa80470ace09f47d588fb0ea200f40218344808f21cc47782e1008b126c0f340438a9e0a72017c62f001e18da016c8f5005e00b4417402f8ace09d447885b50a9a17f43a187410e761bec3728db11f560c24140860b0e06142c28888ed119e050c0a0813711ce239419686a280533e241e2402385fe001200cc9470161004e285851710a200f2007c60f0022003c503862b0c1e004451a80190b6a004c477854d1c161cec6e388e5119226041868301047d006630785628027183c0088a33001e126c009871501460064315809b0c1e004451881ab143228bc0718a288027006430780110c5628c45178a350026260200cc60f0022003c503860f0c5600442bb85dd02ee0c8451a8a310aaa2602009c27b06e1003e09f8029002603143158019052623bc0078daf01e600941b68205005e0892007c00f018a397a00cc00f018a397c00789270052004c16482e1018a36bc0218023050a1154012836d07c606b402282850d3a006424886548047010c00780c51fca01740a080531b5e249c2bf8273004606e4421833d096d010e062800f05c20132014c0c50051010603780f2804715fc70b4013804622a40098043018a01040a780290d8d01060078043027e03144178171017233140e440138026003c062813f1cbe3a02009cf1f00e6003c0bb8f1f0086008c3158d0d008e0db41f1804100262aa45558aaf155a27942b283108027004c6508ca3084e327a023cf1f004a28c2021c2d70047003c0628927027e012401180430096011a021c00f124e031414c8285105e010c11382b1012d010e7a082828047003c0628e5f018a0b84007813f0092010c14b82bf009a20bc7f282ef02ee249c6d7805d06e60634011836d207a077c0dd8701053101366d78e5f040a12dc01284548093003c021813f052e0314024804b01be397c7848ea0809702147a08e5f01550126021813f052e003c06280491d860a82024c9270d8e011c6d78fe500ba012410582b1045240f40ce8282808f081c2bf82a704dd010e007813f0086031402385451c71011e49382851bf60abc15c8047009605c400e8ce902b633c2025c2cf05061b1c0358e60808f0a1441782990331010e0078927040e15fc809819f034205dc2bf869903821b12011c4b5004a0f24480400f8c3e0c640628309063e187c30e8023105e0c7417882eb05c2010c0238f4105060ba4007404782f60db41f1804480870a1416b829319ce024422a402385d60c7c18e8309008e010c7ee86810246008c00e80d880870bac179831f063a01340258ec31cee39841cd836d15a603cc15480230085012e18e804a809b0c7c18e859100970c64024c285003a1a72023c04711ae3e2423140479fba02b4007806306d9011630780110c56085c0ba890b11a216d42b5813c808700746734041871a3de201fc485091900f65298041008621bc523803f14b2011452b813f007a283405184450e2a261a022c03f0a7a296201fc03f008323ac0b4886e807f00fc39d886f047a25b40208a56808705cc43740419c1a16d452a403f8ace36c4020803f11d5010618a8ee31c760fd450e8a51033628ea01fc13f141a0c3c7d58a54807b11e4516403981b601b201bc0a9008d00d628b83fc80670c140024031821a21e2017c84b08f208ba014c0dd1b5e044a011c203076d007e79a80e6803b213c04180a68037144c104401982ae023200ac003003d004e07d8358801f04ec0114009805a23ca002c0091ada00142518d74800b00240028539001e00246b68005195a004c64380d30032005400d88aa802b003c00c80091ada00146568013190e034c20a8d73003a005408e401d800a006e0a7801d11a500660048d6d00260e141078d64802b11ec5fa400f802a004c00480191ada321c20a800e803300146568013190e034c08b80eb0cca19c408040158012001429c4009800a32b40098c87022e006c24d80150032093c01480091ac500a600d80131aea083c6b2802900ae006400a849b000a32b464380d3022e0f1c21680ff0cee1b841f54009802600f4014838f005e3414065805b00123322017c029001a072c0ec81d119b635dc0328cc88053006c00a849b000a32b40098c87022e00c40208029189600cc1078d65005e35d41e58b5a8067006400d8015093600146568013190e034c08b8031008205e4059867d005e19c46b2872b095e108c6ba8d73085a19ac6b18d5d07e63b5a014c0190036005424d8005195a004c64380d3022e00a40178d65095e083c6ba8d7302f219ac33e8d5d0ce21cac211842d037e358a017c0190036005424d8005195a004c643811706fe35741278013007a0ebc0e140298032006c00a849b000a32b40098c87022e00c402080b30c7600f400e86711e3601bc0b1872b124e108c051401d80260b3c01e401b8036359410484a51ae9006e009820f0512108c1cc8013190e0014656846d026a34dc00c8811021500660028cad02aa35d2009cd750026126c25284a31aca04446b640139fd2004a002c0051aea0064252849f0946) (q (ReplayFast.packedGroup 5 0x256c2a68c1b0e8a119c015878304622562015c00112b604fc0728948804b00044ad802388ee2112010c8c7003b05ac422401992ae00644994011800200ca001c00106060012000c00102e600ea000c00112da21aa000c0110002183c31a803b090a108c0218003156601bc14480d71b49000e00880010c1e18d402188dd027e008a000c03b02e621e40108043027e000c0088599068611fc1a5846f0056169c283884f003a09ec17e887f14c6000442b4021802211fc4b68076800711fc001401b8e060c3403a4003800636bc00886350512006a001cdaf002211bc72f82090512168400180210a520c7430882eb050a02b4231802b11ae0a62010c46f081a19746d78011051208242be8021068100060088209008a011c0218035000600445fa82cd052217c414f806f0b761aa44278715004a21ac2ea840301ea00045c68bdf0c0a27c44ff8bd707fe12a45e6404780860a7c0444045853e010c0378868806b00d409f8042806b00d42e882cd053e010c0378011008a21ec29a872d1b62039c43f4045853e01bc0264035853e00d4021c011006d00ee0088208806b01bc43c4011802227ea00cc285011d004600c801101aa01fc00cc01914c600d4090801905ea00e624d81e8806b006443a80c50032098403782f48033031400c803504c206444394035806a255c00cc0c500320d1401a803900760c3c7d58953015e1744023833b051e26d44a6403b8072031400c834504c2157c187803d16e2145c610810303fe25ba01cc0c50032003c01c803b013e219201dc4310b46157c1a282030f0e0c24610803c8073031400c8345006a254c01c803b12922dc418d8932807700e401a806f108900e60628019068a00d44a980390082010a01cc8bd00330064062860307a2251c01a8845008a00e200cc03b00de01240258019009b14cc434404b978e012601d806f0c0200d406280490c222112024c0e9007700ec49788ef009223640b488568093159c136403b8c0200d406286110075011e4a9804391f608e41614041862a231a01dc845007305a44634035807200d420040398086284401ac27d0ace1744062803b06120c540248039007a04e42db8041006900e6024803b06260c5402382070072233a024c03b001e012a020c2db00822362023c0470e6a00ec1898315061208442e8800f0096036c00b806f0526233c46c85bb19f21c4428588ed1c320774024404b862a126c3818f89014600c2023c03b06260c542a7827d0ace003c24d86fb0b0e1eb42858517007a011c38181e7002d01262bd86c50d11011e70c85c70aae084406d81dd002e01bc47688cf0af62a04282834f0d6e) (ReplayFast.packedGroup 4 0xcc4328875001a001c10483b110f2007c0058e9f10aa21ac417886709220a6c77083731c8221c200fc0070412007c1d88879079a21ca00fc87510ca003618780408017001c104801f001e3b84013884f00220014011800b2046003413d8872804f213c4328d530079007e43c8865109e06c443a400790e6007c0178006803f2194072884f004e15346d78471003e21e2013c8650022126c01d832b10d6009c01f80311af9009e60585f7093600ec002854d06120294006887902fe0da44468027110101061b78872802300bc008400180020f62017c001005d00ee0008632806b00045214033800221da015c001149900a60008a6c804b0004532402380020c0a004c001001100860078028803b177c0078c3a8033000447940158002256c00a884508f2253200ac01512a200647c4894e8033000400c895d0846255c4ad801d118e01042498234803b00540768844803300544a8800f003a392400c401d802a25440078010802b0054000895b004600044ae801d004225244ad80250e7636c46e383628043000400e89490042253c202895d12b612244a5846f033611c42688954803b007409f88c68043108c01540158002255c4ad8021003a0052015c95d129e2534000895b02fe255a012c5fb1e562562010c94b004200044228025029e))) (q (q (ReplayFast.packedGroup 3 0x1d043728003001a0822001c00905c2003c001400d9b6e23c2004c0370032008c0088015001a00242fc87410dca2394170801d11ce23c400080130549003601182e10032006c47a800d11ce17644298000801300244174023803216fc2da890c802308441708010804304fc01b801f8042000651888ef08aa009400f8473093616fc2fc873b1b8e008c00086bb1315008e22a8a67004a007c23985bf0bf21cec6e38db1061e0d8c31f8e3b090a296c51f819b1441007e477810f1f1215e2006cf89001a0b84307802d08a90036104800d0e9a18f47ab88e4801b082430787031c7618fc471819b11d9002e1aa8878800f) (ReplayFast.packedGroup 2 0xaa005c0050016004c008c007002e046c0088856802705a4001401185ee0052005c00d0015003e7788d7c801b007c000802f0101002601080068007000c4708021003200b400040038012008c170801911b20a44001801b11ea07f413a859a80070b8400188e70bbe00bc61d40038012236400c80011f26)) (q (ReplayFast.packedGroup 1 0x440024003801600bc001400b807204fc003400380020034001800b0052004c00784931f1200d2007c003001a00a418a800f0009004e005803302e6) (ReplayFast.packedGroup 0 0x100060942000c0010066001c0108879000a00240018634800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23276 : (runProg 6 (evenMask 217) (s23276,get4 s23276 0) p23276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h77 h78 h91 h96 h102 h106 h109 h111 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u80 := (R u16 Z758 16)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s23276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4600,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R Z5414 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2083,Z6818,Z2083,Z2083⟩,Z3197⟩,⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4849 u78 78) u106 106),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨(R u32 Z1202 32),Z5552,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u102 Z2388 102),(R Z7133 u30 30),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3471⟩,⟨⟨(R Z517 u27 27),(R Z5008 u120 120),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1548 u96 96),Z5986,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2660,(R Z7648 u30 30),Z2660,Z2660⟩,Z3776⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1833 4),(R Z6493 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2848 117),(R Z7811 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4716 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5460 u27 27) u91 91) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2160,(R (R Z6882 u64 64) u111 111),Z2160,Z2160⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z306,(R (R Z4885 u78 78) u120 120),Z306,Z306⟩,⟨Z1296,(R (R Z5747 u120 120) u124 124),Z1296,Z1296⟩,⟨Z2459,Z7243,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u4 Z560 4),(R Z5044 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1599,Z6122,Z1599,Z1599⟩,⟨Z2690,(R Z7681 u64 64),Z2690,Z2690⟩,Z3833⟩,⟨⟨Z905,Z5261,Z905,Z905⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6545 u30 30),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u121 Z2933 121),(R Z7843 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4286⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4749 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R (R (R Z5478 u27 27) u91 91) u124 124),Z1125,Z1125⟩,⟨(R Z2237 u111 111),(R Z6982 u30 30),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3339⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z4902 u78 78) u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1337,(R Z5782 u106 106),Z1337,Z1337⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3632⟩,⟨⟨(R u109 (R u77 Z644 77) 109),Z5071,(R u109 (R u77 Z644 77) 109),(R u109 (R u77 Z644 77) 109)⟩,⟨Z1720,Z6206,Z1720,Z1720⟩,⟨(R u117 Z2741 117),Z7712,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3876⟩,⟨⟨(R Z967 u91 91),(R Z5308 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1978,(R Z6626 u64 64),Z1978,Z1978⟩,(R u57 Z2953 57),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4796 u78 78) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,(R (R Z5502 u27 27) u91 91),Z1165,Z1165⟩,⟨Z2275,(R Z7034 u111 111),Z2275,Z2275⟩,Z3386⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4952 u27 27) u91 91),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1447,(R Z5843 u120 120),Z1447,Z1447⟩,⟨Z2607,(R Z7626 u64 64),Z2607,Z2607⟩,Z3692⟩,⟨⟨(R u77 Z743 77),(R Z5112 u124 124),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1791,(R Z6410 u30 30),Z1791,Z1791⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z7751 u30 30) u111 111),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,(R (R Z4064 u27 27) u91 91)⟩,⟨⟨(R u68 Z1004 68),(R Z5337 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6686 u64 64),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,(R u121 Z3039 121),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4616,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),(R (R Z5422 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2125 121),(R Z6828 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3206 u125 125)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4861 u78 78) u106 106),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5558,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2409,Z7141,Z2409,Z2409⟩,Z3488⟩,⟨⟨Z532,(R Z5016 u106 106),Z532,Z532⟩,⟨Z1553,Z6002,Z1553,Z1553⟩,⟨Z2665,Z7654,Z2665,Z2665⟩,Z3787⟩,⟨⟨(R u65 Z845 65),(R (R Z5217 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z6506,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2883 u64 64),(R Z7824 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4730,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R (R Z5464 u27 27) u91 91) u106 106),Z1108,Z1108⟩,⟨Z2196,Z6905,Z2196,Z2196⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z328,(R Z4889 u78 78),Z328,Z328⟩,⟨Z1315,(R Z5756 u106 106),Z1315,Z1315⟩,⟨(R u16 Z2469 16),(R Z7252 u30 30),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3585⟩,⟨⟨(R u4 Z566 4),Z5050,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6130 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2716 u124 124),(R Z7687 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3841⟩,⟨⟨Z914,Z5267,Z914,Z914⟩,⟨(R u102 Z1964 102),(R (R Z6557 u30 30) u111 111),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u121 Z2938 121),(R (R Z7850 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4314 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4765 u78 78) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R (R Z5490 u27 27) u91 91) u120 120),Z1134,Z1134⟩,⟨Z2242,(R (R Z6998 u30 30) u111 111),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u68 Z367 68),(R Z4917 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,(R (R Z5787 u106 106) u124 124),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7530 u30 30) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3639⟩,⟨⟨(R u16 Z665 16),(R (R Z5088 u27 27) u91 91),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1736,Z6350,Z1736,Z1736⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),(R Z7722 u64 64),(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3880⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,Z6646,Z1984,Z1984⟩,(R u121 Z2979 121),(R (R Z4367 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1176,(R (R (R Z5506 u27 27) u91 91) u124 124),Z1176,Z1176⟩,⟨(R (R Z2292 u106 106) u124 124),Z7049,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3415⟩,⟨⟨Z461,(R (R Z4959 u27 27) u91 91),Z461,Z461⟩,⟨(R Z1473 u13 13),(R Z5859 u120 120),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2611,Z7634,Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z5188 u120 120),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1808,(R Z6446 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2809 53),(R (R Z7760 u30 30) u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4088⟩,⟨⟨(R u68 Z1012 68),(R Z5381 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2047,(R Z6710 u64 64),Z2047,Z2047⟩,(R Z3075 u64 64),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,(R (R (R Z5427 u27 27) u91 91) u120 120),Z1076,Z1076⟩,⟨Z2140,(R Z6844 u30 30),Z2140,Z2140⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z251 u38 38),(R (R Z4866 u78 78) u106 106),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u57 Z1242 57),(R (R Z5714 u106 106) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2419,(R Z7169 u64 64),Z2419,Z2419⟩,Z3498⟩,⟨⟨(R Z544 u91 91),Z5022,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1561 32),(R Z6018 u111 111),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2671,Z7658,Z2671,Z2671⟩,Z3801⟩,⟨⟨Z882,(R (R Z5221 u27 27) u91 91),Z882,Z882⟩,⟨(R u68 Z1854 68),Z6518,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2920 57),(R Z7832 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4235⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4740 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1115,(R (R (R (R Z5469 u27 27) u91 91) u106 106) u120 120),Z1115,Z1115⟩,⟨Z2212,Z6913,Z2212,Z2212⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨Z333,(R (R Z4894 u78 78) u120 120),Z333,Z333⟩,⟨Z1326,(R Z5760 u106 106),Z1326,Z1326⟩,⟨Z2492,(R Z7280 u111 111),Z2492,Z2492⟩,Z3594⟩,⟨⟨(R u68 Z586 68),Z5056,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z6146,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u53 Z2725 53),(R Z7693 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3860⟩,⟨⟨(R Z938 u27 27),(R (R Z5274 u106 106) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u102 Z1969 102),(R (R Z6566 u30 30) u64 64),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R u121 Z2945 121) u125 125),(R (R Z4328 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4773 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1151,(R (R Z5494 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2252,Z7018,Z2252,Z2252⟩,Z3372⟩,⟨⟨Z387,(R Z4927 u106 106),Z387,Z387⟩,⟨(R u32 Z1413 32),Z5810,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2576,Z7567,Z2576,Z2576⟩,Z3645⟩,⟨⟨(R u16 Z710 16),(R (R Z5095 u27 27) u91 91),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1762 u106 106),(R Z6362 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2758 53),(R Z7726 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3884⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5323 u27 27) u91 91) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1998,(R Z6662 u111 111),Z1998,Z1998⟩,(R u57 Z3000 57),Z4398⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4808 u27 27) u78 78) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1180,Z5533,Z1180,Z1180⟩,⟨Z2348,Z7109,Z2348,Z2348⟩,Z3422⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4963 u27 27) u91 91) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u77 Z1485 77),(R Z5867 u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2635,(R Z7640 u111 111),Z2635,Z2635⟩,Z3730⟩,⟨⟨(R u32 (R u16 Z770 16) 32),Z5194,(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1816,(R Z6455 u30 30),Z1816,Z1816⟩,⟨(R u53 Z2820 53),(R Z7764 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4118⟩,⟨⟨Z1023,Z5398,Z1023,Z1023⟩,⟨(R u102 Z2057 102),Z6737,(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1095,Z1095⟩,⟨Z2152,(R Z6873 u64 64),Z2152,Z2152⟩,Z3237⟩,⟨⟨(R Z275 u78 78),(R (R Z4873 u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),Z5724,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2426,(R Z7235 u111 111),Z2426,Z2426⟩,Z3527⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5038 u120 120),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1573,Z6070,Z1573,Z1573⟩,⟨Z2678,(R Z7672 u64 64),Z2678,Z2678⟩,Z3827⟩,⟨⟨Z894,(R Z5231 u120 120),Z894,Z894⟩,⟨(R u68 Z1862 68),(R Z6534 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2928 57),(R Z7837 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4745 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,(R (R Z5474 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2225,(R Z6972 u30 30),Z2225,Z2225⟩,Z3317⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4898 u78 78) u120 120) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,(R (R Z5776 u106 106) u124 124),Z1331,Z1331⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z7290 u111 111),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3615⟩,⟨⟨(R u109 (R u77 Z638 77) 109),Z5064,(R u109 (R u77 Z638 77) 109),(R u109 (R u77 Z638 77) 109)⟩,⟨(R u65 Z1694 65),Z6162,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),Z7701,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3868⟩,⟨⟨Z944,(R Z5281 u120 120),Z944,Z944⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6610,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u57 Z2949 57),(R (R (R Z4354 u27 27) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4789 u78 78) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,(R (R Z5498 u27 27) u91 91),Z1160,Z1160⟩,⟨Z2264,(R Z7028 u111 111),Z2264,Z2264⟩,Z3378⟩,⟨⟨(R u65 Z421 65),(R (R Z4937 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5815 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2600,Z7586,Z2600,Z2600⟩,Z3663⟩,⟨⟨(R u16 Z714 16),(R (R (R Z5099 u27 27) u91 91) u124 124),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1782,(R Z6398 u64 64),Z1782,Z1782⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7736 u30 30),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z4056⟩,⟨⟨(R u4 Z989 4),(R Z5330 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2024 u101 101) u111 111),Z6674,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,(R u57 Z3011 57),Z4414⟩⟩,⟨⟨⟨Z175,(R (R (R Z4812 u27 27) u78 78) u91 91),Z175,Z175⟩,⟨Z1186,(R Z5542 u106 106),Z1186,Z1186⟩,⟨Z2367,Z7119,Z2367,Z2367⟩,Z3428⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5002 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1533,(R Z5871 u120 120),Z1533,Z1533⟩,⟨Z2647,(R Z7644 u30 30),Z2647,Z2647⟩,Z3754⟩,⟨⟨(R u16 Z780 16),(R Z5204 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u4 Z1825 4),Z6462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2844 117),Z7783,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R u53 Z1038 53),(R Z5408 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2065,Z6743,Z2065,Z2065⟩,(R (R Z3181 u30 30) u64 64),(R Z4584 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4604,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1058 117),(R Z5416 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2086 57),(R Z6819 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3199⟩,⟨⟨(R u65 Z207 65),(R Z4857 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1205,(R Z5555 u120 120),Z1205,Z1205⟩,⟨Z2406,(R (R Z7134 u30 30) u111 111),Z2406,Z2406⟩,Z3472⟩,⟨⟨(R Z518 u27 27),(R Z5009 u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5989 u30 30),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2661,(R (R Z7649 u30 30) u111 111),Z2661,Z2661⟩,Z3778⟩,⟨⟨(R u1 Z825 1),(R (R Z5213 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1834 4),(R Z6494 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2878,Z7819,Z2878,Z2878⟩,(R (R Z4193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4718 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R (R Z5461 u27 27) u91 91) u124 124),Z1103,Z1103⟩,⟨Z2189,(R Z6883 u64 64),Z2189,Z2189⟩,(R Z3259 u125 125)⟩,⟨⟨Z316,(R (R Z4886 u78 78) u124 124),Z316,Z316⟩,⟨Z1302,(R Z5748 u120 120),Z1302,Z1302⟩,⟨(R u16 Z2461 16),(R Z7245 u111 111),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3563⟩,⟨⟨(R u4 Z561 4),(R Z5047 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6125,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7682 u111 111),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3835⟩,⟨⟨Z908,Z5263,Z908,Z908⟩,⟨(R u102 Z1961 102),(R Z6549 u30 30),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2934 121),(R Z7845 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4288⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4751 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R (R Z5479 u27 27) u91 91),Z1126,Z1126⟩,⟨(R Z2238 u111 111),Z6985,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3341⟩,⟨⟨(R u4 Z353 4),(R Z4903 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1338,Z1338⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7512 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3633⟩,⟨⟨(R u109 (R u77 Z645 77) 109),Z5072,(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1726,Z6210,Z1726,Z1726⟩,⟨(R u117 Z2742 117),Z7713,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3877⟩,⟨⟨(R Z968 u91 91),(R Z5309 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1979,Z6630,Z1979,Z1979⟩,(R u57 Z2955 57),(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4798 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R (R (R (R Z5503 u27 27) u91 91) u120 120) u124 124),Z1169,Z1169⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7035 u64 64) u111 111),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3390⟩,⟨⟨Z440,(R (R Z4955 u27 27) u91 91),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5850 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2608,(R (R Z7631 u64 64) u111 111),Z2608,Z2608⟩,Z3696⟩,⟨⟨(R u77 Z745 77),Z5147,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1802,Z6418,Z1802,Z1802⟩,⟨Z2806,(R (R Z7753 u30 30) u64 64),Z2806,Z2806⟩,Z4068⟩,⟨⟨(R u68 Z1006 68),(R Z5370 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6694,Z2030,Z2030⟩,Z3072,Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4617,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R (R Z5424 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6830,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z3208 u125 125)⟩,⟨⟨Z228,(R (R Z4862 u78 78) u106 106),Z228,Z228⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5582 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2410,Z7143,Z2410,Z2410⟩,Z3489⟩,⟨⟨(R Z540 u91 91),(R (R Z5017 u106 106) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1555 32),Z6006,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,Z7655,Z2666,Z2666⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5218 u27 27) u91 91) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z6510,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7827 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4732,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1110,Z1110⟩,⟨Z2198,Z6906,Z2198,Z2198⟩,Z3293⟩,⟨⟨Z329,(R (R Z4890 u78 78) u120 120),Z329,Z329⟩,⟨Z1316,(R (R Z5757 u106 106) u120 120),Z1316,Z1316⟩,⟨(R u16 Z2472 16),(R (R Z7254 u30 30) u111 111),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3589⟩,⟨⟨(R u68 Z574 68),(R (R Z5051 u120 120) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1611 32),Z6134,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7689 u30 30),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3854⟩,⟨⟨Z915,(R Z5268 u106 106),Z915,Z915⟩,⟨(R u102 Z1965 102),(R Z6561 u30 30),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2942 121),(R Z7851 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4315 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4766 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R (R Z5491 u27 27) u91 91) u124 124),Z1135,Z1135⟩,⟨Z2243,(R (R Z7000 u30 30) u64 64),Z2243,Z2243⟩,Z3355⟩,⟨⟨(R u68 Z372 68),(R Z4918 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1405 32),(R Z5788 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3641⟩,⟨⟨(R u16 Z667 16),(R (R Z5091 u27 27) u91 91),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R Z1738 u38 38),Z6354,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2754 53),Z7723,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩,⟨⟨(R u4 Z976 4),(R (R Z5318 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,(R Z6650 u64 64),Z1986,Z1986⟩,(R u121 Z2981 121),(R (R Z4368 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1177,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1177,Z1177⟩,⟨(R Z2293 u124 124),Z7086,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3417⟩,⟨⟨Z462,(R (R Z4960 u27 27) u91 91),Z462,Z462⟩,⟨(R u77 Z1476 77),(R Z5861 u124 124),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2613,Z7637,Z2613,Z2613⟩,Z3726⟩,⟨⟨(R u16 Z762 16),(R Z5189 u120 120),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1813,Z6450,Z1813,Z1813⟩,⟨(R u53 Z2810 53),(R Z7761 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4108 u120 120)⟩,⟨⟨(R u68 Z1013 68),(R Z5386 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2052 u38 38),Z6719,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R Z3078 u64 64),(R Z4553 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4678 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R (R Z5428 u27 27) u91 91) u124 124),Z1077,Z1077⟩,⟨Z2147,(R (R Z6847 u30 30) u64 64),Z2147,Z2147⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z254 u38 38),(R (R Z4867 u78 78) u106 106),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨(R u57 Z1253 57),Z5718,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2420,(R Z7172 u64 64),Z2420,Z2420⟩,Z3500⟩,⟨⟨(R Z545 u91 91),Z5024,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1562 32),Z6022,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2672,(R Z7659 u64 64),Z2672,Z2672⟩,Z3806⟩,⟨⟨Z885,(R Z5225 u106 106),Z885,Z885⟩,⟨(R u68 Z1857 68),Z6526,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2921 57),Z7833,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4741 u78 78) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1116,Z1116⟩,⟨Z2219,(R Z6914 u111 111),Z2219,Z2219⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z334,(R (R Z4895 u78 78) u124 124),Z334,Z334⟩,⟨Z1328,(R (R Z5770 u106 106) u120 120),Z1328,Z1328⟩,⟨Z2494,(R Z7282 u64 64),Z2494,Z2494⟩,Z3596⟩,⟨⟨(R u68 Z587 68),(R (R Z5058 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6150,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2726 53),(R (R Z7694 u30 30) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3861⟩,⟨⟨Z940,(R Z5276 u106 106),Z940,Z940⟩,⟨(R u102 Z1970 102),Z6570,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2946,(R (R (R Z4330 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4777 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1153,(R (R (R Z5495 u27 27) u91 91) u120 120),Z1153,Z1153⟩,⟨Z2254,(R Z7021 u64 64),Z2254,Z2254⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z4933 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),(R (R Z5811 u120 120) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2581,(R Z7568 u30 30),Z2581,Z2581⟩,Z3647⟩,⟨⟨(R u16 Z711 16),(R (R Z5096 u27 27) u91 91),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u53 Z2760 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3886⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2009,Z6666,Z2009,Z2009⟩,(R u57 Z3001 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z4809 u27 27) u78 78) u91 91) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1181,(R Z5538 u120 120),Z1181,Z1181⟩,⟨Z2360,Z7114,Z2360,Z2360⟩,Z3424⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4964 u27 27) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u77 Z1487 77),Z5868,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2639,Z7641,Z2639,Z2639⟩,Z3732⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z5198 u106 106),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1817,Z6457,Z1817,Z1817⟩,⟨(R u53 Z2821 53),(R (R Z7765 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z4120⟩,⟨⟨(R u53 Z1027 53),Z5403,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z2058 102),(R Z6738 u30 30),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3158,(R (R Z4574 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4702,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1097 u30 30),(R (R Z5455 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2154,(R Z6877 u64 64),Z2154,Z2154⟩,Z3242⟩,⟨⟨Z281,(R Z4875 u78 78),Z281,Z281⟩,⟨(R u121 Z1271 121),(R Z5735 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2454,(R Z7237 u64 64),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u4 Z554 4),(R Z5039 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1593,Z6078,Z1593,Z1593⟩,⟨Z2681,(R Z7677 u64 64),Z2681,Z2681⟩,Z3828⟩,⟨⟨Z895,(R Z5232 u124 124),Z895,Z895⟩,⟨(R u68 Z1863 68),(R Z6537 u30 30),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2929 57),(R Z7839 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4746 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1122,(R (R Z5475 u27 27) u91 91),Z1122,Z1122⟩,⟨Z2230,Z6973,Z2230,Z2230⟩,Z3319⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z4899 u78 78) u120 120),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1334,(R Z5778 u106 106),Z1334,Z1334⟩,⟨(R (R Z2504 u80 80) u111 111),(R (R Z7291 u64 64) u111 111),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3617⟩,⟨⟨(R u77 Z639 77),Z5066,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u65 Z1700 65),(R Z6166 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z7702 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3873⟩,⟨⟨Z956,(R Z5282 u124 124),Z956,Z956⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6614,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u57 Z2950 57),(R (R (R Z4357 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4792 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R (R (R Z5499 u27 27) u91 91) u120 120),Z1161,Z1161⟩,⟨Z2266,(R Z7030 u64 64),Z2266,Z2266⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R Z4942 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5816,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2601,(R (R Z7596 u30 30) u64 64),Z2601,Z2601⟩,Z3684⟩,⟨⟨(R u16 Z715 16),(R (R Z5100 u27 27) u91 91),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1787,Z6402,Z1787,Z1787⟩,⟨(R u117 Z2786 117),(R (R Z7740 u30 30) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4060⟩,⟨⟨(R u4 Z990 4),Z5331,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6678 u111 111),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,(R u57 Z3013 57),Z4418⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4816 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),(R (R Z5547 u106 106) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u109 (R u102 Z2376 102) 109),Z7123,(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3430⟩,⟨⟨Z493,Z5003,Z493,Z493⟩,⟨Z1535,(R Z5872 u124 124),Z1535,Z1535⟩,⟨Z2648,(R Z7645 u30 30),Z2648,Z2648⟩,Z3756⟩,⟨⟨Z811,(R Z5205 u124 124),Z811,Z811⟩,⟨(R u4 Z1827 4),Z6478,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),(R Z7790 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4166⟩,⟨⟨(R u53 Z1041 53),(R Z5409 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z2067 102),(R Z6745 u111 111),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R (R Z3182 u30 30) u64 64),(R Z4586 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4608 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R (R Z5420 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6820,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3200⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R Z4858 u78 78),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5556 u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2407,(R Z7135 u30 30),Z2407,Z2407⟩,Z3473⟩,⟨⟨Z523,Z5010,Z523,Z523⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5990 u30 30),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2662,(R Z7650 u30 30),Z2662,Z2662⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R (R Z5215 u27 27) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),Z6498,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2880 u64 64),(R Z7820 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4194 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4720 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1104,(R (R Z5462 u27 27) u91 91),Z1104,Z1104⟩,⟨Z2191,Z6884,Z2191,Z2191⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z322,(R Z4887 u78 78),Z322,Z322⟩,⟨(R Z1310 u30 30),(R Z5751 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u16 Z2463 16),(R Z7247 u64 64),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3566⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5048 u124 124),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6126,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7684 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3837⟩,⟨⟨Z911,(R Z5264 u120 120),Z911,Z911⟩,⟨(R u102 Z1962 102),(R Z6550 u30 30),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2936 121),(R (R Z7847 u64 64) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1128,(R (R Z5480 u27 27) u91 91),Z1128,Z1128⟩,⟨(R Z2240 u111 111),Z6986,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3351⟩,⟨⟨(R u68 Z361 68),Z4904,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R (R Z5785 u106 106) u120 120),Z1339,Z1339⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7513,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3635⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R Z5073 u27 27) u91 91),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨(R Z1734 u38 38),Z6214,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u117 Z2745 117),(R Z7715 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3878⟩,⟨⟨(R Z969 u91 91),(R (R Z5313 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1981,Z6634,Z1981,Z1981⟩,(R u57 Z2956 57),(R (R Z4364 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R (R (R Z5504 u27 27) u91 91) u120 120),Z1172,Z1172⟩,⟨(R Z2290 u106 106),(R Z7036 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3412⟩,⟨⟨Z453,(R (R (R Z4956 u27 27) u91 91) u106 106),Z453,Z453⟩,⟨(R (R Z1470 u13 13) u30 30),Z5852,(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨Z2609,(R Z7632 u64 64),Z2609,Z2609⟩,Z3710⟩,⟨⟨Z748,(R Z5161 u120 120),Z748,Z748⟩,⟨Z1803,Z6422,Z1803,Z1803⟩,⟨(R u53 Z2807 53),(R (R Z7758 u30 30) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4080⟩,⟨⟨(R u68 Z1008 68),(R Z5373 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2038,(R Z6702 u111 111),Z2038,Z2038⟩,(R Z3073 u64 64),Z4549⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4619,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z5425 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6835,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z3209 u125 125)⟩,⟨⟨Z249,(R (R Z4863 u78 78) u106 106),Z249,Z249⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5585 u124 124),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2411,(R Z7162 u64 64),Z2411,Z2411⟩,Z3491⟩,⟨⟨Z541,(R (R Z5018 u106 106) u124 124),Z541,Z541⟩,⟨(R u32 Z1556 32),Z6010,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2667,Z7656,Z2667,Z2667⟩,Z3797⟩,⟨⟨Z859,(R (R (R Z5219 u27 27) u91 91) u124 124),Z859,Z859⟩,⟨(R u68 Z1851 68),Z6513,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z7829 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4733 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1113,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1113,Z1113⟩,⟨Z2207,(R Z6907 u30 30),Z2207,Z2207⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z330,(R (R Z4891 u78 78) u124 124),Z330,Z330⟩,⟨Z1317,(R (R Z5758 u106 106) u124 124),Z1317,Z1317⟩,⟨(R Z2475 u64 64),(R (R Z7256 u30 30) u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3591⟩,⟨⟨(R u68 Z580 68),(R Z5052 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6138,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7691 u30 30),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3858⟩,⟨⟨Z916,(R Z5272 u106 106),Z916,Z916⟩,⟨(R u102 Z1966 102),(R Z6562 u30 30),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2943 121),(R (R Z7852 u64 64) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4316 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4767 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5492 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2245,(R Z7008 u64 64),Z2245,Z2245⟩,Z3357⟩,⟨⟨(R u68 Z373 68),Z4919,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1407 32),Z5800,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7560 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3642⟩,⟨⟨Z670,(R (R (R Z5092 u27 27) u91 91) u106 106),Z670,Z670⟩,⟨(R u102 Z1744 102),Z6358,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2755 53),(R Z7724 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3882⟩,⟨⟨(R u4 Z978 4),(R (R Z5320 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1992,Z6653,Z1992,Z1992⟩,(R (R Z2998 u106 106) u124 124),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4806 u27 27) u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1178,(R (R Z5508 u27 27) u91 91),Z1178,Z1178⟩,⟨(R (R Z2294 u106 106) u124 124),Z7107,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3418⟩,⟨⟨Z464,(R (R Z4961 u27 27) u91 91),Z464,Z464⟩,⟨(R u77 Z1479 77),(R Z5864 u120 120),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨Z2623,Z7638,Z2623,Z2623⟩,Z3727⟩,⟨⟨(R u16 Z767 16),(R Z5191 u124 124),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨Z1814,(R Z6453 u30 30),Z1814,Z1814⟩,⟨(R u53 Z2817 53),(R (R Z7762 u30 30) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4112 u124 124)⟩,⟨⟨(R u68 Z1015 68),(R Z5387 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2055,(R Z6730 u64 64),Z2055,Z2055⟩,(R u57 (R u53 Z3110 53) 57),(R Z4555 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R Z5429 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2149,Z6852,Z2149,Z2149⟩,(R Z3234 u64 64)⟩,⟨⟨(R u102 Z264 102),(R Z4869 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u57 Z1254 57),Z5720,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2421,(R Z7228 u30 30),Z2421,Z2421⟩,Z3501⟩,⟨⟨Z546,(R Z5026 u124 124),Z546,Z546⟩,⟨(R u32 Z1563 32),(R Z6026 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2674,(R Z7666 u64 64),Z2674,Z2674⟩,Z3823⟩,⟨⟨Z887,Z5226,Z887,Z887⟩,⟨(R u68 Z1859 68),(R Z6530 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2922 57),(R Z7834 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4742 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1117,Z1117⟩,⟨Z2223,Z6915,Z2223,Z2223⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u4 Z335 4),(R Z4896 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1329,(R Z5773 u106 106),Z1329,Z1329⟩,⟨Z2497,(R Z7287 u111 111),Z2497,Z2497⟩,Z3613⟩,⟨⟨(R u68 Z592 68),Z5062,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),Z6154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2729 53),(R Z7695 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3862⟩,⟨⟨(R Z941 u27 27),Z5278,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6602,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u57 Z2947 57),(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4779 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1157,Z1157⟩,⟨Z2256,Z7023,Z2256,Z2256⟩,Z3375⟩,⟨⟨(R u65 Z415 65),(R Z4934 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5812 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2582,Z7576,Z2582,Z2582⟩,Z3649⟩,⟨⟨(R u16 Z712 16),(R (R Z5097 u27 27) u91 91),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1771,Z6370,Z1771,Z1771⟩,⟨(R u53 Z2762 53),(R Z7732 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R Z5325 u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2010,(R Z6670 u64 64),Z2010,Z2010⟩,(R u57 Z3002 57),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z4810 u27 27) u78 78) u91 91) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R Z5539 u124 124),Z1182,Z1182⟩,⟨Z2361,(R Z7117 u64 64),Z2361,Z2361⟩,Z3425⟩,⟨⟨(R Z490 u106 106),(R (R Z4965 u27 27) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1495 u125 125),(R (R Z5869 u120 120) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2645,(R Z7642 u64 64),Z2645,Z2645⟩,Z3750⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z5199,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1818,Z6458,Z1818,Z1818⟩,⟨(R u53 Z2822 53),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4122⟩,⟨⟨(R u53 Z1032 53),(R Z5404 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z2060 102),Z6739,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R Z3179 u64 64),(R (R Z4576 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1098 u30 30),(R (R Z5458 u27 27) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,(R Z6878 u111 111),Z2157,Z2157⟩,Z3244⟩,⟨⟨Z302,(R Z4883 u78 78),Z302,Z302⟩,⟨(R u121 Z1279 121),(R Z5744 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2455,(R Z7238 u30 30),Z2455,Z2455⟩,Z3536⟩,⟨⟨(R u4 Z555 4),Z5040,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,Z6094,Z1594,Z1594⟩,⟨Z2683,Z7678,Z2683,Z2683⟩,Z3829⟩,⟨⟨Z897,(R Z5258 u106 106),Z897,Z897⟩,⟨(R u68 Z1864 68),(R Z6538 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2930 121),(R (R Z7841 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4747 u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,(R (R Z5476 u27 27) u91 91),Z1123,Z1123⟩,⟨Z2235,(R Z6979 u111 111),Z2235,Z2235⟩,Z3331⟩,⟨⟨(R u4 Z347 4),(R (R Z4900 u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,(R (R Z5779 u106 106) u120 120),Z1335,Z1335⟩,⟨(R (R Z2505 u80 80) u111 111),(R Z7292 u64 64),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3619⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z5069 u120 120),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R Z1706 u101 101),(R Z6193 u30 30),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u117 Z2737 117),Z7703,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3874⟩,⟨⟨(R Z964 u91 91),Z5283,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6618 u111 111),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u57 Z2951 57),(R (R (R Z4358 u27 27) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4793 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1163,Z1163⟩,⟨Z2267,(R Z7031 u111 111),Z2267,Z2267⟩,Z3384⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4947,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5838,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2602,(R Z7604 u64 64),Z2602,Z2602⟩,Z3689⟩,⟨⟨Z723,(R (R Z5101 u27 27) u91 91),Z723,Z723⟩,⟨Z1788,Z6406,Z1788,Z1788⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7747 u30 30) u64 64),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,(R (R Z4061 u27 27) u91 91)⟩,⟨⟨(R u68 Z999 68),Z5333,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2027 u101 101) u111 111),Z6682,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,(R u121 Z3036 121),Z4420⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4819 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1197 32),(R (R Z5548 u106 106) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u109 Z2377 109),Z7124,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3469⟩,⟨⟨(R Z514 u27 27),Z5005,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1544,Z5958,Z1544,Z1544⟩,⟨Z2649,(R Z7646 u30 30),Z2649,Z2649⟩,Z3758⟩,⟨⟨(R u1 Z814 1),(R (R Z5208 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z6486,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2846 117),(R (R Z7795 u64 64) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4174 u120 120)⟩,⟨⟨(R u53 Z1043 53),Z5411,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u102 Z2071 102),(R Z6747 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R Z3183 u30 30),(R Z4588 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4612 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2123 121),Z6825,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u65 Z213 65),(R (R Z4859 u78 78) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1231 u120 120),Z5557,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2408,(R (R Z7136 u30 30) u64 64),Z2408,Z2408⟩,Z3475⟩,⟨⟨Z526,(R Z5012 u106 106),Z526,Z526⟩,⟨(R (R Z1552 u78 78) u96 96),Z5998,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2663,(R (R Z7651 u30 30) u64 64),Z2663,Z2663⟩,Z3784⟩,⟨⟨(R u65 Z843 65),(R (R Z5216 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),Z6502,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2881 u64 64),(R Z7822 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4722 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R (R Z5463 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2194,Z6897,Z2194,Z2194⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z327,(R Z4888 u78 78),Z327,Z327⟩,⟨(R Z1311 u30 30),Z5752,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u16 Z2467 16),(R Z7250 u30 30),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3568⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z5049,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6129 u30 30),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2715 u120 120),(R (R Z7686 u64 64) u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3839⟩,⟨⟨Z913,(R Z5265 u124 124),Z913,Z913⟩,⟨(R u102 Z1963 102),(R Z6553 u30 30),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2937 121),(R Z7848 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4764 u78 78) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,(R (R Z5488 u27 27) u91 91),Z1129,Z1129⟩,⟨(R Z2241 u111 111),(R Z6989 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3352⟩,⟨⟨(R u68 Z366 68),(R (R Z4906 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1340,(R (R Z5786 u106 106) u124 124),Z1340,Z1340⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7529 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3637⟩,⟨⟨(R u16 Z663 16),Z5087,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R Z1735 u38 38),(R Z6222 u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u117 Z2748 117),(R Z7720 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩,⟨⟨Z970,(R (R Z5316 u27 27) u91 91),Z970,Z970⟩,⟨Z1982,(R Z6642 u111 111),Z1982,Z1982⟩,(R u121 Z2977 121),(R (R Z4366 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,(R (R (R Z5505 u27 27) u91 91) u120 120),Z1174,Z1174⟩,⟨(R (R Z2291 u106 106) u124 124),Z7042,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3413⟩,⟨⟨Z459,(R (R Z4957 u27 27) u91 91),Z459,Z459⟩,⟨(R (R Z1471 u13 13) u30 30),Z5856,(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨Z2610,(R Z7633 u30 30),Z2610,Z2610⟩,Z3719⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z5182,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1805,Z6442,Z1805,Z1805⟩,⟨(R u53 Z2808 53),(R Z7759 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u68 Z1010 68),(R Z5375 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2040,(R (R Z6706 u64 64) u111 111),Z2040,Z2040⟩,(R Z3074 u64 64),Z4551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1070,(R (R Z5426 u27 27) u91 91),Z1070,Z1070⟩,⟨Z2138,(R Z6838 u64 64),Z2138,Z2138⟩,Z3211⟩,⟨⟨(R Z250 u38 38),(R (R (R Z4865 u78 78) u106 106) u124 124),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1235,(R Z5708 u106 106),Z1235,Z1235⟩,⟨Z2418,(R Z7167 u111 111),Z2418,Z2418⟩,Z3495⟩,⟨⟨(R Z543 u91 91),(R Z5019 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1557 32),Z6014,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2668,(R Z7657 u111 111),Z2668,Z2668⟩,Z3799⟩,⟨⟨Z864,(R (R Z5220 u27 27) u91 91),Z864,Z864⟩,⟨(R u68 Z1853 68),Z6514,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4234⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4736 u27 27) u78 78) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1114,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1114,Z1114⟩,⟨Z2210,Z6910,Z2210,Z2210⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z332,(R Z4893 u78 78),Z332,Z332⟩,⟨Z1325,(R Z5759 u106 106),Z1325,Z1325⟩,⟨Z2491,(R Z7275 u111 111),Z2491,Z2491⟩,Z3593⟩,⟨⟨(R u68 Z581 68),(R Z5054 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6142,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u53 Z2721 53),(R Z7692 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3859⟩,⟨⟨Z917,(R (R Z5273 u106 106) u120 120),Z917,Z917⟩,⟨(R u102 Z1968 102),(R (R Z6565 u30 30) u64 64),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z2944 121),(R (R Z4326 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R (R Z5493 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2248,(R Z7015 u64 64),Z2248,Z2248⟩,Z3359⟩,⟨⟨(R u68 Z379 68),(R (R Z4922 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1412 32),(R Z5808 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2560,(R (R Z7565 u64 64) u111 111),Z2560,Z2560⟩,Z3644⟩,⟨⟨Z705,(R (R Z5093 u27 27) u91 91),Z705,Z705⟩,⟨(R u102 Z1750 102),(R Z6361 u30 30),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u53 Z2757 53),Z7725,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3883⟩,⟨⟨(R u4 Z980 4),(R (R Z5322 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,Z6654,Z1995,Z1995⟩,Z2999,Z4388⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4807 u27 27) u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1179,(R Z5532 u106 106),Z1179,Z1179⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R Z7108 u30 30),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,Z3420⟩,⟨⟨Z466,(R (R (R Z4962 u27 27) u91 91) u120 120),Z466,Z466⟩,⟨(R u77 Z1481 77),(R Z5865 u120 120),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2634,Z7639,Z2634,Z2634⟩,Z3729⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R (R Z5193 u27 27) u91 91),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1815,(R Z6454 u30 30),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R (R Z7763 u30 30) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4116⟩,⟨⟨(R u68 Z1016 68),Z5397,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2056 u38 38),Z6736,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z5430 u27 27) u91 91),Z1088,Z1088⟩,⟨Z2151,(R Z6862 u64 64),Z2151,Z2151⟩,(R Z3235 u64 64)⟩,⟨⟨(R u102 Z270 102),(R Z4871 u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u121 Z1268 121),(R Z5722 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2423 u45 45),Z7229,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3505⟩,⟨⟨(R u4 Z548 4),Z5027,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z6061 u30 30),Z1568,Z1568⟩,⟨Z2677,(R Z7670 u111 111),Z2677,Z2677⟩,Z3826⟩,⟨⟨Z888,Z5229,Z888,Z888⟩,⟨(R u68 Z1860 68),(R Z6533 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2927 57),(R Z7836 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4744 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1119,Z1119⟩,⟨Z2224,(R Z6970 u64 64),Z2224,Z2224⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4897 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1330,(R Z5774 u106 106),Z1330,Z1330⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z7289 u64 64),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3614⟩,⟨⟨(R u77 Z637 77),(R Z5063 u106 106),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u65 Z1689 65),(R Z6158 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2732 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3866⟩,⟨⟨(R Z942 u27 27),Z5280,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6606,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u57 Z2948 57),(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,(R (R Z5497 u27 27) u91 91),Z1158,Z1158⟩,⟨Z2258,(R Z7026 u64 64),Z2258,Z2258⟩,Z3376⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4935,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5813 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2599,(R Z7577 u64 64),Z2599,Z2599⟩,Z3651⟩,⟨⟨(R u16 Z713 16),(R (R (R Z5098 u27 27) u91 91) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1773,Z6394,Z1773,Z1773⟩,⟨(R u117 Z2784 117),(R Z7735 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨(R u4 Z987 4),(R (R Z5326 u27 27) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2013,Z6673,Z2013,Z2013⟩,(R u57 Z3010 57),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4811 u27 27) u78 78) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1184 32),Z5541,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2364,(R Z7118 u30 30),Z2364,Z2364⟩,Z3427⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4969 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1531,(R (R Z5870 u120 120) u124 124),Z1531,Z1531⟩,⟨Z2646,(R Z7643 u30 30),Z2646,Z2646⟩,Z3753⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z5202,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u4 Z1822 4),Z6459,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2843 117),(R (R Z7768 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4124⟩,⟨⟨(R u53 Z1033 53),(R Z5405 u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2061,Z6742,Z2061,Z2061⟩,(R (R Z3180 u30 30) u64 64),(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4714 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1100 u30 30),(R (R Z5459 u27 27) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2159,(R Z6880 u64 64),Z2159,Z2159⟩,Z3246⟩,⟨⟨Z303,(R Z4884 u78 78),Z303,Z303⟩,⟨Z1288,Z5746,Z1288,Z1288⟩,⟨(R u16 Z2458 16),Z7241,(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3540⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z5042,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1595,(R Z6098 u64 64),Z1595,Z1595⟩,⟨Z2684,(R Z7679 u111 111),Z2684,Z2684⟩,Z3830⟩,⟨⟨Z899,Z5259,Z899,Z899⟩,⟨(R u53 Z1887 53),(R Z6541 u30 30),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u121 Z2932 121),(R Z7842 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4748 u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,(R (R (R Z5477 u27 27) u91 91) u120 120),Z1124,Z1124⟩,⟨(R Z2236 u111 111),(R Z6981 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3337⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4901 u78 78) u124 124),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1336,(R (R Z5780 u106 106) u124 124),Z1336,Z1336⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3620⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z5070 u124 124),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨Z1712,Z6202,Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7704 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3875⟩,⟨⟨Z966,Z5293,Z966,Z966⟩,⟨Z1977,Z6622,Z1977,Z1977⟩,(R u57 Z2952 57),(R (R Z4361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4794 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,(R (R Z5501 u27 27) u91 91),Z1164,Z1164⟩,⟨Z2273,(R Z7033 u64 64),Z2273,Z2273⟩,Z3385⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4950,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5839 u120 120),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2606,(R Z7622 u64 64),Z2606,Z2606⟩,Z3691⟩,⟨⟨(R u77 Z742 77),(R Z5105 u106 106),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1789,(R Z6409 u30 30),Z1789,Z1789⟩,⟨(R u117 Z2788 117),(R Z7749 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨(R u68 Z1002 68),Z5334,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2028 u111 111),(R Z6685 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3037 121),Z4517⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4822 u78 78) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1200 32),(R Z5550 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u109 (R u102 Z2382 102) 109),(R Z7127 u64 64),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3470⟩,⟨⟨Z515,Z5007,Z515,Z515⟩,⟨(R (R Z1547 u78 78) u96 96),Z5974,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2659,(R Z7647 u30 30),Z2659,Z2659⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R (R Z5211 u27 27) u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1831 4),(R Z6490 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2847 117),(R Z7802 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4178 u124 124)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5412 u120 120) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2081 u120 120),Z6760,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3184 u30 30) u64 64),Z4596⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23276 ok23276)
