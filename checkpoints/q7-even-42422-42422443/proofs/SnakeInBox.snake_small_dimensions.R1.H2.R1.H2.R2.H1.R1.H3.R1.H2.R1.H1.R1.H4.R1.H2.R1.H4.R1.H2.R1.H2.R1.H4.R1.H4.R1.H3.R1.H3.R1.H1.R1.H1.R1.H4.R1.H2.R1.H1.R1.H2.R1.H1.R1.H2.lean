import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23852 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026922978548154426) (lf 90117) (lf 90117)) (node (lf 8707709974640019669132) (lf 1022424877485293588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1153025970560024632) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 11476770955) (lf 116559910174766) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 1022431477910601798) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820749) (lf 1153042464845299792) (lf 6241820749) (lf 6241820749)) (lf 3522869)) (node (node (lf 118207768879251) (lf 138553766936676) (lf 118207768879251) (lf 118207768879251)) (node (lf 140200551866527) (lf 1153030365788028942) (lf 140200551866527) (lf 140200551866527)) (lf 909355) (lf 3391859)) (node (node (lf 1035920284480454790) (lf 1135009369000722486) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638143177) (lf 7674701308757696561188) (lf 15638143177) (lf 15638143177)) (lf 2007251) (lf 17046757502))) (node (node (node (lf 1597579) (lf 1026937269984591879) (lf 1597579) (lf 1597579)) (node (lf 105015240155303) (lf 1022413883442593828) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510599237829) (lf 140750240579646) (lf 121510599237829) (lf 121510599237829)) (lf 3178761)) (node (node (lf 94567664820356) (lf 139650057355316) (lf 94567664820356) (lf 94567664820356)) (node (lf 93696104730989123407855654) (lf 124809066037336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 729169) (lf 3522881)) (node (node (lf 10671579283) (lf 113260301500492) (lf 10671579283) (lf 10671579283)) (node (lf 14161600707) (lf 7674674278363839266836) (lf 14161600707) (lf 14161600707)) (lf 7584194661) (lf 3359103)) (node (node (lf 12416524455) (lf 102262098198586) (lf 12416524455) (lf 12416524455)) (node (lf 100344827885064449117683724) (lf 140750106181670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2007221) (lf 837764097616855084))) (node (node (node (lf 188423) (lf 11544018988) (lf 188423) (lf 188423)) (node (lf 7583703085) (lf 1022418282294476848) (lf 7583703085) (lf 7583703085)) (node (lf 47834326425623) (lf 140753059151976) (lf 47834326425623) (lf 47834326425623)) (lf 3326223)) (node (node (lf 14026940559) (lf 126456320278586) (lf 14026940559) (lf 14026940559)) (node (lf 11585104749883086422042) (lf 1153018271025725452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9003074085041039229092) (lf 3457359)) (node (node (lf 855771350710796430) (lf 837765192095285294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 56630687899719) (lf 1153049057888632852) (lf 56630687899719) (lf 56630687899719)) (lf 8523751535) (lf 12080685108)) (node (node (lf 12550774955) (lf 138546787516492) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 972880885416919088) (lf 114912858267791) (lf 114912858267791)) (lf 16443580633) (lf 95666438012974))) (node (node (node (lf 1646725) (lf 11543167020) (lf 1646725) (lf 1646725)) (node (lf 12148170899) (lf 124807724630084) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 936856480941473860) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 12013756563) (lf 13825343566) (lf 12013756563) (lf 12013756563)) (node (lf 138551150198964) (lf 1153003977508569102) (lf 138551150198964) (lf 138551150198964)) (lf 62129454243941) (lf 3506533)) (node (node (lf 125905692598437) (lf 9298194936729743179822) (lf 125905692598437) (lf 125905692598437)) (node (lf 5436416071) (lf 140750106083354) (lf 5436416071) (lf 5436416071)) (lf 62129454063665) (lf 14362001413)) (node (node (lf 95119232770189) (lf 1144052852273938544) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 1153035865627951152) (lf 114912791167120) (lf 114912791167120)) (lf 14020088513050675347548) (lf 1135006071070359604)))) (node (node (node (node (lf 548875) (lf 1135009369739460666) (lf 548875) (lf 548875)) (node (lf 26941189349391) (lf 1044959918052671508) (lf 26941189349391) (lf 26941189349391)) (node (lf 51133264076869) (lf 8560172056890246201400) (lf 51133264076869) (lf 51133264076869)) (lf 115457101795695841518534718)) (node (node (lf 13624270987) (lf 11677859886) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 1022435876628267088) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353237) (lf 1153042465382170712) (lf 16980353237) (lf 16980353237)) (lf 3473719)) (node (node (lf 963853893275631750) (lf 139653412798566) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044446) (lf 140747018584078) (lf 139650796044446) (lf 139650796044446)) (lf 1958125) (lf 3539315)) (node (node (lf 2751782949) (lf 139646433067062) (lf 2751782949) (lf 2751782949)) (node (lf 1695947) (lf 1153035864822644772) (lf 1695947) (lf 1695947)) (lf 1728691) (lf 10604306508))) (node (node (node (lf 7158066364012550996100) (lf 117656670568534) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221903) (lf 1022425978070679588) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311307415701) (lf 140750777450566) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 9961593105863866925062) (lf 14227767350) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3825655861) (lf 140752723869788) (lf 3825655861) (lf 3825655861)) (lf 1876195) (lf 3342661)) (node (node (lf 12550627475) (lf 125354929684580) (lf 12550627475) (lf 12550627475)) (node (lf 55531042086981) (lf 936852086518841364) (lf 55531042086981) (lf 55531042086981)) (lf 8389501029) (lf 3473791)) (node (node (lf 15637749925) (lf 8412670162993851039802) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1153035864956862502) (lf 1695823) (lf 1695823)) (lf 16443547861) (lf 1035922481221517356))) (node (node (node (lf 1237127) (lf 12483543098) (lf 1237127) (lf 1237127)) (node (lf 97318524526737) (lf 936845486160740400) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215052822) (lf 936853182406590526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277077)) (node (node (lf 936845489248256140) (lf 13825065036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916399648923) (lf 1153029266142167052) (lf 103916399648923) (lf 103916399648923)) (lf 57731273252903) (lf 3424599)) (node (node (lf 11476967587) (lf 837765195719196718) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1153018271696814102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7449927759) (lf 1105974)) (node (node (lf 11745452171) (lf 1026933972255146062) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 7231979457584931782704) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17248886969) (lf 98964972421172))) (node (node (node (lf 1384601) (lf 116559775957036) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 124809335242844) (lf 1482805) (lf 1482805)) (node (lf 14564368537) (lf 1153049061109858372) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 1243022085866012676) (lf 125358553464916) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4228341815) (lf 1153012773601722382) (lf 4228341815) (lf 4228341815)) (lf 13282160193960214593576) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 9297996781644673400884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 846773497975144484) (lf 5973352521) (lf 5973352521)) (lf 13577312604388730732592) (lf 15301640199)) (node (node (lf 130304007577765) (lf 1022421578413490188) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027391120) (lf 990888681353740336) (lf 14027391120) (lf 14027391120)) (lf 14020088513050675347548) (lf 113258623778870)))) (node (node (node (node (lf 1204357) (lf 138547391594572) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 1022421579084578838) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 936849883871707192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754603065534)) (node (node (lf 1155085) (lf 12080218164) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 990906275485941840) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523604047) (lf 3391803)) (node (node (lf 14563877015) (lf 783720903766032428) (lf 14563877015) (lf 14563877015)) (node (lf 516145) (lf 6789140490831622602772) (lf 516145) (lf 516145)) (lf 1958115) (lf 3219847)) (node (node (lf 3288670245) (lf 1144030862041055286) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 846773498109362214) (lf 44535388921869) (lf 44535388921869)) (lf 8389566549) (lf 125354929872996))) (node (node (node (lf 303109) (lf 1135032459349426276) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 140752723410980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117540287063797563540) (lf 1044949475376562256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3244301)) (node (node (lf 113810124955787) (lf 917558) (lf 113810124955787) (lf 113810124955787)) (node (lf 1405154423445291048) (lf 7231790286609372577804) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1876069) (lf 3260743)) (node (node (lf 105014032031895) (lf 9297942734051098345516) (lf 105014032031895) (lf 105014032031895)) (node (lf 125908377182403) (lf 8560145015501272629268) (lf 125908377182403) (lf 125908377182403)) (lf 8389500973) (lf 1294469)) (node (node (lf 1400875) (lf 963872582355566650) (lf 1400875) (lf 1400875)) (node (lf 52232238784527) (lf 7010591507102250238000) (lf 52232238784527) (lf 52232238784527)) (lf 8523800663) (lf 95666437537838))) (node (node (node (lf 1188989886728814596) (lf 14362591318) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 97318457376912) (lf 140749300326448) (lf 97318457376912) (lf 97318457376912)) (node (lf 118211661586583) (lf 990896377935134782) (lf 118211661586583) (lf 118211661586583)) (lf 3211543)) (node (node (lf 1812127763) (lf 15435874380) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844155546) (lf 936825694615896076) (lf 855787295844155546) (lf 855787295844155546)) (lf 131407277777095) (lf 3375457)) (node (node (lf 1351717) (lf 1135002771931103278) (lf 1351717) (lf 1351717)) (node (lf 127008023044291) (lf 7674728322658879438870) (lf 127008023044291) (lf 127008023044291)) (lf 7449731119) (lf 1105996)) (node (node (lf 26941055131661) (lf 1026937270790029396) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7674728336952530599984) (lf 1712209) (lf 1712209)) (lf 140753864818872) (lf 927840488210939956))) (node (node (node (lf 1138699) (lf 11543642156) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 1022435875420307518) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832722075) (lf 1153035867104346182) (lf 14832722075) (lf 14832722075)) (lf 3440941)) (node (node (lf 954846693886673028) (lf 139652204838996) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8523341879) (lf 7674674275065304383502) (lf 8523341879) (lf 8523341879)) (lf 15638241449) (lf 3457387)) (node (node (lf 56628540203047) (lf 954862084565925940) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399367) (lf 8117360116132747804708) (lf 14027399367) (lf 14027399367)) (lf 958515) (lf 15436144742)) (node (node (lf 103915460010125) (lf 140752723214348) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 936852088934760504) (lf 1745107) (lf 1745107)) (lf 141304224522429) (lf 126452763508790)))) (node (node (node (node (lf 1204359) (lf 113258758275150) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 140752723296278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510599237843) (lf 8560280143281303289912) (lf 121510599237843) (lf 121510599237843)) (lf 3416479)) (node (node (lf 1207006484530044932) (lf 125356405981236) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 9002857885867424645268) (lf 140751447810128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778329) (lf 3522875)) (node (node (lf 1269787) (lf 10604118070) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 7674638249566820237332) (lf 13356277955) (lf 13356277955)) (lf 1859755) (lf 3441021)) (node (node (lf 7046832169) (lf 1135033558256894006) (lf 7046832169) (lf 7046832169)) (node (lf 51132727140365) (lf 1153018272770555942) (lf 51132727140365) (lf 51132727140365)) (lf 7852433461) (lf 138549069389948))) (node (node (node (lf 1351813) (lf 138546787516423) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 1022424878693253158) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 140751985410136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162383)) (node (node (lf 7600770206283894702214) (lf 113262180548666) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1531963) (lf 7674593209172499939340) (lf 1531963) (lf 1531963)) (lf 107598382910851810972958756) (lf 3490125)) (node (node (lf 87421510402190) (lf 954857686519414828) (lf 87421510402190) (lf 87421510402190)) (node (lf 1026937276495052932) (lf 7674737328758622568468) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16980484269) (lf 11543814188)) (node (node (lf 3959775267) (lf 113257214492748) (lf 3959775267) (lf 3959775267)) (node (lf 100949364581849158054887438) (lf 1153022671488221232) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7986667575) (lf 954858787440328750))) (node (node (node (lf 1646727) (lf 16912728188) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 1022424879901212728) (lf 3959857203) (lf 3959857203)) (node (lf 118211594469526) (lf 7674737355146901635140) (lf 118211594469526) (lf 118211594469526)) (lf 3162395)) (node (node (lf 14161191059) (lf 116562057658446) (lf 14161191059) (lf 14161191059)) (node (lf 139100906021045) (lf 140746884366348) (lf 139100906021045) (lf 139100906021045)) (lf 1071984270166999206) (lf 3514795)) (node (node (lf 88255274378863047984037892) (lf 9298113871936450363438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1153035863883120662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718415) (lf 14227767301)) (node (node (lf 97318390292645) (lf 1035945569556414550) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965263) (lf 7969885249331675054128) (lf 7583965263) (lf 7583965263)) (lf 1024123) (lf 1026919677798285319))) (node (node (node (lf 1812062219) (lf 11677384750) (lf 1812062219) (lf 1812062219)) (node (lf 101716973740197) (lf 1022435875822960708) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765605018) (lf 972891875030270032) (lf 14765605018) (lf 14765605018)) (lf 3440943)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 7305793436785970806798) (lf 69823216705583) (lf 69823216705583)) (lf 1007725) (lf 3441009)) (node (node (lf 127005338443943) (lf 102259682132022) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 8117396144929766834212) (lf 14564270277) (lf 14564270277)) (lf 811091) (lf 16912539772)) (node (node (lf 6936768500368374268044) (lf 1022408384810631188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 7231979461982978293816) (lf 14430134467) (lf 14430134467)) (lf 1153060609204256956) (lf 102263641702458))))) (node (node (node (node (node (lf 90119) (lf 102263507779642) (lf 90119) (lf 90119)) (node (lf 8707709976289488437388) (lf 1022425976996937748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995625029) (lf 7674728341350577111096) (lf 51132995625029) (lf 51132995625029)) (lf 14093884496544902529086)) (node (node (lf 13624254603) (lf 117659421818926) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 1044959921408114758) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369941) (lf 140751447769168) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 118208171532435) (lf 139653278580836) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551768223) (lf 8117504219226196017166) (lf 140200551768223) (lf 140200551768223)) (lf 811051) (lf 3424627)) (node (node (lf 1035923583082487942) (lf 1144016568389681206) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 7674728330355460833316) (lf 1663051) (lf 1663051)) (lf 2007219) (lf 95668115906606))) (node (node (node (lf 1335443) (lf 1035944471454072916) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 1022418281489170468) (lf 97318524477583) (lf 97318524477583)) (node (lf 134705007239381) (lf 936856487249707076) (lf 134705007239381) (lf 134705007239381)) (lf 3211529)) (node (node (lf 1171471) (lf 12482723894) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1044959922616074328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585318752055656528) (lf 3547567)) (node (node (lf 102815008776331) (lf 113260301779022) (lf 102815008776331) (lf 102815008776331)) (node (lf 8338874188302428700867) (lf 7969822183543728963604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8389533805) (lf 3383707)) (node (node (lf 15637749927) (lf 1135009369000869946) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947084) (lf 7674701309857208188966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980549861) (lf 94566926090284))) (node (node (node (lf 319495) (lf 11678236718) (lf 319495) (lf 319495)) (node (lf 7583703081) (lf 103365904982064) (lf 7583703081) (lf 7583703081)) (node (lf 52232641372183) (lf 8117459209618201296958) (lf 52232641372183) (lf 52232641372183)) (lf 3178773)) (node (node (lf 11879456909) (lf 12483166266) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124557991190806554) (lf 7674674273965792755724) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9003056068993060733092) (lf 3424597)) (node (node (lf 1335331) (lf 1135002771930923054) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 7674539171474529533974) (lf 56630687948871) (lf 56630687948871)) (lf 7584211023) (lf 12080021511)) (node (node (lf 11611234443) (lf 954876378217087054) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 103365904941104) (lf 131405666967695) (lf 131405666967695)) (lf 16443580601) (lf 1135002772535476270))) (node (node (node (lf 1253521) (lf 102266124582956) (lf 1253521) (lf 1253521)) (node (lf 12550824099) (lf 124807858847814) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1153035866970128452) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (node (lf 138551150198956) (lf 7674584203072756809742) (lf 138551150198956) (lf 138551150198956)) (lf 62129454243913) (lf 3359079)) (node (node (lf 125906229502117) (lf 1135002771931398190) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047028807) (lf 1153035864151556122) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464) (lf 14362386518)) (node (node (lf 103915460059277) (lf 124807724097604) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791167120) (lf 8117540266714912718896) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065756268) (lf 1144013270325116980)))) (node (node (node (node (lf 286739) (lf 1144016568994218042) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 140752723279892) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133264076821) (lf 7674737348549831868472) (lf 51133264076821) (lf 51133264076821)) (lf 141304358887615)) (node (node (lf 11476885643) (lf 138550143057966) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025301) (lf 972891876976427088) (lf 134702591025301) (lf 134702591025301)) (node (lf 16913244372) (lf 140751984640088) (lf 16913244372) (lf 16913244372)) (lf 3178809)) (node (node (lf 963857191877664902) (lf 16912449648) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1144019321196232862) (lf 1153049057485979662) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1941731) (lf 3252619)) (node (node (lf 3288670247) (lf 113257214492726) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 8560280132286187012132) (lf 13893197963) (lf 13893197963)) (lf 134155586912434) (lf 113260301967438))) (node (node (node (lf 1089541) (lf 117656804786262) (lf 1089541) (lf 1089541)) (node (lf 105015105872015) (lf 936838889090973732) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771093) (lf 972891881338503248) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 1216014783430647814) (lf 14362001462) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 31339772813353) (lf 17181728862) (lf 31339772813353) (lf 31339772813353)) (lf 1892579) (lf 3162439)) (node (node (lf 12550627467) (lf 126454441312358) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 1044938477575929876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7315693645) (lf 3506559)) (node (node (lf 12416589993) (lf 954865383100809274) (lf 12416589993) (lf 12416589993)) (node (lf 44535523139599) (lf 972868785286086694) (lf 44535523139599) (lf 44535523139599)) (lf 16443547829) (lf 94566926385196))) (node (node (node (lf 1368199) (lf 1294412) (lf 1368199) (lf 1368199)) (node (lf 97318457409704) (lf 936845487771353136) (lf 97318457409704) (lf 97318457409704)) (node (lf 119311441748167) (lf 1153035866567475262) (lf 119311441748167) (lf 119311441748167)) (lf 3293461)) (node (node (lf 1204243) (lf 14227767372) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 7674737324360576057356) (lf 105015911276699) (lf 105015911276699)) (lf 108203214782563847118798918) (lf 3473751)) (node (node (lf 12013838499) (lf 9297996778346138517550) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 7674674279463350894614) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7449927727) (lf 12483338298)) (node (node (lf 12550758563) (lf 1035941171509903438) (lf 12550758563) (lf 12550758563)) (node (lf 1071971074416656526) (lf 7674701315354766327856) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17248755897) (lf 98965106638900))) (node (node (node (lf 1646745) (lf 117659287601196) (lf 1646745) (lf 1646745)) (node (lf 31339638579237) (lf 127558584074344) (lf 31339638579237) (lf 31339638579237)) (node (lf 977398781112287384) (lf 7969930297422576746566) (lf 977398781112287384) (lf 977398781112287384)) (lf 3227943)) (node (node (lf 1243039678052057092) (lf 126458065109076) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228341807) (lf 7674638246268285353998) (lf 4228341807) (lf 4228341807)) (lf 15638257893) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 927840484519936052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 7010555471708161441828) (lf 7047094345) (lf 7047094345)) (lf 974965) (lf 15301927012)) (node (node (lf 103915728511117) (lf 1022424876948422668) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1153042462697816112) (lf 1728595) (lf 1728595)) (lf 141304224719037) (lf 116557158711350)))) (node (node (node (node (lf 1335429) (lf 139646903238732) (lf 1335429) (lf 1335429)) (node (lf 34637770743823) (lf 1022424877619511318) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762089264516544363790356) (lf 8560226100085774745656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114710206)) (node (node (lf 1206988890263601156) (lf 113261777895476) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002857885867424759956) (lf 124808529166416) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825364418639) (lf 3440955)) (node (node (lf 12416393365) (lf 1026919681690992692) (lf 12416393365) (lf 12416393365)) (node (lf 466993) (lf 7231862348601457147924) (lf 466993) (lf 466993)) (lf 1958091) (lf 3375485)) (node (node (lf 3825541157) (lf 1035945568885194806) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 7010555472807673069606) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517) (lf 126454441500774))) (node (node (node (lf 565253) (lf 126452763590758) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 1022413883576811558) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406036) (lf 140751448539216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260685)) (node (node (lf 113811198697611) (lf 16912449590) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622761) (lf 7674512144379207122956) (lf 12416622761) (lf 12416622761)) (lf 57731139018789) (lf 3342663)) (node (node (lf 105014032031887) (lf 837764096207568940) (lf 105014032031887) (lf 105014032031887)) (node (lf 954873085387358340) (lf 8117450179329202356244) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315497005) (lf 1294343)) (node (node (lf 3154485291) (lf 1026922977138868282) (lf 3154485291) (lf 3154485291)) (node (lf 52232104534031) (lf 7674674293757002055728) (lf 52232104534031) (lf 52232104534031)) (lf 8523800631) (lf 837765197128482862))) (node (node (node (lf 1187975) (lf 15302115428) (lf 1187975) (lf 1187975)) (node (lf 97318323159184) (lf 140752723509296) (lf 97318323159184) (lf 97318323159184)) (node (lf 118761685926086) (lf 8560280146579838173246) (lf 118761685926086) (lf 118761685926086)) (lf 3227927)) (node (node (lf 10134659219) (lf 917580) (lf 10134659219) (lf 10134659219)) (node (lf 846779546229620890) (lf 1153035863212032012) (lf 846779546229620890) (lf 846779546229620890)) (lf 128108608413863) (lf 3408225)) (node (node (lf 55528894308389) (lf 927837188266770478) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 7674737329858134196246) (lf 127008023109831) (lf 127008023109831)) (lf 17114718439) (lf 13825064965)) (node (node (lf 26941055082509) (lf 1035944470044786772) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 8560172052492199690288) (lf 5436465229) (lf 5436465229)) (lf 140753864687800) (lf 954862085975212084))) (node (node (node (lf 1006739467) (lf 138550008840236) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530148) (lf 1044959920871243838) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14161633435) (lf 140750776680518) (lf 14161633435) (lf 14161633435)) (lf 3457325)) (node (node (lf 7822230218758660702340) (lf 125358687682646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341871) (lf 1153022669206519822) (lf 8523341871) (lf 8523341871)) (lf 1049465172316979368) (lf 3285391)) (node (node (lf 88858040197222780681601030) (lf 963869283820683316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270279) (lf 1153018272636338212) (lf 14564270279) (lf 14564270279)) (lf 974947) (lf 1089648)) (node (node (lf 130304812884133) (lf 1022424877082640398) (lf 130304812884133) (lf 130304812884133)) (node (lf 14295916739) (lf 103366441812024) (lf 14295916739) (lf 14295916739)) (lf 139104664395965) (lf 8926396470)))) (node (node (node (node (lf 1335431) (lf 1135020364721520718) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122137102) (lf 124807187480602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307530437) (lf 1153042463234687032) (lf 119311307530437) (lf 119311307530437)) (lf 3514795)) (node (node (lf 774698310208405636) (lf 126455917625396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638441930791) (lf 140752723771472) (lf 34638441930791) (lf 34638441930791)) (lf 778321) (lf 3350935)) (node (node (lf 1270046982567772170) (lf 139648580960310) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13624713411) (lf 1153018271562596372) (lf 13624713411) (lf 13624713411)) (lf 1663147) (lf 3473789)) (node (node (lf 7046897705) (lf 138546787516470) (lf 7046897705) (lf 7046897705)) (node (lf 51132458639373) (lf 7674674288259443916838) (lf 51132458639373) (lf 51132458639373)) (lf 2072821) (lf 783720902088310828))) (node (node (node (lf 1613957) (lf 139646903238768) (lf 1613957) (lf 1613957)) (node (lf 3288719405) (lf 936839988602601510) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 120958896291932) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 7600842263877932630150) (lf 116560715481146) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957909034) (lf 846773496364531724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 107598678076771388835266596) (lf 3359055)) (node (node (lf 104464276209814) (lf 963864885774172204) (lf 104464276209814) (lf 104464276209814)) (node (lf 1026937276696404100) (lf 8117504222524730900500) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 138554371768492) (lf 11543830572)) (node (node (lf 3959775243) (lf 1135020364117164108) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 855787295105073200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248985321) (lf 963865986695086126))) (node (node (node (lf 1187973) (lf 17046945918) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 1022431476971077688) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 891820484667686980) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 10403111059) (lf 117661569302606) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021037) (lf 1153049057351761932) (lf 139100906021037) (lf 139100906021037)) (lf 1044962122311188646) (lf 3391845)) (node (node (lf 99517413499043) (lf 963865985285799982) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 1153049058022850582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17114718383) (lf 14228168788)) (node (node (lf 103915728511147) (lf 1135024762163953750) (lf 103915728511147) (lf 103915728511147)) (node (lf 7583965261) (lf 1153030368069730352) (lf 7583965261) (lf 7583965261)) (lf 1040507) (lf 1026919680147488820))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (node (lf 101716973740181) (lf 124807723860036) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960373571738) (lf 1153040265822011472) (lf 120960373571738) (lf 120960373571738)) (lf 3457327)) (node (node (lf 1252030384766599174) (lf 139652339056726) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 69823216672815) (lf 7674728318260832927758) (lf 69823216672815) (lf 69823216672815)) (lf 893003) (lf 3457393)) (node (node (lf 127005338427555) (lf 954865381221548086) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 936852087592583204) (lf 15638012101) (lf 15638012101)) (lf 811059) (lf 17046683653)) (node (node (lf 8707709976289488486564) (lf 1022413882368851988) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 7674701319752812838968) (lf 14430134419) (lf 14430134419)) (lf 1153060609204125884) (lf 927843786880041018))))) (node (node (node (node (node (lf 155655) (lf 102263641997370) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1022431474555158548) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 7969876246530466807864) (lf 51132995624981) (lf 51132995624981)) (lf 14093884496544902398014)) (node (node (lf 10403045515) (lf 125356003328046) (lf 10403045515) (lf 10403045515)) (node (lf 103916265447573) (lf 140752723689542) (lf 103916265447573) (lf 103916265447573)) (node (lf 8389369933) (lf 1153049061915164752) (lf 8389369933) (lf 8389369933)) (lf 3408183)) (node (node (lf 711652314142883974) (lf 15435956326) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015844126878) (lf 1153035863346249742) (lf 105015844126878) (lf 105015844126878)) (lf 614443) (lf 3473779)) (node (node (lf 1035923583015338118) (lf 7516815414) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 7674737337554715590692) (lf 5302231115) (lf 5302231115)) (lf 1859795) (lf 98966650789940))) (node (node (node (lf 1597587) (lf 116557158940756) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 124807187562532) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510599237781) (lf 140750643232836) (lf 121510599237781) (lf 121510599237781)) (lf 3227913)) (node (node (lf 1215997189164187654) (lf 622646) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93696104730988573316399126) (lf 140752723837016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 827491) (lf 3195205)) (node (node (lf 10671579275) (lf 116558836662356) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 8117396136133673811988) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 3408255)) (node (node (lf 11879653541) (lf 1144016568389828666) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 8117423167627042734118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980549845) (lf 954857687928700972))) (node (node (node (lf 581639) (lf 12080889908) (lf 581639) (lf 581639)) (node (lf 11216124826914795126824) (lf 124807187660848) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 65426780905495) (lf 7969930293024530235454) (lf 65426780905495) (lf 65426780905495)) (lf 3195157)) (node (node (lf 14026940557) (lf 138550948364346) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559987) (lf 1153022669072302092) (lf 105016045559987) (lf 105016045559987)) (lf 9003074083391570215076) (lf 3473749)) (node (node (lf 2617548835) (lf 1144009971319881774) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 7305658333195195957270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584210991) (lf 12080701492)) (node (node (lf 11745452195) (lf 9298113889528636407886) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656582) (lf 1044938479454978096) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443449529) (lf 1135002772669693998))) (node (node (node (lf 1384593) (lf 11543347244) (lf 1384593) (lf 1384593)) (node (lf 12550824083) (lf 124808529936464) (lf 12550824083) (lf 12550824083)) (node (lf 14564384921) (lf 1153042464039993412) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 7748434236364146507923) (lf 139651802185806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150149804) (lf 1153011674090078222) (lf 138551150149804) (lf 138551150149804)) (lf 62129454243881) (lf 3408231)) (node (node (lf 6641602578041397330052) (lf 1135006070465806388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416069) (lf 1153049058291286042) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432) (lf 14362001415)) (node (node (lf 103915728511141) (lf 1022398488668962828) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027440272) (lf 972874282844225584) (lf 14027440272) (lf 14027440272)) (lf 1711436586065756252) (lf 102263507337270)))) (node (node (node (node (lf 548899) (lf 113258623778892) (lf 548899) (lf 548899)) (node (lf 61026184060967) (lf 1022407285433204758) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 7969930289725995352120) (lf 48933972254741) (lf 48933972254741)) (lf 17181958382)) (node (node (lf 13624369291) (lf 139649654702126) (lf 13624369291) (lf 13624369291)) (node (lf 103915996881045) (lf 990906273875329104) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376054863) (lf 140752253075548) (lf 6376054863) (lf 6376054863)) (lf 3277113)) (node (node (lf 10268893333) (lf 17046683760) (lf 10268893333) (lf 10268893333)) (node (lf 139650795946142) (lf 7674521155976508391444) (lf 139650795946142) (lf 139650795946142)) (lf 1941707) (lf 3449251)) (node (node (lf 3825541159) (lf 1135020364117164086) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 140748494979108) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 116558836834388))) (node (node (node (lf 106501) (lf 1135024762768031830) (lf 106501) (lf 106501)) (node (lf 7010555477762724118670) (lf 936838890701586468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121510330671253) (lf 990906279848018000) (lf 121510330671253) (lf 121510330671253)) (lf 3178765)) (node (node (lf 96217938927759) (lf 15301640246) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655849) (lf 140753059471464) (lf 3825655849) (lf 3825655849)) (lf 1859779) (lf 3211591)) (node (node (lf 837756402512576650) (lf 138549069316208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681079912863791333380) (lf 140750106034196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693613) (lf 3539327)) (node (node (lf 15637815465) (lf 9298113878533520130106) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 140748629196838) (lf 52232238784583) (lf 52232238784583)) (lf 16443416757) (lf 1135001673023848492))) (node (node (node (lf 1630343) (lf 13825720398) (lf 1630343) (lf 1630343)) (node (lf 797232803100295312) (lf 1022435874480783408) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 972881979425620030) (lf 119311441748119) (lf 119311441748119)) (lf 3326229)) (node (node (lf 1543675923) (lf 14362001484) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844221098) (lf 1153030365653811212) (lf 855787295844221098) (lf 855787295844221098)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 12013854883) (lf 9371783754641110941742) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 936852086653059094) (lf 118211393151171) (lf 118211393151171)) (lf 8523735119) (lf 12483354682)) (node (node (lf 12550758539) (lf 1135020364117442638) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 855780692532379696) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 15638143161) (lf 837768495663366196))) (node (node (node (lf 1646761) (lf 125355869110316) (lf 1646761) (lf 1646761)) (node (lf 29140480991253) (lf 17181728956) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832787659) (lf 8117504250012521594950) (lf 14832787659) (lf 14832787659)) (lf 3309863)) (node (node (lf 1243039680132456452) (lf 14227996756) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 8523341883) (lf 7969786151448175050766) (lf 8523341883) (lf 8523341883)) (lf 15638257833) (lf 3359083)) (node (node (lf 8412526040113757855876) (lf 98963563315252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 7231916400593078714404) (lf 7047159881) (lf 7047159881)) (lf 958563) (lf 15436128358)) (node (node (lf 130304812916909) (lf 1022431474018287628) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 140749300285488) (lf 5839167571) (lf 5839167571)) (lf 141304224653533) (lf 117656670355510)))) (node (node (node (node (lf 1597573) (lf 954876379626373198) (lf 1597573) (lf 1597573)) (node (lf 91276186993368266130636814) (lf 1022425977131155478) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726246480931749908) (lf 1153035866164822072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17249067261)) (node (node (lf 1207006482449645572) (lf 116560312827956) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9002839869819446395028) (lf 114357464449104) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6376104025) (lf 3473723)) (node (node (lf 14563877013) (lf 98966650617908) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652528) (lf 8560027921910960783380) (lf 175926021652528) (lf 175926021652528)) (lf 1958059) (lf 3391869)) (node (node (lf 7046766629) (lf 117655261069366) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 792724800190939174) (lf 51132727140421) (lf 51132727140421)) (lf 7852564565) (lf 10604290160))) (node (node (node (lf 1155205) (lf 138546787516421) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715618958) (lf 1022418281623388198) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9002984002601856041108) (lf 990910677894529112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293453)) (node (node (lf 113811198828687) (lf 17046683702) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 7674521151578461880332) (lf 12416622745) (lf 12416622745)) (lf 107598678076773038304280644) (lf 3391821)) (node (node (lf 105014031999119) (lf 94565516804140) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026930679425286276) (lf 8560172037099036901396) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484325) (lf 1294471)) (node (node (lf 3959791659) (lf 1135009369001164858) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 828759094768107568) (lf 52232104501263) (lf 52232104501263)) (lf 7986798679) (lf 95666437718062))) (node (node (node (lf 1253511) (lf 15436333158) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 140749300523056) (lf 1466419) (lf 1466419)) (node (lf 118761685926038) (lf 1153042463637340222) (lf 118761685926038) (lf 118761685926038)) (lf 3277079)) (node (node (lf 10403094675) (lf 16912449612) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 1153040261258608652) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407143297191) (lf 3473761)) (node (node (lf 55528894341157) (lf 9298086850338686091310) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 7969930271034297679894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040911055) (lf 13825064967)) (node (node (lf 11068532859376786292772) (lf 1135023662652325972) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843434573) (lf 1153029268558086192) (lf 62127843434573) (lf 62127843434573)) (lf 134155989614776) (lf 963869285229969460))) (node (node (node (lf 1812045835) (lf 139649520484396) (lf 1812045835) (lf 1812045835)) (node (lf 11363716797751741530132) (lf 1022425980218163268) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14765670602) (lf 1153049061244076102) (lf 14765670602) (lf 14765670602)) (lf 3359023)) (node (node (lf 954862087049461892) (lf 126458199326806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576148527) (lf 936852086116188174) (lf 34638576148527) (lf 34638576148527)) (lf 909421) (lf 3375473)) (node (node (lf 88859811084653856798556166) (lf 1135006070466281524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 7231952429390097743908) (lf 15638012103) (lf 15638012103)) (lf 974931) (lf 1106032)) (node (node (lf 130303739076749) (lf 936826794463068174) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1044938479991849016) (lf 14295916691) (lf 14295916691)) (lf 139104127525053) (lf 138547391594550)))) (node (node (node (node (lf 1204363) (lf 963886877416013908) (lf 1204363) (lf 1204363)) (node (lf 105015240155307) (lf 1022424877887946778) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311307530389) (lf 140749837156408) (lf 119311307530389) (lf 119311307530389)) (lf 3547567)) (node (node (lf 79174300680324) (lf 12080513076) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339772698647) (lf 140751448006736) (lf 31339772698647) (lf 31339772698647)) (lf 761945) (lf 3375425)) (node (node (lf 155032951603210) (lf 102265185501242) (lf 155032951603210) (lf 155032951603210)) (node (lf 14161584323) (lf 846777894947979284) (lf 14161584323) (lf 14161584323)) (lf 1071986468854513834) (lf 3506557)) (node (node (lf 11342766245) (lf 139646433361974) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 828753597209968678) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2007269) (lf 810742499852582956))) (node (node (node (lf 1105927) (lf 139647037456496) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 1044959919260631078) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 140752253845596) (lf 52232775721031) (lf 52232775721031)) (lf 3244303)) (node (node (lf 9731956877) (lf 117660227125306) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 7674638245168773726220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 130307766132901) (lf 3408207)) (node (node (lf 104464276209806) (lf 1135001672419770412) (lf 104464276209806) (lf 104464276209806)) (node (lf 1630279) (lf 1153035863748902932) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 11678031918)) (node (node (lf 11745468587) (lf 117655261069388) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300559) (lf 882808892869345328) (lf 114912858300559) (lf 114912858300559)) (lf 17248985305) (lf 1026916381478387758))) (node (node (node (lf 1253509) (lf 95669054717996) (lf 1253509) (lf 1253509)) (node (lf 12550840499) (lf 1044959920468590648) (lf 12550840499) (lf 12550840499)) (node (lf 5973401685) (lf 1153030369411907652) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 12013723795) (lf 125358150811726) (lf 12013723795) (lf 12013723795)) (node (lf 139100905971885) (lf 1153002877996924942) (lf 139100905971885) (lf 139100905971885)) (lf 1071983720075411622) (lf 3424613)) (node (node (lf 125906229436579) (lf 9298122879135705120814) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 7674638252865355120666) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 14227767303)) (node (node (lf 97318390292621) (lf 1135032458745348196) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965257) (lf 936845485825196080) (lf 7583965257) (lf 7583965257)) (lf 1007675) (lf 1035926879268028468))) (node (node (node (lf 9597722763) (lf 11677564974) (lf 9597722763) (lf 9597722763)) (node (lf 103915996995749) (lf 1044959921273897028) (lf 103915996995749) (lf 103915996995749)) (node (lf 14094516378) (lf 990906273539784784) (lf 14094516378) (lf 14094516378)) (lf 3309873)) (node (node (lf 1252047976952643590) (lf 126459138850916) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105015911243935) (lf 882783598598979598) (lf 105015911243935) (lf 105015911243935)) (lf 892971) (lf 3482023)) (node (node (lf 783718705347707014) (lf 1026922976333217846) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 972880884611612708) (lf 14564335817) (lf 14564335817)) (lf 111830139851395718072385586) (lf 17046741118)) (node (node (lf 8707655931444491223180) (lf 124807187431444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 855785090578890808) (lf 1728707) (lf 1728707)) (lf 1139544861982818492) (lf 954865384510095418))))) (node (node (node (node (node (lf 155659) (lf 1135009369605242938) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 124804502634516) (lf 26941189349415) (lf 26941189349415)) (node (lf 46734814781461) (lf 8117450199120411656248) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544365527102)) (node (node (lf 11476787339) (lf 126455514972206) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 972891875365814352) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718556749) (lf 990910671586295896) (lf 68725718556749) (lf 68725718556749)) (lf 3424567)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139650796044462) (lf 1153040261392826382) (lf 139650796044462) (lf 139650796044462)) (lf 109412288176133264657432618) (lf 3506547)) (node (node (lf 1384489) (lf 138546787221558) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 8117504231320823922724) (lf 13893198019) (lf 13893198019)) (lf 1859763) (lf 10604290102))) (node (node (node (lf 1597603) (lf 1135023663256404052) (lf 1597603) (lf 1597603)) (node (lf 131404458762415) (lf 1022424878559035428) (lf 131404458762415) (lf 131404458762415)) (node (lf 134704738771141) (lf 936857586761334854) (lf 134704738771141) (lf 134704738771141)) (lf 3260681)) (node (node (lf 1216014781350232070) (lf 13825065014) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1515577) (lf 1044959922884509788) (lf 1515577) (lf 1515577)) (lf 843875) (lf 3227973)) (node (node (lf 12550660251) (lf 117658348290134) (lf 12550660251) (lf 12550660251)) (node (lf 46734412161093) (lf 8560117993903508357140) (lf 46734412161093) (lf 46734412161093)) (lf 7584194605) (lf 3441023)) (node (node (lf 12416524453) (lf 927843785336537146) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114897932) (lf 936839988267057190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980549813) (lf 1026915281966759980))) (node (node (node (lf 1171591) (lf 1294390) (lf 1171591) (lf 1171591)) (node (lf 97318524526761) (lf 1022424879364341808) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038939215151174) (lf 8117504245614475083838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227925)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 140750105968652) (lf 105016045559963) (lf 105016045559963)) (lf 1892455) (lf 3490133)) (node (node (lf 11208532131) (lf 8412553062806469427246) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 7674638250666331865110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735143) (lf 1089590)) (node (node (lf 12550791339) (lf 963883577471844430) (lf 12550791339) (lf 12550791339)) (node (lf 936862535504150670) (lf 140750106263600) (lf 936862535504150670) (lf 936862535504150670)) (lf 17248887001) (lf 1144009971790233646))) (node (node (node (lf 1646737) (lf 113261241024556) (lf 1646737) (lf 1646737)) (node (lf 837768498751226002) (lf 124809066807384) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368585) (lf 140750642462788) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7674593210272011567118) (lf 1564735) (lf 1564735)) (lf 62129454227529) (lf 3424615)) (node (node (lf 8412490009117514285188) (lf 837768494254080052) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 7674593222366639472676) (lf 7047028805) (lf 7047028805)) (lf 13577312605488510795824) (lf 15301910628)) (node (node (lf 97318390243469) (lf 124807187365900) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 1153040263674527792) (lf 114912791167120) (lf 114912791167120)) (lf 1711436586065690716) (lf 8926101558)))) (node (node (node (node (lf 1138821) (lf 8926396492) (lf 1138821) (lf 1138821)) (node (lf 34637904994319) (lf 1022408384944848918) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132995510293) (lf 8117504242315940200504) (lf 51132995510293) (lf 51132995510293)) (lf 17181958334)) (node (node (lf 7453250302387237781643) (lf 102266661453876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 1022438075651555408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523604055) (lf 140753058463838) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 12416393367) (lf 139654889193596) (lf 12416393367) (lf 12416393367)) (node (lf 516153) (lf 6493992585651732906004) (lf 516153) (lf 516153)) (lf 1941675) (lf 3187075)) (node (node (lf 7046766631) (lf 116555749425206) (lf 7046766631) (lf 7046766631)) (node (lf 1663115) (lf 6789194543922755797030) (lf 1663115) (lf 1663115)) (lf 8389566565) (lf 117658348478550))) (node (node (node (lf 172037) (lf 125353251962980) (lf 172037) (lf 172037)) (node (lf 8781505959783715651750) (lf 1044959919126413348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 114361826525264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195149)) (node (node (lf 113810124972175) (lf 15435874358) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825639465) (lf 7674485122781442850828) (lf 3825639465) (lf 3825639465)) (lf 1859747) (lf 3227975)) (node (node (lf 87421577519247) (lf 139648580960368) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 7231979442191768993812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8389501005) (lf 1294341)) (node (node (lf 15637881001) (lf 9371900854828492554298) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1153049059096592422) (lf 44535523106831) (lf 44535523106831)) (lf 8523800679) (lf 810743599364210734))) (node (node (node (lf 598057) (lf 14228373588) (lf 598057) (lf 598057)) (node (lf 97318457409680) (lf 1044959919931719728) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311441649815) (lf 1153040264614051902) (lf 119311441649815) (lf 119311441649815)) (lf 3162391)) (node (node (lf 1812111379) (lf 15301640268) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221082) (lf 8117504218126684389388) (lf 855787295844221082) (lf 855787295844221082)) (lf 108203214782563297027211302) (lf 3318163)) (node (node (lf 12013887651) (lf 927837185985052718) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 140750106050582) (lf 127007486173379) (lf 127007486173379)) (lf 8523735087) (lf 1089612)) (node (node (lf 1417261) (lf 963886876006727764) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 1153025970023153712) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 140753864818904) (lf 98964972601396))) (node (node (node (lf 7379454317793767374980) (lf 126455380754476) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 31339638464533) (lf 1022424880303865918) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832787611) (lf 936857580453101638) (lf 14832787611) (lf 14832787611)) (lf 3375405)) (node (node (lf 810731505810817156) (lf 138552693194836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 1153018271159943182) (lf 4228309039) (lf 4228309039)) (lf 15638241481) (lf 3391851)) (node (node (lf 1368103) (lf 1135006070465986612) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 7674638258362913259556) (lf 13490512069) (lf 13490512069)) (lf 958547) (lf 15435874311)) (node (node (lf 130304007577741) (lf 1022435872064864268) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 1153049059767681072) (lf 14430150867) (lf 14430150867)) (lf 141304224653501) (lf 125353251864630)))) (node (node (node (node (lf 1138823) (lf 113258624057422) (lf 1138823) (lf 1138823)) (node (lf 91277957943850287122169894) (lf 1044959918186889238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400518164) (lf 8117540271112959230008) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17249059068)) (node (node (lf 9887797121270128132100) (lf 117659824472116) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 1044959922079203408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778333) (lf 3506491)) (node (node (lf 14564139161) (lf 102265185058870) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 846773496901402644) (lf 4765294659) (lf 4765294659)) (lf 1859787) (lf 3416479)) (node (node (lf 3825606697) (lf 125351842578486) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 8560081975002093977638) (lf 44535388872717) (lf 44535388872717)) (lf 7852564533) (lf 10604306544))) (node (node (node (lf 1220741) (lf 138547391594608) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 1022421580158320678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 118759873036376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326221)) (node (node (lf 6420178585566483398790) (lf 12482871354) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716906541208) (lf 7674584201973245181964) (lf 101716906541208) (lf 101716906541208)) (lf 107598678076773038304280612) (lf 3457357)) (node (node (lf 855771350710796430) (lf 1135001672419475500) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670170696942895236) (lf 1153029266679037972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 11543085061)) (node (node (lf 3959808043) (lf 1026933971449659468) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 8560118009296671146032) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7986798647) (lf 927837189676056622))) (node (node (node (lf 1384583) (lf 1294448) (lf 1384583) (lf 1384583)) (node (lf 3691421747) (lf 124807187726392) (lf 3691421747) (lf 3691421747)) (node (lf 118761685827734) (lf 140750239809598) (lf 118761685827734) (lf 118761685827734)) (lf 3293463)) (node (node (lf 12013707411) (lf 17046683724) (lf 12013707411) (lf 12013707411)) (node (lf 103916399665325) (lf 1153042460281896972) (lf 103916399665325) (lf 103916399665325)) (lf 1071984270166999238) (lf 3490145)) (node (node (lf 88253503491431971867082756) (lf 954858786031042606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 8117504223624242528278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040911023) (lf 13825531982)) (node (node (lf 11068532859376786292748) (lf 1026938370301657174) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465225) (lf 7674737344151785357360) (lf 5436465225) (lf 5436465225)) (lf 140753059381432) (lf 1026919680013271092))) (node (node (node (lf 2885787659) (lf 98967723868206) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447603) (lf 1022431477776384068) (lf 103916265447603) (lf 103916265447603)) (node (lf 14765670554) (lf 8117540284307098763344) (lf 14765670554) (lf 14765670554)) (lf 3408175)) (node (node (lf 954862087250813060) (lf 14362214486) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216705591) (lf 140750105985038) (lf 69823216705591) (lf 69823216705591)) (lf 893027) (lf 3408241)) (node (node (lf 88859811120682653817520134) (lf 1144013269855240244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 7674674287159932289060) (lf 14027399365) (lf 14027399365)) (lf 974899) (lf 16912523388)) (node (node (lf 130304812884109) (lf 140752723230734) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761491) (lf 140750106329144) (lf 1761491) (lf 1761491)) (lf 1153060609204256988) (lf 102263507484730)))) (node (node (node (node (lf 1335435) (lf 1026937272199315540) (lf 1335435) (lf 1335435)) (node (lf 97318524510351) (lf 1022408385884373028) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330785941) (lf 936853188714823742) (lf 121510330785941) (lf 121510330785941)) (lf 3383707)) (node (node (lf 94567463469188) (lf 138550545711156) (lf 94567463469188) (lf 94567463469188)) (node (lf 93694038668630720082395158) (lf 1022438076188426328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 761937) (lf 3408193)) (node (node (lf 102815008776339) (lf 1144016570537721914) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624729795) (lf 7231952420594004721684) (lf 13624729795) (lf 13624729795)) (lf 1941613) (lf 3539325)) (node (node (lf 11879653543) (lf 927843783054819386) (lf 11879653543) (lf 11879653543)) (node (lf 100344237589254090412032012) (lf 8560118003799113007142) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007253) (lf 94566925910060))) (node (node (node (lf 122887) (lf 1144052852743716988) (lf 122887) (lf 122887)) (node (lf 7583703087) (lf 140752723427366) (lf 7583703087) (lf 7583703087)) (node (lf 48934106488855) (lf 17181409374) (lf 48934106488855) (lf 48934106488855)) (lf 3260687)) (node (node (lf 11879456911) (lf 125356808634426) (lf 11879456911) (lf 11879456911)) (node (lf 11585104751532957843482) (lf 7969786150348663422988) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9003074085041039229124) (lf 3440975)) (node (node (lf 104464276177038) (lf 9297969756748374245422) (lf 104464276177038) (lf 104464276177038)) (node (lf 47834058006599) (lf 8560280123490093989908) (lf 47834058006599) (lf 47834058006599)) (lf 7584211047) (lf 11678048302)) (node (node (lf 11611234467) (lf 1135032458745249868) (lf 11611234467) (lf 11611234467)) (node (lf 131405666967751) (lf 936852088397889584) (lf 131405666967751) (lf 131405666967751)) (lf 17248985273) (lf 1035923580733145134))) (node (node (node (lf 1384581) (lf 98967589650476) (lf 1384581) (lf 1384581)) (node (lf 12148170915) (lf 140752723574840) (lf 12148170915) (lf 12148170915)) (node (lf 1549287205854937160) (lf 8117504248913009967172) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3178789)) (node (node (lf 14161207443) (lf 126457662455886) (lf 14161207443) (lf 14161207443)) (node (lf 103916332548268) (lf 6124994650483552600078) (lf 103916332548268) (lf 103916332548268)) (lf 1908841) (lf 3457381)) (node (node (lf 99517413531813) (lf 9298185929530488422446) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1153018271965249562) (lf 4899528773) (lf 4899528773)) (lf 1144045712428351662) (lf 14228185172)) (node (node (lf 103915460059301) (lf 1135033558256975974) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027440328) (lf 8560226095687728234544) (lf 14027440328) (lf 14027440328)) (lf 2072701) (lf 98964972896308))) (node (node (node (lf 10403029131) (lf 113261375242286) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 140752723673156) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 8560280156475442823248) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 10256777044238822162438) (lf 15301738596) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 140200551866543) (lf 1153029266276384782) (lf 140200551866543) (lf 140200551866543)) (lf 909411) (lf 3359091)) (node (node (lf 8486285992611741450374) (lf 102262098051126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 140750106165284) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 17046683655)) (node (node (lf 8707709976289488486540) (lf 1022421578950361108) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 8560145035292481929272) (lf 1728659) (lf 1728659)) (lf 2089087) (lf 963872583899070522))))))
set_option maxRecDepth 524288 in
private def p23852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c605b80870113022428e4baf975e15845d4493d927a08fc1208930927b258c11d893c9bdf0d6425683210b150fee2c580e51bdd0fe61fc83fb005137be28c8517011e35126f6cbf706262f1a6f5c547099937a604480b88a5b14b40aa81d49bc7378c02684569bcf12bc28c816903f937961c283d3077530761898c1c9b4f00841c58da69bc7115c22a832106ad37861b983790645377e2e785d1022e0ada6eec59f07e2162a3fbc057003605a238ac4a70a9616dc3fb46d38da61c523fbc17109991c862ec87208d1f1fdc24387fc8c3f187c3474ddb8cf2085a6ecc58f0a52178e2ec85e29baf0bc417687e48ce71bf43394dd585e21e7a6e9c037007216846634dd1836e36222f2c5d90bc932ce0db8cb29a1f076c28e47218bc6343c39046c18dfa1b026e7c71f0c3a0c526e6c44b0b15372e0b7822e8ce305543384dc984ce162a6e3c1b51b1119c62cb84a50a5a08ec0d984b703aa1b7438686709b7308ec6dc4dc584ae0aa41504bf98cf61a52597cb2f04de2fe2670cce10af919d639186749b8712cc5564dc1831228f26d6cdad00a136fe0288dad013136f666a869c9b7712046624db98366085a373c48b197d1afe373870d0d7d36de23084528dbf1bf436f4db58a8e132a312c70b0c4a01426cfc0511b3e055a6d9c6dd0e1a1c626d8c22102fd36be227813e8c9f1c3c32747018e2e1c042be46458e2219126d6c62f0c4536ae06680fc9b5304440824da786b20f3a4b2c25904b62592343c70d0d0d1c0e38687030af918e638786388c5f1c443174da586fa173a6d1c62f0e2219426d0c05102b2367e33086229b3b1a4434246638e16198a6cdc0c100dd328e65183148873045c03741918322055a218c4310b0210e26ccc5590c25365e23c8d958a26184a6c9c5310bcd36462ee82f70dad344e2448d128d931c343644d1b818e01ba34cc6a30d311ba637e86e88a0f141c68d86949a33177417b8d189b1f08ec10c47218e421a3c301c5db0c0615dc15d4d8d8a1a11d26c5ccd50e2536262ee82e91a31361e06383e900da094a6c2c5271a611b4e38b86d28d771c8c35d4d1f894e347a6c1c5af0a8e18026c0c5170b0a11ea6a7c343099532762708564992f325c1698c9d04c6353a32cc70f0cb1189e3138050992f146c0e581cd192d187e30f866e9aff150430046f18de2141a6bec2d51af716246bcc26304ca35366a6847c9aef0fc423a46198c321c526bac3d50acd35ce05a83ca9ae30bfc6b64ccd82560e3c6668d708c0f176c3034d71839a04ac1694d6f8a9a181a34fc7150e2e1a7a1f2c3e50d751b5e2d986048c37186c36b4d6d8ab6184a6b5c2d51ad3162423b43f587e60fd40144d678602184a6b2c1271929093e68786748497093c032824a9ac7028c1e54d618a5e17826afc54f0bb616cc17d86029abb0e2c1c380288bc3176c2f08d5b9a4e35662ed85af0a8e180a267c4a7099d355e255855506a613726aac1a3033a13026a9c4ab095e05fa376c61f0dda141a6a8c5070e261c8c3764d4f84ca35361c7838d0051352e16d853903f5352612085649a8f34943934d45895a12bc0144d438b62124c3004d418e361ade37e86b69a7f159469ec7150e2e1bda69dcca10de934e62938d210aca19d439186f49a6f0f441e54d358a8234ce2ed86029a6309042b34d2f8952168c29a84c09a5b02d40e382fd046534ae11e85669a53049c6544d279a1e1c8233cc6791a4b1c343734d23836e085a690c1b3047a085a377c6ef0a0d347e1a184ce9a3b030c1284d1b8dfa1bc268cc25b0575345e27e85050ace08241dd4d15836e096c1614c9387e2324a300c5db0c01344e2d285f69a2306dc11f82169a1f1c8c389467b8dfa19ea686c67b0dfa1ca2685c17d0aae0602684c0510d1a189e37986269a0f0c641ab4299807206740a38168851f0a3c2c1829881b30fdc23b40d781b2035c2c54d0584ba0b32681c0370b3e168407b4d018b12114a67fc4d306ea33c267ec4ab09aa147267dc14702cd33e62d0829299e3012c6784cf781aa03ba67ac0d5022603ba679c06700ca014c678c181004e0d62677c04d06ea01ba676c4ab0b150a5e2d0829699d70a0c15b409b806a026a330c7110cc1000e025800299d3067402581470301000e0c0801300dd00060048003000201441a286210d571c3c3554ce78a6a168c2fc4ce586fe01ba671c4f70bd21bfe389861f0d1e1bfc15d85030af913de27b84fd0afa0aec670c7030e1a1a4a66fc0d301e93376031846a888f0fb422e844699b715741e74cd9824204940144cd7871a0d5a66ac7230d1d334e2ed825b0b660b0c65a860299a3330425143e58e461b421efc3df00ce0f92667c3d3070a0e8a666c58908f9332e0e581cd192b325423e4cc9869a00a2658c4a50b2e14b46584cc784ba0a5a662c45d094512fe25484be9987194c385863c8d4306d415f461d8c3a1a82660cca10da132fe1fb8cbd871211d265dc38908f932e62c985310bc532de1f8847a996b1c94348c7170d2132ce12c82ba9963055425d4caf87a6128a656c12719570e24654c3f708f9329e2ed854f0366180c28387250ddf1c5c3774ca586320dbc2ce859f066d328e34e8ca18e461c8264fc5a50bf9327623d858905a5326e1fb8474993312042084c9788f632561fe83ff0051324e2448474992312341c28343076d) (q (ReplayFast.packedGroup 6 0x14dc28e81e109813aee0748e8701f902a603980a89d7310940784eb781a2047407e86530cb93ad603a8093023a196431640b980fa02f405c4603994233543014eb38bba3ac437586950e52180a758c5730af63abe6998ead996a0aea755c3f91d2e114c0818cc89d5306940b44d3f9a7e17a2742cd5d1d093a9e12b8ea5855209ca751c59109061792750c307016a0c22615cc37093630aa670cce10e153a7e6d984b48aef15dc15d4e9d81a203ea589c079014d1b3e017803300622c4a274c6290d9e13a274dc5311d3316442f14e9787f2115274ac1b70431345e1b78d169d2705140ab4e9183ce059a747c11501ed3a360e082d09d17349c2f34e8981d23a1e32286509d0b155428e4e83832a189a25dc52b097518ce31986488d9b018c128445f8c4e1b3422f4e818a720b6c2fc4e7f82de086a083c0db020d39f61548257054539ee4d383d3134139e629c85f88b5b16b42c54e778aaa0d4c26b4e758a9e181a739c5a70bf139c62cd85d29cdf06f40ff4e6d837a08ca735c1bd0a3924d6297893489770ca425d4e698592162a733c5e91a4e18126aac59d1aa939962c9859112e127662db85b913b1398e08681049cc3058c2604e5f82e2085a49ac531126934862a88d20839b07341684e5d89be136272dc163098939662c985e49caf189431e4e558a3607fa729c25b0579042e088810a8d031a042be4e518342060a219c59f0865393e1f784329c9b018c1f44e4b84ba0a4a724c1f30a39391e0b18e458a6e1312721c3ed0821390612e858a9c7f1c9430c85e89c7b14a42c785e89a0b07046824e3b82b607ea71cc5550b020d4c26b85c108a538de649850d1a2538d618e83329c67154c3064e318a62178a717c5990e0538b626f8e23867a135a6aac4eb09ae136c28485571aaa388c0be4e2b87e210ba714cd270bc5389e2ab84d69c4b052c0b2471d8d8e1c72711c1470981388618c83549b5712146da83d31b561c7270fc5e31c3b362c15e46c58a5611742ca83ed09020ca4208839d0d6e1b1270dc55306e60e0426b4e19834605f270bc113056d385606b827b01dd384e2c88db49c230cac34d80509c1f14d42d185f69c1b0dcc1ba85ce9c17071c11b4df58a6a37d2704c085016d381e06d8e05821e0412701c1af09e53806314866d02e537fe08980ee9bfb071c1664dfb84b20af26fcc0d701dd34e62958d3899330ca422e83ed0b2a32626fbc5a9097d37d62d184be9be7116c2eb4df18712324a6f5c4851bcf14bc2f34dbf8ab618326dac4851b6314bc2f4470f87a61c3a6d5c61b094533162418cc49b4f06940b64d938b3617426a7c1ad09e534e619484b49a4306cc37543c78a260f1a68bc31906b134562ac860c99d700b46df4ce38aa2345a669c5d919c532ce0238df0992312a46f34723802e369a27cc23d1a7113de27c84f68e2f16d46a7471185ee334a387c54919211c362538dea8e1717746594709808236aa383c4a71b691bf60258db08d43177435041918062064237dc5d91b251bce08782b68de3151469046e385ea345236bc5db0dad1b6e0d38cea857f177415f44b5894a12d2074c02f01d1132e25384ca82b300c40ac41578062055a196c03306590cae019832a865f00cc1974097805a025a049c02d012502560168094813300b404c40ff808203fa07ec04101f903ee02080fa814b00fc05240a9807e02a2053c03f014d02ae01f80aa82eb010c0ba4177808605da0b9c04302e503b601780ec81d700bc0754347808a0d1a1a4c04506910d160228344869701141a546058bb61812266c4a709991ad638b86b48db31c5c36d46b18e461b8a341c7230d05199637986648c671bcc319463f8de618fa357c6f30d611a9e38586a68cd71c2c33546538e16194a323c70b0c8d1a8e38586ae8d031a8c34046c78db21b1a35cc6d90d711bae37e86f08dbb1bf437d467f8e1a19fa361c70d0d851aa638686dc8d371a6c35446b38d361aca367c6cf0dd519f6367867c8cdb1b3c33646678d9e199a352c7110d49196e388865a8cd31c3c334457d8e1215f2382c7070af918ae382857c80a318ac02846298c520142311c62300a118863108050874b0ca42958595074a02441008151097535be2ed8d6e8577177415d42c38bba0b0a15ec5dd05790b062ee82c08bd317642f445e78bb2179a304c5db0c1112de25284b68973129425c44bb894a12ea66bc04d19ad37a60238de89bc312b46f04da9809236a2685c04b1a1535562548d549a0f01346834d4b8382352a696c55d1a59350e2a68d4299f7067467d4cf5806e33d267fc1a319fd33de01b8cf682fb012c0be417f809605fa0c0c04b03010616025818486b301341ac4357809a0d5a1aac04d06a90d6e026835a8307012c0c141678072059a04fc035013d027601a809c864712b419140f5806e03d2078c03701e103be01b80ee8177011c05d44dd8956137266fc03719bd041e024810682130124084410b8092042a05bc047016d02e602380b8814300d405040f3806e03ca082c049020903de01b80f6898312a426044c38952130a26dc4ab09b5136625584d889af12ac26b4165807205920b6c03902d905a601c816882d700e40b5433580760cd2199c03b06650ce601d8338866f00ec19b433b80760cea65cc5d91971131625484c48fef00e43fb4d538096354a652c03b1949) (ReplayFast.packedGroup 6 0x7040ff85fd012211fc1d183831086049c666832b1ac93c8e16d885d0482149c2b38f2187b621f2656c48f195a220a78fc489193d32b6248887f195a210a78ec6990e5a34ca78dc12719753c661788d329e2f138429f8d489e2b34cc28082ba83ab09040ea4d498a4e3522340cea704ae1a02789c37b06750fce1f985cf06f60cd2788c4eb0ba9396e1a18d4309261ca436083b6983b163460e888b0b22163c2c9888110ee222429188850952377412e887910f621f424283db0bce1c6c38986b719aa371c6c4885d0a0a14dc72d8f09864a0e7260ecc1d111a1854783c07111113bee30a8d149b7b36f418a4eab84820c5260eceab111621f460e888511120f6c78485410b2e21dc2ca88810a561ca439286dd0d22159c2448efb0a72090442e4c1d9e0e21dc2cc88811d56222c29a887d0ad6163460e87290e4a222436e86910a8214941ed85670482217424485fd05b621ec1768dfb02323c3e1f884769e0f3aac445853510fa163478487291e0e1b7442e81630982137c4448f0d8a821494785c3db0ac53c262b58c1c9e0f1ca436e887d0a66222412085411e0b0f6c2b34f03836a0aea755ceab0e4a186474b88889d57163c44284a90b2621dc2c888810ad63aac6bf88889d571cf439f848f0922220c421887f08c232ac0928ddd04be3aaa60ec8890a82307277dc58d0bfa3bec16c82dd10f63bfe0da885c9dfb137c11c85649df715c42c685fd05b221ec17682ba983b34cc300848f0922220c421887f071234a460e4ef9871a0cd2730c4df1a66090473087289def148c2f34ef38db21bda74bc87d0a4612142f34e618dba1592633c5b310f10c36093830c983b0bb443d4baf9a7618025d4c3891aed2e261fb858a95ab14dc7304a9d9a76158a54cc3df07d203041e749838b82162a080c023003a040474b46db821e171433ec10901bf037c06e858a8cc701f405e809c8c831acc320432b84c6072c169419186be0c5c0758191065518de0168041019a18a631183cd8c8a03aa1e3c0cf01d509161e383cc82a7154c30940978c5219f4122407785e60bac177898280e301c404b863717da307403b8c8302a6197e2508c8a8c6f025c0368067175d05660218031028a36840ba86690cbe18842738158812f01c404b8e331a2a36fc1ad8c7307be320c1ed84a107ba127c6458c8d02a62fb412586cd039e11ac200859f08423bfc6338ad9062e0264195869b0c6d054e77c85cd183901c60388e331a2a36fc1ef849909360904121823f1de630cc63d81170b9a394436d8ef7175101de1bf837d00da01ac15b85a10b9d01c603b83d900e236fc781407180ee0ea404b8e3306b601c41f380c701822f6c1da8aee80e301dc1ec83a9012e2f846388499076a2c1405f8efd017609441258efb00e2061c0d681a5033e06ac0e78ad3012632145c48ba9182a198c3184077812e38cc56a83db0a4a36fc7818ef117c22a6454e8499092e092c63d8efb1902073c569802d0d9a11ac20084250842345459e8c630c1a0d6c1c9853d18e2159c022831706be1be437b86a90dde01dc04986310d46191c3538625068e03b419784e50b2e054c25b4f0380ce01b41288be109320df45f34f01818e0fa256ac09715aa126c24c8dbf1df73bec780806700da0df41288be09e033c04034806304a20fa45f04efb97ce3bec63d4f0188d6167c68a8eff17c203141f34eff818609440d681ab0ba13bee061825100da0fa256acad51df51b3603486cc9dcf03ec005817295ab3bfc24d849915a92ebe6df825095ab2b5475f8b05175e2c1a56acad315aa2ebe063837d175d198e331866b028a3b9a77fc0bf1dfa09440d581ad00d201b404b849b0932345476e8c7b08d6167c2e84efd8ab608943084efb9582126c24c8be117ce0df475f8aef01822ebe68a83e68c9b156c181861083231a6c3264097812e0904121823f1b7e38cc77881911de606840d781a7175e3bdc77ccc83191f15846474ef78086126c6428b89028a221c6d0c03109c613846d041919de2025c120823f0c1a14446df8d151c663bcc0c8894f1905064621d849b093230cc63d81170db62e240c182b717521714134828504ee05142c58191167a113432f8b591deb193c3844ef38626305424d8c1c929f0f641ed894e9de334541ef4eef87ee114a776c06d00ca0f9a775c4e10659025e68a83df1b7e345471980969dd3036c6d44ee782b2055c27082a902ed3b962128ee39d1e03c42d080d69a7f148c69f4097812e3b7e5f68bad89362f8204bc24b039e025c128806d00d2061c0d681a5033e2eb424d8c8517122ea40188043186607ac76f8ad3017600840388357012631c43188ee186c618925d6c1cf19062eb41ed83dd008633ac61f81eb15b1025e0338063018602fc76f8c8315b22c241ec83db00e6025c0534edf8876126c24b849915a62c146408c7b00e6024c318862d0ca618e405383b518e20d5c227802516b21c2475c8b3c9dbb031c1f38edb80da094276cc5231daf164c2f14ed58a1a146c0fd4ed38a72169c2fe44278836109c2c54ed18dd218aa767c0e10b153b3606680ea8ccf052c0b4464b850203ba31ac19d02f9013e02781570cce192c31a8ecb81d2001c0494ec9889e0422763c59d09813b1621d846a9d87035407840978c76025a760c07f01393afe03980a7012a18ee317863a9d7b))) (q (ReplayFast.packedGroup 6 0x172c149491b8a3212a4257891f013a0194061816903f5039634d85170b0a039406d847c81cb1a6c2c2858701ca246c76080c51405246e34d85870a7215fc00685f90c2a17f428c84a9095612bc256820103fe247c0d28293030217244f485850b0e03940948121123528460f38f708d3714e42bf800d0bfa12a4256869b13d3122419c469b8a7215fc00685f90a323db42fe85170b0a122434d89e9123d1a6e2bf869b14e628dc2c382931422172c5448a0295e7190c574c659023929ce28c8f6d0a2e161410089e993d211f234dc5190b0e12a4255857f0b922ba40788293192207ec52b8d4f06fe224444e88950d362262538cf5310ad28de07a80f1050e04542ea4a118a2e161423e85191eda144428b85870afe27a40ff891f0526172c5018f0107be01641e789ff810a35124f4ca0715e5247e28c8f7892370c244f48917123e0ba448d491785da245a4f4c9ff14e627a45378a71146e28441b3840d19fd245e178891694af3da452b4f7984023aa40ff4f7789922412474c5850afe0c94206843511d13dd6212810c9ecf033407d4f5d86fa3c026e0cf5d14fa0d9454b4a2f9ece37045174f6d807200d41004b078a32161c25484af0afe07fc0fd8b071ed93dce03a80929ee3295c1898a449d5312a42578ea89edf0de419a4f6d852605a2086c10d01a603c27b5c3030c253da64fe826f14493d9e0ca818f143d3d960198031144d3d761b5836714ed3d360a28d9e81db03b43114ecb8c4a188c31886451d9503b632280ec9b4b00bc0198a00954308941284a07802e014c04e49cb8a22145c1e289cb140d2a4e1438f469513013428c84ab095a0dc41ac8ec9040207fc01c81a7018e3d346d2806e949f01f405d4a338ac23d72502ca05149e062c51e4a058332063c5194a0394062a2424c8a929407128424d8aa093f3195407e49cb8956282450289fb13f2158450183ad0992272a7b1c0d501e9175e08685d69e8f12a42578f469ec30f041ab4f5f860e04da7abc04500822852706c313148d3696087858508a9368625584af03012a7e6d084a1093e2a7a6d0ca8f093a2a22648c4a9095e06a40b44769835207f234dc3db065229da196ca7f081a2a92006cae10be20b7425484af0afe14e40e78da500ce019470181690b9e2b546488e0d0d9e28c45568a7f095212ac1b384b3032a23fc47e876900a2368434d8a9b001a0cb2706c4a9095a108419b4c9180b6019406280c71921369616e8ae10be238347018da507023d5a701c4a90956380c6a78a5e9c1b12a4257857f0b9e2b547af806d06ba38346d2837902d21b3c2548aad150a29fc54d8a31008a0c5c0ca84b30c4623fc352832d87b60cb27afcaab09360fa454d4f5d8416025a7adc7410e8a01ba7acc73d0e7e01ba7abcaa509422a6a7aac37706692c1e01b8b0691d312a425588ed11d613844744f53895212ac42a84e110a53d461bb8ec89447288c2598a589e9b045c03781ab1e993d3e6a78dde9e9b069c0fe4da58afe0dfc6d24e0d8afe38326f9c1251be53d1e0d381689d9303141f44df38242351267fc18f0c6d297e52f831314a533c625484ab09e5329628b858508f92c1e06a8af380fe3512574c4a9095601ac03484f295c3145c2c2847495ab109474749f7823211ea3ecc0c707cd1b6e2d185fc89ab16ac56a44d380822b844fb804500862c0457487d909a613542e785d1089e1b6a572c14d04cd2b7629b84be8fb3010c5748045160227dc3ec81810046053426a8f4d19e2042226ac59f09a920860888ec88fb30114580806d00d21f64583844f06b2009408447d980862ba40d081a31be5175e06980ee89ab011458084d5089e2c1c24c8b0889ab3d1c0218ae9008a2c0467f8b0b0fb22c1c2eb806b00da042401180d309aa06022ebc7d9160e0114580804315d233fc58588210bae0422410cf47008a2c04012802301a60d6426acadd008a2c040218ae909aa1684652859d059a2bfc572840d096620823ecc0451602010c5748cff16163d1c088810901a6168465285c50b3a2b7457f8af305322b9413784b30fb13d1e0228b0113ee3d1c088844f0cf93d2e1c483ca9e8f011458089f71e963d347a380451602010c7a08ae89e9b11442c54f4b80862ba47a58045160205347a081809e97067c0d08f4995de0c4c5794f4780862ba40228f47160133c6035806919e13d1e67f8f470baf043c2eb4f47821233fc01185d71e8b06840c04f4381a604340844f4189a6173a79fc14702c90b360b48299035213620e5c26303960b3270cc4dd1c32135a79ec4c5035212fa79dc5bf0b150506024804702813ce60938d7b1e693cde66582d29e6b049c16a8ccb8a36332a799c5b31a653a062cd8e808b5b0fbc2d6432b8656222274bc59b0bf135e66da887c8e2f129c38b432b865622346bc8301108535e66bc85890656223430985151d2e0b52798c5591acd3cbe36e8d489e5b186476c4f2b9c6234f46a44f2988b6114a793c02302f905660ca81589e4b0cf41e883c49af335e4195888d1d2e11dc23e851b0a26145c169860d0b1617ac2cf848a9e471c6c36e85629af31cf439f8d791d2f049c4214d659c5234ca666c35308a532b61c283b698cf34a4093851b05a90cae6338541195a180439286191d2e222c2cd87290dba1adc39e873f1e4621f41ed85250ace08e4120885d0a72) (q (ReplayFast.packedGroup 6 0x1752823c36b0c4941161ea904386523ea2820c4df064a12fa81fc043007e086a81ec5830ba940ee6c58e30a0730e143754d099a120ac2818d031162540de2dc8cd2a06b012c02684dc9c83146c0fe45ab8b563902378c1710de13aae0a3817e8d3f38c434f8eaaa067033c0744e899d1203ea73fc55302a613641738e7ea0630dac72b502f871211e26e4c025004e3722816c3d51f5140ae071812ca0530e246b950058b2a14948028d3882b70e3c1c68fb10052056c14842bf85d606dc15f5027815a0322382c2e91ca51b1e20886c70e0940962a486eca043150c81050238aba0e2428e502187aa158a779cef30ac539760b18203004228da5ddc2eb177519e62a2867b0dba1bc472e8d48899b085c33c84cca03f03e422c501d8cf61b7410b85651cbb05bc72e4dbd836e08fc6de82baa037137c26a4b258aa61362205c379066510262058409164940661e590178a1a146c1005003895214dc72390030405405601c803503f1404e1e583830dd540361c88566980b0084012812c8407391c10184d4937f149429089be964714cc375440b964a102c2078c04963f266c11f894288132c7c2048b2285a7070412e82d705a5341616b8d049aeb150c6ba4ccb99964032808c2d50a2a184a807c4a70b6e05c4342500d9af60b4a805c0810139402651b807f0401401e2078b26a00b3bcc2b2500386361472050c0c3014140062a285649e7b13ac26c44c19e7a13041994fff86360cca7fec59d09d635547fdcf89098503ce08a80f286a301341a880289ff306840bf4ff78b123fd6309851308f91ac635886f49fa306b41294c179fa211d2592cc17164a10346034ff383fe198c7364ff18092011c09f4fef818e094a6b5cd6b0a3611e27f6c589059211ea7f5cd011b521162260cf3d00da0dec0b284c09fd3149c0eb4fe780d2068407882949afb332c6be4f3d898a3cf40b24d738aba35ca7f2c2f11e653f8e0e382fd05a9027e03f809e9fc3352437686f49c7706dc12d81710d130a8410b867b0d1126be0df8e3a932326bc17682e9132126be4d782f112f53bf62ab822f1dfa13627efc4df0ac9376e2a5823f1bb53f7605782449e6f049c79b4fdb8b66328466a8fd99a6614046c44fd78a52163c25b4d4d8b1209846a64eb18a8a3ac21ffc47708f20ffc7eac38f00513f4e1fe838d08e93f462c2851c9bb705c46ed8fa69f9f15041208cdc8a5b08ec0d9852c9f9b06dc6ec8d8b1b113f2e2f1871319aa0bb42d98d890a02359264ec23f19393ece76b8d8b0e153e9e27087149e07096478148e988b623a2742c4ab1d0938fe2918e3e9c53148c7144e1186be3842145c11305152c1e2858b0687e7106c1f94ebd89523af26f7c04d1bdd34662d98d189c8716447214f8f8a463e9a758c5231f1d2ba60688ae8820301740804e6381a6398a72dc54d1cb513fe27f8eb089f3151427c4e198aa63862799c5411e65079e06181e69ef30dd47d94f1d834e3de2749c1891d25247e285891e8e2f152438b4e91834a3a4249ac52312691c362d7870c8e0f16bc38346fd833e1bf2371c5dd0dc521ee195887a89a700fc2694a4f817a293a723c5ab1c8d38861b78e209a0f0dbc6834cfb807233ea11bc55d016a08da68cc2f71e3a34627e4c23f1f8d373e11f8dcf1db138fe71f8f329f6309847d84e299c523cca7e3c2eb1b7a3ad2739c2dd1ce513d627a84fd1d5d10e60d5843883cf06940f382528d0b1c0434282a09f8b03140504fc38b52130a043c0bf0176021c0444fc18a1a0f2a7dfc55d07913e760618f9c9f7b145428d83ce9f7703147604fb98a1214540fd4287835a0a1a7dbc08d011614727dac4211f113ece26883bf06ad3ec612f80289f5f134428e4635828e18d27d6c0c107c1367612d82a51b3a0aea7d5c25f04c23572721c4871c853ea61c2839c9f4f09047188fa59a7a159a7c7c23f0ac908d658980d11f1d08b611a851504593e8e2a282189f43166c2fd46db8a6a1b6a7cfc72d0c0d3e7603f809a9e6b162479a4f9b8da232846a1469b819a1a6a0f0c1e10a393e6601983650c4d3e5e1b9806e9f2b01e47a94ae980ea00b40208ae90c413e4e1158e089f230df41f04f878b7a037a767c0751b5a3e1a071c0e31d9d080e1bd833283f307e428782029f1f330c07d4f8d9a16135a7c5c16515ba05a27c4c31906de0cca7c3c39701293d9e03a80948d371a6c7b34f8580e6029a7c1c37306a93e0606d810899df06a46774f7f8ab21842539c0d514e53b860228ee09efb052c1334289801e005c0374279851209e42c54d0381de340c06b4e11808a0c5c7084f7b86fe0fa27bcc27902d10a2e079827b0516162a7b4c55509b133d61428cf481030204041851c9e7f067479f4f53875e029a314c02f0c513b4e0998e08878707b412541078222041a1dec3bd0786147275cc37d07d13ad6175870a99ff0c0c0be4ce585da06d43014cdd8b660bc41548ca31a650ce616e8ed284530c7419c421f843e08a428e4191819e103c0c84a89819e09bc0744a73822a3ae2508c06719b9246e1f784610b3e10d234dce8701d5021e043821f01750a1e0638ce481cb01e4052400d839e003434d80cb01ca03541438a1b1d6a279a143c0e50a72003434d801d1236146451b8287142128de0fd820113d3030c04e40e58a72003434d801d123615fc2fc858701ca) (ReplayFast.packedGroup 6 0x16ac48a4ff791863e5e0938ff7202130861888c208dcb01347cb454982e2152437286911ba1453e29c85fc8d8f165424086c69b2b3654654509387ee0e24721909284370bb478142158436140410a51458a964512390c54f0e4145362ac83ce8a9316d42a4504d8b42145c1c7904ca09f413c23e50518b420fdc82850e587da16c427f50978b6e425a6a8c38b01620f3a669c5271fc115ee29390e503a915e625285291aa2376227dc7130bcd0e9e2bc856d0ae615ec66940c5818a3dea1cfc3a709f60e7a6d9ce131b6612ea8a5c58f1f953ab617687218e42452c2b88eaca29734cc2b587209e670bdc79951498a46178a8a3c2ed0aed451617a8dd102e22fe410b4d1f8352059a2a4c5491a3d450e1c683229b9f0bbc6e7514180fe00a289fc5a1007200dc14a4911848224427f3c19d1fcd311624d8c44a27b149482b4ffb8aa6417c7fd84d8a277010c0c4508f8bba423a89cd1391a71093e2a28d23007e093a858cbd509662dca721c55506a642c409783ce8e3b0ca4709871d1c8544e66d98e12a26f0bec71f51358e263284895513389022352898c2f1108d44be17d8846a25b0d341e24f2f9e5e1ca2895c2f10dad39d61798e74a25314a474c45778c0e18142808576a24f120480fc3ed203d449628d8a36a03f117420842a5854a0cf480f4d418a42121c1948d411c2533162a08606849f06dc11f8dd9049e0862369c3d91d321b4c662510fa21e36c26a0cd412059448e2458cbca1b7138486d4d23847e15142ec8521094a0bac0db8dd90e361c4c33d86dd0dd633546918e9520ae400415f818f0756139c72b8b12a2430f6482b4b378b662cda88fc12705a544762918e98a23701140219084a2330d3422c46c587a60e14362511787b6334288ac5590789444e1b98358a22308fc6ba4a9d8a822a746bf46338c663b32887cd3d20ad44362c78e30a2170e248714dbb87a612346dd5109891e16c46bf510786ee2a620e2c1c52045441612b85990e01440e26f8d389e3316cc78c51018c32179a87fc6f720ad43f630a80709e9b0fbc23084549dcf02d41c48cd9069a336a0c4c1891e9919ae329866b1dcd029603980a49f3b07ac7ce50fb8b3617da87ccbe7163610345ea4c01862230027ebcfd71b6638f287bc6d5094543d62448338a15742ac0ff50f38dba1a52314c0cd0c5140ee81d8dc6a1e31a4430c8d8909fa178a080c055020118262d886088b5712a42d544bb8b2a12ea842c5af210934e62ca8d38a1df148c4df4f1d82963c72876d065017e04fa875c1190579425e12d90971ba1141e0db85071ba13bfe0db8efe9ff718d47fd50e9993632fc66b50e78a6a4152872c61f05750f8603183e0a1c702d466d50e187a63ea286fcd8b1ba143762a183d90ac5436e29f8562a1b301e475b4d018b16116468090d78222435606f8104a1a70c9426f8df49d77033475d50d1836e0aea6bac5251ae9387670e85e4a19f21d473988a0837f06fc0be433586320cd2866c5a915b9432e05780c8a19340bc65d83f1091534ae1ec8d2aa18f0f642b350c587b614942b350c38a82158a49bc525126d32b61e98caca183010c02082a4a083158c82083a0a07314bc81c45fb866a10da2d3c5a70bf542fe08c8cba936f0f641ed89b6a17b1204469496b87b625aa85dc307027942e61c583ca9fe706f47f950b7854e0a8285ac325086d39ce29c8e72a167157405a8230995f124465750b186a61162856c49107b2128a830c1b5215918262a684930c112cde12d82f720c110162028403166d42be0de8230a15b150468c50ab8cc608c20f4c55709b107660ec81e90a393b462538ed10e291b1e25283290d8d428e15390a2a0f341e430650a98aba39aa853c4ab171142961928fa8a14705bc15050a1890e38fa84fc5411c51427629185e8a1370d341915099836a346284bc1710d261a1c1505095804604b2716c3850ac638b41db509387ee333465550918916036271fc5411c7d423e0db86ec9d3706d474d8d8b05752c8e1c28b22a037406c38a4ee98be2046406c4ccd86a63334774845898cf049c6bd8c66a11b15343004eaf85f2153c0db8eaea1173edc09650898c26144c64d46ed8aa20e1437650878a2a07fa7eacfd31faa11d2812c4a7204942162a384cea10706dc16050818296162a83fc5f117e141f628d838d071e3db4014507b8c1e183416390798a2632a22f5c3f70be217ac73480d8a0ef049c06c507599ca19ba836c53320d941ce01d8037081141c613e858a9cbf06cc11d8e5ea0df0fdc22a813120a34144654506d8a9a0e14759506b85e615f2834c1271fc5419e65a870489ff176c27f506189ea3f2a78ac5dd0d2241822bec54f1a65140e349850289ff13fc2be87030d32140e3938f1489ff140c27f5065827e04ec04280ba88af14c46b2437586ea115a831c25d20213b6e0338edaa0230c040939010a0c3412c3804e89819a3a226fec3031b310bfe17f8dfca0bf154c26b4e6b8a7200347355001847e400282ec3790675416e36e86d4a0b3168c29a84c4a0af08fc2a28566a0ab00ec01c84c4a0a7156c7b546ff8cc63d2a27bc5d905d2096c2dc84f70dfe178a828cd4d209f145c2c5503784b6164481b4d4d84be3532826cfb10b15412e281857b057540de1f69036a09308e40fe42d589be4122168c2d505a209741725049854e)))) (q (q (ReplayFast.packedGroup 6 0x2a240748a1d000a002c06d8623006a19844f581d302ad0416024829b14b2039c1498a2704de2a240748a1d0196041406d4169833e088c6a94145805e013c53b80ab0c4e010c51c829b14b212a40a28299144e09bc3a1414581ce161c255857f19d20a52055c35d06d20d843458a78809f0a6c07385870afe013c14a82931ab5013e14d8a591c1a013c50e80cf0536296405580e90c9219940738293144e05a44f98079028905a625584af061e29bc37e8225049628e40e78e92828b013c50e80cf015603a4321863901ca081405383a91db902ae0278a1d053629644f080e7005e16142c384a9095612bc256857f04de289c530803902d232443fb816b053207c40368a7d039e28e44f580431ee618c43128ee1145229d47b083fa809f0a6c52c802f095612bc187831314c229bc52389c71f3a1bf451389eb147209bc0a280ab040a092c0e7804f2275278625484ab030e066c53e837f09e519ae0fe82de820b017409781048cd30894769429b94f6126453c85cb14fd062621d870882eb010c0c7862282e728046668a390b0e12ac2bf82a701560a4c0b88a27052a09bc44d40ab82e602ac0c68043095212bc0ba8e911d5227ac134802d1a1105d60218a271eca05147004173815605cc01b818d0086145c28c84a9095e0a7414d8a1314de01240698e631a8a04d4098808f13e6287474880e51eca395a055c18d095212ac1ae8d6514260a746a78d6514260d7453e8dc106c6031c53a83e707520f044f980ab0cd618f20b9c2a7052605cc14e8a131402289c13781450afe36940c680431aca18840c48669039e05d44f08a7d099229d46be83730ba935f65298a79093229ea6b2c4a909560d745148d4f14f928a61ae8a2906c61a2e5298a748527161c2bf89c705263aa20b9ca01031a289c0a2826f02e619a434582b09ac3063414e81729ab7383452c494185e22502677c2e91169333625584af033e060206ac037095e12b404280d50051332e16382e0942f43cc6e349e193c23f4250ac4ab095e068c0c04a0f941e285c2648a1485eb16dc2a582f51c753326035806d056d31ce25484ad1edd2a1625484ad1ea928fe51f8aac94530d9c1b68a7893df12ac2578f4493cb29d42598a28881b27ac4f7840d13c928fe51f84c9150931be0d58fee971b17c430b4a4d955a29fc2598a3093f727ec52649c3895212bc4e14b0993ce29841cb8a64865b0cb45054ad982ce0a0c0ff4ab9864a10d2529c4ab095a113c1ac4a1f943e12cc51c49ff84b209ca4fdc9fb081a291a4f8ca3114a6074c4f849e1895212ac4b9c06712e5273e29f8f0a939b158452949c98c2e17424e3c4a9095e07944e1c1a502cd036e06d89fe92e70194279496d86fa366a4a9cb8d17da074c56c493b9902126c646492f9912128464049238a123f02405c53709d63b1a404c49f093a31ea402c23b04821f0235fc70f0d7e1c5a3ffcb05076a31c23fdcc8318e60ebc58447f98ff224bc40547f99246202402a805912521ffc235848f1c6e1fe4029804d0096011c02c85c7100a0fa426d83db048a230463783430ff5248e026804912460fdc22c4923925e202c22d87ff0b62123c3fc848512761fec1c4892292773e6c657492f80a601340238059107a230440289270ff60f9c1ec89290ffe12341a18c6e92530fdc4de492787124532491c053009a011c02c87f9090a248c1f483c8924714f43009117100924561c28e5a907b154c81a482b86e60df41e243ff9fa633641ff4821807233ba40cc3731042113c01283548f2f2ae456181a102f917960d98d8e8b5716cc1788dc48253245446185ab025224342f2848f13b517962f28797024e249a3cbc48f105220ac66545e585b60b64493848f024e20a4415893b12e635ec834895b132a153c11d8cdc82530fdc094883d107627844978127125241da094c5e5071234a449683891a5232ac094879502561e5c6a283f70b3625b42c545e58bca1244093907707ee205c4e688191251179624889228b57230c48a85e50b56254a4dec049009a1162495c8250b2224aa4b6cfeb009a25b2495c80f1ac220ca2d5c3f7125e12444918cab0b56333449545ab925e12444918cbf08fe24641fb85ab0e2632841788d5892db098c6648fea92a724542f2892f124f123c493493587ee413a2f2c915121a230c09385e502823ce42478829195624d22f2c8c305fa1794093890512a61c9430c8127092226f440c88171af625b24a9c48f0922270c6af895b1956254a4e1c9951956262a4b6c12712d926f6093902f197611fc1f88e6492db376424784911d4625b44e389cf13730fc465d496d9956429c4e485a9138517960938d5b137211dc23f896d0bca124440c496d9ab624d624888168bcb332c6be82e71ab21c9430c85e50bce164c297893505ae25b24dccd5b07ee0fc44de8d65137216444e18493139d35964158493103126f64148493102d26e61fb8d5b0a8e16bc79a82e71aca14bc4dc84931379356e2478d5a9ccb17942f38e650b2214c416989389ab7049c65d83f1205e11fc65588291056273c79a859105ce356c2f242fb85c20802152c5af02e2357c17d87290e4e1ba434382a52109404683f8c0e93431c744d04915922a404442b51518b3a13ac7fd50118602230a7fbc461091524a66658d7b0be6413a48acff710ad16ae71e8e591252) (q (ReplayFast.packedGroup 6 0xdc01c803b00be0adc3f985b305521a04588840716e91ea60e7845713d617fc02d8037007200ec02f824104a62dcc5b68b69161e103c5c68b708f4f073c386805b00be094c3ef82410f9e1f7c22b805b0076018419483e907b62f42386c45713d600e401d870d0fae1a2c2ce84c30f1a1f843ef84df0f3a16442a08f2a8e1b27ac01a80390e1a1ea43d3882f037a150449588310a7207f411c8cdd0fdd24ae4f58a291db11ea622b859913d600e401d868b0b3a130c275878d144e1e8c3d487ad090e37542f0470d93d61c343b3868b106e3f3c3fa482793d600e401d868b0b3a130c41b84df10451c3601c803b19721c6c37486dd104e167438684c4904f27ac4178fcf0fdd1c362ef81cf08ae27ac01c803b0a761c342ce84c3090e137c411880e8e1b143c28485df039e115c20089eb00b600e401d805f04a614ec2ce84c309d6137c411892b10660b9c6e5870c904715046a4478d807200ec4f244578f1a209c4118a1508ad208e2cf803b006e246c4f580390fde27843f68fc309be1f9c3f98a130a82442439486dd1e15115e413859f0f1a208c5138837105e27ac2d9859f007600dc01c84a91f8613ac41982f10a8e115c84c859310061f7c12e83f1130610d2411c59f007200ec5198823106239143d648238b3e27ac01b803b0a463f9439286191046179a519c9eb14663f9429389eb0a821ca439286dd0c321bec120849f0acd28ce29385410b6600e401d88311f860bc47304a27807200ec41784c50a6e1eaa314c0410c51209e3c689eb007200ec3f5881f0b3a209426184c509be14dc3d285411a9234ec7f2478d9466209c3c649f3807600dc2cf89f2904f167c4138a150eed209e01b803b1c7a208e23f89f2902b163c6da478d93d61fac411878d1029208e3f58a330e4e1c9433f8691104e1e9451c88230ff9209e513910d104d289e6e38a2702aa095c2cb8ea4947327346ec8826904727ac01a80391b8e1e940de88250a8214848a588270cd214e416e81fd0fa6207611c8cdc902b44ac4f5478d8922123c40a881d0f1a0e241fb8cab024e390c3fe882305ee3562519ca33007600dc48d8713194227ac51c87ed22121fca51cc71319aa32844f585b314720bdc7ec4a3993d616cc3898ca105e2181469a812894671c4c65089eb0fd616cc41282f11a69289e3e987fd144e374a514c71319423f943f74a278fa60b643fe4a23900627343d54a21a12632aa50fc3f1086928761ed8f22942b00dc01d85a507e2122421b4a138a3e14a42919055105d283601b803b0b4244fc500c589086d27ce1f884368c6f06541b3863693d727ac3be46d38a461b4a4f5d0530e6127962ce8e4493c70b646e946d3891a1b4a400c8010d16201a4f0c7ef0d161fd24e6c2db0cd1236616b8dd28e8701cc04b80a48dfb0d5c22c468d865232c22f0c5230bc11a2e2d190e68cd306f429c8f6c86df0c5c0288e110d6610047628344866b0dbc19a4665823e09947f146619a1639b40be463b883a10ac2c5458d8b3e166c2c688b90b02448a2c6c58d118e12442a6859b0b3e167446288bb117e44a43898ca10c0216ee2d988a28b1b230c2cd859f0b3a231445d88bf0b1a22e46a088b68b1b167c45d859d117e166c46291290e321b0c24185a1111e0b842c085591a2a16fc2dd85bd071211f47b1858d1fae2fd41378b2a8b1b167c45d859b118a120c2ce88bf0b42163427088c11c72136445e829908ba407c2598b7c8af316dc76844159fca228a1fdc3fb18c20ebc62d43fb876a0ec462c4391803203ba1b4c00d1f890ac600283250966287c511829d14190a6e002832513ca132450f40d586fe0352106c3170689055e0c38199033606541068a40800b00146398156851b0d84313422386c6189a106c5190952142c2578a2115b23d1a0bac0bf0cd105ce311862f1ecd055e0028a851405051647388eb06862362082c28d192103fe28885170795036e2bf85d481ab12a42558d4e81970fb420a40ab955a273454d40978c76024a027c37314a5001628b858508ea29ec0028a01194a29cc24c8a788017011c06a40078b0a161c2bf8a73209d0016002829b14b2039c0cb8193148e0a4c5134005809e001450980cd001627ac04b800701d1025e14d8a59095212bc134826f144e29840f8816a8017001450980cd0082013c53b829b14b2039c01789e3095212bc00380e904d209bc5138293053232440b58a47147229f46e081cf001a0a742b08ceb132e025c4cd8391041a081c2bc4007819a010453b829b14b200bc25584ad0c861924327862706ba37041b08a7506b210ec07f829d142a28e2002c04f14ee0a6c52c80e7005e012405581450d1a192400289f3007e188c3308007144e09bc54480e9143a032c005815701b627ac0e98a4702e60ac206dc4af095a00d48a04007809e29dc01780ab053600144f9803f0c4618bc0a286490092039c2888519095212bc25680390526291c06d826901d2032c00380cf0052287403f89eb0126073c68f8cfb14fa28e411885610416222206dc29b01ce0a4c523803f005e12a42578299192205ac51c8a7d039e28ca002c04f14ee051432480ab009200bc25484af000a289c01c80db143a033c0748269053232440b58a61147229f40e781f102ea27ac3178f72800b05143248105148e013c53b80ab00920a6c52c802f04de) (ReplayFast.packedGroup 6 0x1016001805d00b6017c0308f59080e0b741fd84b5080a1a2c17584fe8a07000c402823f0f3513fe001873d0ece1d1c3b68ddb0ee512d6001801300be12c60be8b2488af17dc29c82de881306dc8a24407880e166c1fd86150d16017c03084f31bbd101e1fd86151c65101600181b7036a1e6a1fdc0110ef909ae1fd8afb15fa0eb457c401188ae1a2c3b3840504d606dc179854f0c061bd468c87730a42004482b426b880a1dcc11f82f30006016c02f825108ae153c13585ff007200ec20489e3080e20043d083070fca2dac5e48d5f09663cba204c4050ee608fc001805b00be094422b854f007212c46a584090e8112c625884050ee608fc2a7879d19ba1e7a258c7730a4e10140d9823f0006016c02f82510a9e176c01a8039007612c45b48abb177a290c25a815509663f841c987ce896b115c3b9868b04d61f5c7e789e08963115c34587410ece1dcc202823f05e6000c02d805f04a2115c01c803b0ce214b40aa90b10cde17c46508b71092e331222bc26b0eed112e01c803b20aa130c28f8fde881333743f24405880a000c13587c30f821504203879b08960b64204444b800609ac3e18405080e1e6c3e085410b4200dc01c8cc708131ec484c87b2880f000c02d805f05ba094480a440580061f04001826b0f86101450a87b8880b000c3d7826b0f861a2c3de805b006e00e401d805f04a210143cd815504822dcc5b68b69161e17c42078b70880b000c02d805f04a209ac3e18541006a00e429c8d4b03fa1ecc0d88d190f6109ae22582f3080e10143b9840911b2097489f82a708ae16443f5826b0f49115e3b985411c521a7c3cf44098e9e101420484870eb510263a784090b261dcc71f874688971dcc00187b5080a1ee4709871319423f943d84407880a1dcc001844b0f6a1ee43d98e130e263284203444b880a1dcc22587fd0d1e1f942c8913688971dcc2918274881310143b987c90fa61644850427585f209d2203cf330f6110163b989f308fe101c8848003006e00ec48d8404880f148c74544058f76357c3f64275836e1c82136c1710b55032e693909c80230f6c3f3400388ae27ac2ed803b0006004472388d904da375c06587f5106e20c440385b31fca12942ca825b0e521c9438086b70d220fb4416803b1c8e20c42908e53023232ac40d80d9102211fc82240cb8006004446c85a108ae27ac2c88a130196200c7e587f2819727ac22b911d0e263284065426d8022000c16e866880231ce4001845713d600442ca859113c209b440089e304ba20dc89f82a704d509b64f589e105e242647ed85410dea209c4174011800627ac008825d1bae004413687390022000c12e874713d642643a5426d800627ac2a0826d04ba200a136c9eb0a9a150412a845721ca09d4136882884eb27ac2a38541106509b62c488170712424c23e401193d61ce400880030b421d1c17884570eee278c3a5909904b6151c872876d214e1d8a135c2f10482328c7f240119c621c4c135826d00221f9483487868023000c66a85a113d6017400882ed0d42339408c854d126a1e1c3f48109016a04e2136c00308ae27ac12a825d0fca0bb474d426b9c621c4c65089eb0b660bc481d909f0252181211bc50b0a32145c2458c1680071a0439c80030d021c3402e805f056e1dcc11b87290e4e1c9436f867f0d0e1d1c34884570b2a27ac008801305e209ac3f0859b139a1f34133825b057a439408c89350fa909ae4f585b30a42115c2ca84a50bb6081401c803b04ae0aa42d5910504ea101c5ba8159096908de4f580cb9fca1d1a001c26b08fe115c386859513d6017402d805f00c214a471e871b0e261ba436e8ca1080a06f420485411fca1f2406587f1000616bc2f08d8309c20b9c3c390c3099608dc1d687e881971f9c71e87190d86115c2ca84a513d6176c1948db32272350426f87e91cee1fb42d883ed019609b4381440993d61fcc2d982f11fb604a473344058e1a1a04135847f1c7a1c4c65089eb0f563f943cf426b84d610143b9845704d6384c3898ca1006e00ec3868329090e2ccc6d989eb00ba017c7f282b70f9209bc603440593d61f3c4078ed90e2632847f287e6880715042b2426b80ba016c02f80611eb609ac3868403106e1fd42ab845713d616cc1788d350e521c9c36f86870b5605bc26c91031021100e22b80370076100c202853921f6171c2e487ef0811101620186810f561a0422b870d0b2a12944f585db00ba00dc01d805f056e1e7c2d982f104ae0aa469a90730e4e171c38184051835100e2cd826b0aae12ac340870d08ae100402e805b0022004c01d805f00c2135c15b85d508d6112c73b858b07ce099c15c89cd14461e7c3d182a906520f6c601426b8e1a12c402f806109e61db402e805b00be01847ad87a713d616bc22b870d0b2a00dc1358837100e148427082ed04b213fc28186a9096a101c2018b3e84d727ac2a385af0d02115c3868595094a017401a803900be0adc13584e10f561fcc0de8539103a07f2135c45713d6176c01b803900761ea459f8b15166a2c9c20182a904d61c0c3f282ed0a051ea622b803b0f521fbe15487468f5330642078c088f4f1a04386845700ba00dc01d805f05720adc3d489cd14461e9c3cf47a9806e00ec41b87f50f4f13841548c19200e3022340c7a70e1a05543d484570b2a12944f585db00ba))) (q (ReplayFast.packedGroup 6 0x180e0018c968bd3000c6ae43f580060fd22f0c003192900a6001802880df000c0374289851204b22b7cac703a62dfa296c585216a0012295c54d0b6212343008cc11b75147e001837d1a35140e297910e851b011414644ff822a3b8a279c5891fd512c62959042889716847f343fb8a420fea073c0e70009105e01f8f9886ff0dfc678438b8a52452a197c483226508a61978228841b0d7c106402b871600aa209c5a11c950a462d08290880f14dc72e43fb8a7e3272073c0e711d10fce2ec903887cf143483e41d58a4e07521f1c2ef1bb50ee61788fda865f16041f942958a4a40b2074c0cd01d109ce1cb8f6680130334221800913f109c616d86da84d7166c2fe424d859604b2109d11d1a4e4422107c1151dc9082e2d08294840f01e457941c9822a18ec7714173805a05ca004c63f0d5e029c0048344835b0c5c1af832e82ff00b4310417b87de36da0acc0b50aba0bf470540b3800615741a984dd21c635440bd8d5d07f2040c22c408f89224232030c5430dba1b041ea8e2c80bf0214391405d890a243a02dc0030b12160c1ff847504be098c28682df0bf900ee1898c008073000c2c489bd213600a201bc1311c0d00d60188e8280570724059808e802b105c2b784128027000c0378439035a1742008c003018e0a1c21c85d0801f142428a82008007004400785a1000600e401d80150f661ec400987bd0986391c015879b0f82371c27586950f7e1b7429f844a8027004400180150f661ec412d80370026016c01a803900be14a42c782510f82452470f903b0e2604643cd8cd51b1206c40fe850d19521eec23e83eb09ed00de0088003002a1ecc17487b0802b004c007803b006e005411f802b0fe6391c7e6882e802b0bac00981b7001e168450980150bce37642f1847f0ae21644868869519aa1b7434e8315054e2834412881f0a8a112a01bc0110e95005600787130e3e335430e82bb062a0954153913e8023004400a877c8057000c40285030f5500563989063001d004e1fd8776801f0fec00788110006003c02e802b0f6a203c4068ed90a461c6c36e9120801f0174001800f0f6e205c2a283fb103614bc0158ed9047e1c6c36e8f04801f00dc00187c10a8600ac1fd87c30b260f540078f8f0f35003e0ac800f000600dc3e083d50a860fec3e1852f0056004c02f80150e361b742b184df096100562978ed6801f000c01b87c107aa150c1fd87c30a5e00ac2c9805b00c201741f1800f017600d400980150076017c0bf83570f7e09ac103820f076a2b445d3839b0415083e00180370f820f542a183fb0f8614bc015859300b6018402e83e3001e02ec1398ae7041717a42648f22840f0fec00187c30a5e164c01a803915962e141cd85e90e361b743c6856309661ef201bc20707a6016c001805f041e0934030805d07c6003c05d802b006a00dc11e821303a6082c55740378a6606cc02d800300be083c1268551070a018402e83e300560fec01b803914962c645b78a4904e21bbc59186f70e36159c2f18836840f083c1fd87ab040e1eb2105c003006e00d4009803915662adc55e826f04161e5a107c20f0ee5084e1fd88370a5e00ac2c985d90aa2016c030805d07c605640078003017600d401c803b14562e0c5718ab707361e546d8871b0e2640e4847821310060c045c0420f80b6018402e83e302b2003c00180bb07f6004c01c805f07aa081c1dc8a2b145a2b8c3cc820f170233fc5b3825104162dba107c525041e084c6ba86ed0de90ee61dc800300b600dc02f8251047e2c621dcc02b0006016c02f826f0772094411f8bb287730ee41fd800300b6017c128823f0f1a2f8441885c909662f7a1dcc00300b600ec02f8251047e2f42103c525005617642c982070bc509ce01a803b15f60e6c557420787aa14942a8838500b6018402e83e302b2003c00180bb0026017c38d87130d821b742b3856309be09cc1dc89f5067a1bb482f820702fe2b9a139c3d50a4a000c009805f0412082c376817d1475093e2c9909c80bb01740acc01110760fec41f80030f8e00ac76c871b0dba148c82b801110760f6c409405d8006056402e878282b3093c11f83e680bb0f9c12783fb0006017411f87c280bb017c001801302fa0f9c12785590056017402d80610b26148c202861305ce0adc2038257047e1ecc4028ed9055243c438c87130dee19fc66a82731b1214043da83e907b6158c0ac8b9a880b0c047cb43e7880a0fec41b80030f82093c01588050f561e3441785291f660f9a127c02b07f6000c02e805b00be094412787c3106e13cc15b87f505520bbc5d883011f92201a279c24f07f61e62127c02b049e148c76c871f0c3a101418a82a90f0e101e2ac80031ace1ec47d987e4880b0b9c6cc424f8056000c3e0824f1f8e0f9e4018f310f29093e01582a90fe500ae00187af0f0a00443f183e70f920bbc02f801302fa15643ef823f07f61f840158f310f9a093c20487d71e7a1f721f3c7df00061ebc11f805b00be09441fd87e10a4600dc01d80610fa20f9c1ec90570dee186488e87d312361f542468bdc87f7000c02d805f04a2000c203880507f610145e34407880a00d401c81f90f56101401a803903f2000c3cd83fb047e2f1a1fdc61507f510161fd84070c2a1012203c40705b21d2a202c3fb1c661014345805f00c213ca25ac2e9212d) (q (ReplayFast.packedGroup 6 0x39dc2ea88a708b612441ec87d6837f1b640b183e7115a22c422388031a6a1ca439586dd0c3606fa1f3c80300b6054413e844702c614e41f388ff0af61c9425d88d28af71dd42d98d910afa3564247849110ae222448288f70166238225dc6d909763c7c47643e7888e160c02d8163067211fc2c3858904f2097c1308f330e521cac36f86dd0c3606fc3b588cf0a4a3c341ed84df20ae1754442845b215a23742f490a8837f160c0a88447067211fc0af85390b0e162413c825f04c20f9c3a8857b09be13842ea88d108b642b4464863b0aaa06fc26c457b8ea2148425b900121ba307430f88c887cf111c0a8827d0a72097c13084bb1e3e14843af8f0d07b60f9c270905711d61a8c4404447888e22d42bd86798c2a39ca30fc68b215115ee22388b102a2016c401825510c206d42bd44478b0e162413c827d02a2016c223861f0c2a339c3e8461f921a0a9443a444784fa054412f8261067239cc0b1847f0c2a24343c089030a42235c3d0848907ce23c425d83290dc21aa435c86f9052a415c47290a911190a960da8dc70c3e075202dc25d0cf22314451880304be16242c382550b06016c30a88c7118616cc40087290e4e1b7434382a5088e137c2ea82a704f20a84697816f117e148427088c109b2155c2aa887b224222e2223c58904ba097c40188a310021ca436e8f0d116d0a962c4825d04be200c4518679118a016c30a88c710021cac30d87290dba230c22d82a5117622dc29283db09021f9c82b84a3109222f4402887a854b016c2c4825d04be200c4518679118a185446388010e521b74461854121ea218c29382410ace0f646f888b880b7097433c88c51ce6228c3a6880304be16242c188b70fde231c40087270e561b2430d884900b638dc23f88bb088e22f415288b9092232bc62b845b0dd90a9612e874d0d3a228c12f858904aa424c39088c1054a21ea223c8a3118e16cc24784471b76315c19e88b922160c1a33cc58904ba097c40188a30cf2231c40087250c3209844088ef7118520062d9857d0dae21ec2478849100a22f233cc25f04c209742c4880f0cf222e44088801060621ec461852307b2415c37b86b50c321bec71e8863117e391c1928fa9116d1fbe03888c28cf30974461858904ba098412f88110ab2228c40187ef10c61bec38d867b109237f443d86790de223023f7c55904ba1d3434587ef0b1e164445f88bb1c8e1fc419881c30d011fbe2c4825d04c2097c40788110e9a1a2c45187ef10f60c0c42448118e9a11fc38047ef847e151429185591a7e427426f871b09aa19ec37486dd117e1fbc82b88c107a2358c73f480f9ada21ec12e8d991172228c401825f02a623040c28171118608fc1ec8b931dba2e8a402d053118e1d3424888b90e4232ea401c25d100a228c40182ef05e221ec82988c6900b200c4029053101b0ba41758878900b0ba4402480786ee0fa2277c5830ba213bc278806e900b0bb445a480390020ba4423480184ba21223fed14300511fd608c902e873b149436e86b7073a434c2b147f3837a1fc625485370a391fbe29f85b709c2158c79284ca8d4f168483846a38aae39aa001c04700050c761bc85c51e3a162c213831c868f0c5c35186a71dd60d1a3f6c14902c91fae0cd802f1dc11fa60178eca8e7b396c2b0873c8fcf1174884848f19a11f960a681808fc7229446b82f7116d1ee66f787b906b11ea624487a91a251f862d985af0b62264a3efc0bf00dd068e02581a300dd1f7651089048faf334466247d5829605aa32fc65f19051f4e1ed83d311c11f4612f8d1f1b251f3e259886c8f9b39ec3e4c3db07b2267a3e3c49119051f0e5af8b630ac22d923e0c49b093231ea1bac3750b9d1efe2d982a08f7b066c57447bb884241723dcc025004e099a3dbc06d00d211aa3d9c7b309662cba3dac97d02e2251a3d9cb3104de2ffa3d8c593166d1ebe0a7851c8f5b419c7f247ab993e1ea62868cb68f4f096415d47a5871a1c8a217c48507710b3e2c5842f064a001208fc265023e0b3a3d1c99d07b626223d0c90d07b6235a2b4c52507b615a23cfc17d0342068c2e844fb8a8206d412082ed19ca1dcc75986f520190ee617885b304b60ee427a84fa8f3b166412c90e48f3706d4756479980d639320d7c1a9035e082a3cbc525139d1e562998d308197032c884478d85da34cc65a8dfa866f0a0c0b2431d863a0cda0dfc1bd037d0eae2a183d907551e1e254859d0b151e1629b8ec68f0700bc310477d82763a8409c477789d616742e843c186e20f047d64773836a150412090751fd11db62b891488ecf0674755476399863e121d5c4a320b6158a10bc3a7036e17642918545047e179c38d87130cf61b743758cd51f46085c82b9001057e0eac0c790308eb7148c74591088e9f04644dc474b87aa140a3a3c2eb1b7919be672866f03a91d061788608874300b401983850a4a0f541d0473d8e2e351c6a1473999d23b1a079c0d701e5070629b81c105ae0b4c0b190088007000c4b6473180064142391c00320991b9600186e487ff000c1ff472180063b9a386c00319b11c060018fd48ddf000c63346ed800641ba0adc00302b50d4600183508d5f000c79c469d80063532347c0031e6d1a2e0018faa8d03000c7d84439800610e2143c003050d19c60018df28cd3000c6bd463b80063a121fcc00307f1) (ReplayFast.packedGroup 6 0x2f623485cb08ce171c2cf81610ab210dc20d85fb1eba236419a80bd19f237bc7b4819f05321f7c80c48d9a22a091480b81a50fbd17ee0fc89eb0b060cd405e8cf91bde0a647b445838ab2236220dc5c7219a106c65e443782c2167c2c185590c26185423385c7086e17ea46cca99222910de26a90cd05c2106c407442987b6212a0b0c1610b8e10dc2ba84a9084e106c26a83df0b9610a4325c9cd0c6d10a625486150b3e0b8440782c91ad505862e3843709aa15d4214878511b227341ef816108ce11a43ef8e210952167c33e896a886f10dc2e58a0d1ee2167c21b89f9141a192c76a8d76941b11a44fc84470a2e35da3eac7d517ba2c645758bd700122d1a0adc0d702b614723ecc19f0fc910de233859f086e27e420e87d908ee11d4046850d22491f663ec864b139a29923abc3d90ead28062858519040127e6233859f0bf70fc47e985fa93eb0a3c49a8844886f11a40f681db086e111c28b8511182d111e2238d02886f076c0f684670b3e160c4f9860b0a3a0fc421b49f38c26144c6bb435586aa2fd20ffc50b0a3207fa325c11501ae192c0e449eb8a1a39524f2c509210d278e180813e93c307dc80549cf9c3605fa4e6c7d307b223221adc37306b526ee0ef8e48933f044433e4993822a37e2044c60b02720c0c05d81c3011110de77c843682ff2c9482f817f19f92626189831117f5260e7c0813e92fb0c4c1878bcc83eb156c11841e183ea07824b6c50d1c8125ae5948c2718622d346178af5128f0d8c0044937847e253a259cb7b186212cc61143f580520fd4191483f847e2eea104c83f17e107460e882090e8524d65f88b2904de2dea495c1111f01248658c8bb304de2dba488c5230a4e24da475cea9034a0794712858a91d30794125482f805e00cc0168ab08ccf3e2c333882e91b30c9400281e5034a3894213483f861e307a2b2c83b0f92253c12c8545036e159487982c090770f644b5483786b24452419cb2515ca33b2412c24506e620b235cc8250326066c5c545838afe14b205ec583140102e62568dc880fb02f403e86b90171209e02088268c6f18dc5f84831847e2442416c559079609141c3835890530104414480f858a162a054c073005a18940548631047a024a3eac82d101d05ae3ea816b105f12bc2c5482d86ca0dac5e9463786262efa1aac31317890c7e5a58b211826300c5bb8637158505fe18f8354815305fc31c80a8905301140218b44904f010c01f8ade904b2de40ca8c18903f3aa40d290811f15206e025819f00dd1f0624d84a117c9197e3e0865e902f253c3e683db07b226dc69189ba81db00bc0764813819e081c819462996322f7c5e88bb30c522d1a3efc0470fbd20465af8ac104e62f52407cbdf06ce2f42314c19b0c5120166cc861690032004642836318e120061b5836118e91fbe0d281ab051d1f462d082b30ba917a62f48cda8f9f0f6c1ec89208f432ecc1878bca8ebf0c0c09f4737808e02f4037437b98aa127c625431986f60c6419a84eb06ad0d4612f82610d020d4419147119bb2163c74f466186263052056c0ad06061982370c7e519d20a5a36cc0c900dd1b260e987ce812f025c7c243219c420d5419084368d73414c05d46a99f0e0422111c045044518a61b386288cdf08ac31a46339d923d441be84348c3f17542348461021115d629b856f8b3a12fa0c4c041005e18a431084010c9e062423544cb8e123a1c76644bb86ca3b3a223c27f0391025631086250c7218c47c283d301290a062d082810b15062e22384bb0332062c5cf44bb888e2e3c0c78bb6888f06340cd8197172d10460cd9046839b0734014439f81220e7a1f3c07110ad0ec6319809287332bc46088c0b18060e64590419196a62c345a88ab516862d5c1cd819087330d7c004c3b500110e5e1d8839715ae0e545644397872e0e6463243b198c62b4c1cd8c80875f2bbc1d78bda875b1fec1d883ad16010a8e2b78bc6802b005415190f511d90dbe2ac912c8547016c00a8e7311620ce423f88030c2a24342bd87290e561b0430d82a311c2153424888d3195e14ac656845b037e23da151c05b002a39cc4588615121a16cc3ba825f04c209542f490a91d5e22220dfc33d1ddd00560df818700b6200c13482550b0622c4438885711a6371c29986950d261b7c35b86e90d861a1c71b88ed217a0dbc26f85d11a5e173c15388ff08b6165419480150822449c75d857505450dbe47690bd11a622c469c88ff0a6a13147fe83251f122414870871511c2442c44441bf80b6200c30a88b110e20dbc486418780b6200c22381bf030e22c4438836f9b8e1a64396857a830f06fc223815100b60f9c25d87270d0e1ca436e86e90dbe111c2a081bf0b0e162413c827d02a2016c401825f04aa160c2d990c10c3e347c67d81670baa01b40348187054a1cdc43685210996219c7b4836f10dd132e2a083a907b23bb42b384b986262fc21b7c4e10996430c78684b907ba0dba30fc4bb088e1ca40df827d00b6162436d847f0a82187c43283db073a14141c28711217e219a30fc151054912ee0df844702a2016c79983e78a8221840da866e837f111c40183e70e9222c40df8725198a44246ac8491115622bc34e9093114d06fe1f388b102c622b4290858310060544223833908fe161c2c482790db206fc2b585af0b6212dc45788ab09be))))) (q (q (q (ReplayFast.packedGroup 6 0x35c41818c051f0605d41ef863682eb05d44b54161849618da0adc0ed07be172c2e3859f00be03cc7878419084211f428685171bee267c4e6863704960c0c11289f50316369a079c0ed07be172c0e140ed8c2a172c2e3859f00be0b8c1728d7104ba092c07682c70602042c0798419209d03ce1ef84010a5a27342138629047e0caa076c61500be0b94171825d0c2614446ee408994ae211203ec68119f1017e076808900be172c2de8a110f6e3ae40be8161022a3b0c0bf860b030201f40c8819d03ba07bc3e78a6502b603ca0c0c1150dca16f41e282450a1a145c0418387154203cc06b89af005105fe30a848b1d86365a0b0c05f142203b4760805f011203b42e58a111d7206040bf8a110c16198c0b0417f80be022407685cb14223ae42e385bd0302182c0bf85750f6e01f40c8819d03ce0a3c3e789350966244a0cec7cf0c6d064609c9053133e34747b841818f6e28443098d990ab63474104894f1d823a3441f87cc82ff41740568ebc82fb016402a846a81db017c5088eb900be022430a85cb0b8e284424587b702fa184c7e9818107123d2c0bf8479222604cc0764181939a18dc1289053017905fe1229115154227aa0bec55b04a22792044c089001a017c28882368297045476140ed8aa6417c59281531f063e4c1e540ad86f23ffa044c05f14220224760805f0296414c044855b0c2616f40718d7109fe1edc2e380ad0aea03b40be81ed211505f602f86150b9625b4245817d1995052e02f8a1101123ae40a585591b323b4c7a5414b80be022427f86150b7a172c2e3814b0c1602b42ba8a110f6e09442458ccb01da25b40bec20b0b1211d2076c9bb08e603b20a5c05f14220224495861520ca02f209dc02703010226044813b0ab6182c2ac8a4f00be04f430a80bc8277017c50889e10113052c044860b00be156430a813b017b213442788510da62162044c05f14223ae402f87b70c2a172c50884ff0112122c05e81ed03b609446b882fb1ad2082a05ec48b12da11e2044c613017a07cc0ef81e513760e2402f8a1109fe185424585bd133e172c2e38089139e27346f4835b03221f54189839882bf07b4687414b82221aa2076c6a70ccd02f602f85c7015b0de482e83330f0a0c6c4dd405f80be03b403f80ad0b8e02f421085750c2a172c2118425083218cc50386631d8201940618471160e162c071814b0c160b2c4cf8f4b025a414c0f086cf051e20cc1ad87e51052205c31b414b82a6184c6cc835b1f72052c1fa40ed817a017c21184190842171c2ba80ad140e11f4827850d0a36020c34e8a37013a019433340ad88d202f421184250832017c0f881e303ee02b403f86150b96281c3318837101e11c410586811f02161c602851d0c1604fa056c0bd00be108c20c8615140e20dc34e904e80bf02f420c842300be33b470d85c708d22c940a680ad1036067c124817c815b03b405e84190846017c67685c7164a053421085750c2a11a412a8553107a386c23f81f9059a06740378635015a054c34e82e70232216402d8e1d0b1e214a076c0bd0832108c02f8ced0b8e2c940a6883d1c3612ac07681ed03b6067c0bf863b20463c9a076c0bd0846017c255846908321aa467685c7164a053482f84210aea18542e58255107a386c212847f080243bc41b82d70d4e25b40a9869d05ce046407683df069e1c3442c85e70e26335415e805a81db054c5928553107a03b4182817904561b62076c11905ce05bc1818133079603b418f83130c5103b64a787c90a8a0af434a867b1a21017e05e8423084a017c0af85c70b9633e4130861f01da0a3c149846908ce1fbc3ef8f5d105a062c23881d90c16070e4e68208831733e434e81390e69057e05e842300be247c20c84210b8e03b440f800f0c26267c80b858b0c2a11a423390cd084a3d7423e81750596038c416835b02be0c0c12482470511057e41787d9104e205c4b540ed817a108c02f81ff13ca184c4cf81f90832162c4f585cb0842171c8668425080211f416580e306b209a40af86e10316070c099882706aa139c14c80ec838704b418281c3010a07d21acc2cb1ef9017e05e805f03ca07b40ed85c70f0a17c423485cb0472109420c842308fe43bc41b880f041609542c386a906b2144c29e855b0c16156423e90ed023221642f3871b0e261b7466a85670f92420c4a74359884a172c10585870a3a11c41c4869d008e04e43c587910f261e3c3c484e10d7d017e05e8421084a1064211840111b209a42e385cb08ce11a402f84ad0b0e106c1ac820b209e0f7c0af8f811b823d5c6d08a0501da272a02fc0bd0be2236420c89930c260b9c23484670842391c87785cb0b8e0b5c212847f0802377435486a704aa098412f896d08fa04644fc83d107be2a6402f83c1025a1d7c02d82bd0d2a1a6436e871f20ae179c44549f988fa27e47a5805f026604b24fcc47d02320b9c1ad832313f200a4386808510b2179c3898cd5057a1f3418f83130fa927e63fc82bd0d321c7c2f387789327142428a85110d4e07f246cc0bd0be21064211883785c2203e40785870a22413c1638612901f162c40782c91fe917ee2fd81c88dff12b428b88368bf709fc4c944e7962e0c4c58e4161a172027205ec0bd02c2119c76485590dfd02f60b080bd086f107465e441b895a12ac28b83590b050a6627384e311f9) (q (ReplayFast.packedGroup 6 0xc5c7758348806f10dc07282fb089e113403f80e108c200dc245859b017a0194760809d010632a201bc0ed005e05ac0e18bad033215846388ee10c62090418886611ee6312c01b87c28387126c64240e5886e01fc072846107ba3ae2072c0e5086e2f8424d82fa81cb10dc0e1843b00fe038407687090ca2191431780e508ca118423181dd1d820f76245806507ee166c05e41dd81da03340b580eb048609040ee818881cb10dc03f80e108c6119423980e4875b3ae4060813881cb03b40e1843b0e12195431f87c3075a05ac33180e517c22bbc1ec8b1281cb090c11f818901ca0f7458240e181c22b52239ccab07bd102e06880fd0ca218bc1208f7283bb026440083271f1207721d6c43b0f860eb40e180d101fa1944317840b1ee50eb60e180d101fa0f6c1d6446981a203f222bcae5045910de03f842b8be23fda213c25500b6200c15e4423847e102220ec9cd1006312a20dc72119550b3672882cc883314a438843878a4a13ea1b7c38706dd0cde0d38336882724a439843638a4a410218dc545203900461be801084cf1684376414b9176120c462407f997e0d8c2e685cb079202ac13385c508c2052c1fb8b89063601fc06c431b8b9a172c13b85c501560c6c734824c881f17141e7440b84822f821b1c14b07920d8c65f808886c70d8c0a585bd01b2027c1e5800d07eb0fdc03f40898f9e022203fc58b01c601fa1b1c3c908c2052c1fb8cbf04ce0f2c1b1847487970fdc7e9892908ea1c8c23b851708c6171c2de861701c639a441990e91a010c6e23d80ad03bd099e1fb82671b1a43ea133c0d90b3632fc1fb84630296171c39a84751fa6144c28b87230b16038c73484f304ce0c6c66b42cb848a0b2c1e5804d0d1506be0378681035d0f3e23290d48297052c2e683cf079217141fb80ab20ee093413b858a879f172c0a543c5827a04e4226844f02060f121e4ccbf07bd0f160248135051e0f3c288858a8297052c06c428f858a0a3c85d4181858a060485d43ad9b463d9a1ccce351f1211621b1c50d015a43ec0ef414b8296326c2868fd320ee0fdc49490fb0e460b821accf4906261d0c56243558076076e0ed8bce863f03047c8414b829604bc02385bd08c6171c09083f7197e326c7e986710e02162c22c83570a260c6e0a684d88597091407f8dcc82970b2c230814a859711847e9840b197e0f7c64d85170a26146c2868fd320ee0fdc09281210b7a118c2e389290b1612fc01487231efa053426c823119ae1164098908902b60f6c49b82ca83bb31a40ee8bd4860b2c842078c0285f7320c6478bec859720ec4db82cb0f662daa172cef3096d0b464be8bb506222ff2124cd351a76100a0fac0c903e9091e124824700dd0a3e2ae8fbd0bd205341184187851e061c67c42cd8c6a061412f829085970b2c17682f112f10b2e3d182e913490a965d7856685331484293886c8513122c1f8847c850b0eb43ff87fa849b115c17042378a46149446a422b86f238d43dd840b0b3a02e2112c36706c6317202fc05f00e107fe5fc8e9483ef273404441f58ed201ba0f9c379066a3be41e441ed9d8207c4722897283bf077c1cb832f119507ae28a850903fa264c7be41e78f920bac4a7407f80fe0b2409641e180ca0ada0efc9cd190107762b08c62833b06745f741db861e2ee2021c04317310766151884083872d6c5a4856116b106765cc84c917b506462cd8e7883170aa47e3418195ca099c0a7823082ff069c712417d885617ea0b5cac115b6158456940ed96362d042b08b3c81c3168414285d0817f07ac05040bd8b16174413b8dde8087010c4178ac117aa2ee45af818d097502de05f8012811319845f0405f8112017c08a81908113017c0c080bc80bf02dc1be81c30c2a05fc0708419084602dc1be80ed017a156402f85c70b96184c0b08089180a0e2420d858301c6444c419828f02a20762044c2cb0826162c3c3816b0111038605b837d0316070a05bc17f01da02f42ac805f01c21854508817d0b8e01ac2de8613016e3d2c0428e0904562c9437f902a816f35c405b40e182fe03b405e85590b3e119c3098ba90832067404281db01c209320edc58b19da1bfa05bc55908363d2c65980b71ff614ea05bc559104a32cc05b850d004220ac889858283b3212442082a5108d064676180ec82ff06440bf81cd86fa070e50883e8833b15647a54191817a060430a818b0832108c0bf837d017a03b402f88050b8e172c18183010266058423f811907d2106c488805301c6162c493812503220d3c3408832832309543dc828f02a2016c77f82c10d2a1a64339871f03aa179c439418b975202f20c0c425086d05fe05e80ed071215641e581330c2505f62358389105503b60768615091640bc05e40ed937202f602f80ed14221edc1298f910b96185405e817d02c2192a0bec0ed00be172c50887b704a63e444e6815a82eb2d7458c881315d502f60ba805f01da28443db82530c2a172c7c8864b05c60c0405e417580be03b430a85cb0c26145450887b704a63e4416882e30c95056e4c487a0823f137470c814d19d903ce0e5811f039903b61ef861508d2172c02f80ed083a10940798cf702b605844e68d77071a1c8c02b805304a618da0b0c2c705c5056e21289f281e703b420e842508ed03b61ef84690b96171c02f80ed02b603cc7c089cd02c2) (ReplayFast.packedGroup 6 0xbb405c40e1850a269a056c0830076022c12582dd0159022e230801301162494009808b125a1644041891d166e2462045c461011502e662b849b189500ee05c803b07ee41ec2de880e817300ec043c0870b363bec30a846300260fdc83c8e330172435c60286fc817318543078efb20f2166c7198b8907ee04c422c8357002a02e2043c46107ee24a404340a9827e0b1c09c409f85d64342037c2b300dd00ee04f85bd0c2e17c401d907717123fb41318265071e0e3439a80288077004c42b809f0c2e17c42e585c70b7a118c00983f7171232fc64d80d90792144c1c7838d12520ffc08c8681029a023426c80f9026224140ad82d10f9a00ec2db82e91ca61a4c34c86870e5a39f46ac8976813f004c054859b1712027c064c2c510ae24a4377409f8026215c49480a90b362e2412a83f70106118400980ad1ce61e94353869d0232049404f80c905da0af434c872d1ab224147fe905d06a103260948953126502b62cd801308b6093423f88c3113a234c17680ad023237ec34b86990c361cb46578d590fba2382056c8d3195611cc47087d30f8d02a6230801310ae022e1fb89292122049c043c2e10f4a021a041c013121901fe17682f3129100ee4ce8491131500de00f90948027004c03f803708c6022c25484ab1a9e271c01d85cb0be210ec05f8cbf095612b41ab89cd000a0c946e08033152e2a3c52d89ed1502066c1cd80828117004c2308517010f122c64d403b9536001419284a9095615fc2318465016e353c07f8a4d136d004e01d8cbf0116122401d8cbf006e1194231808b0be217cc05b85f5007601fc043824511d2092c0268353069a0b740098065066613147a740878aba0e2410f8f4a8077118401d808b006e021c30a8dbf078643ea043c08b08ca111c231803b006e01fc05f80850bde171c2e580a9039e0b6c0f28785067602b44e683f7125211d41238513010e03240728497189102b649480e08153022c2cd80a9015a09f45c440ad815201fc01d8465088e02142e5820b0b1200e413089bd0e0102a6045807f007602142f582de807700dc04585f10076364c0d585f307ee02f201dc463011617c42fa85f3006e2e2401d8dbf1c66183c474824b1a9e0b1416e822b098900ee04585f3171224a42e6803708ca118c2f885f500fe03b401d82d91ce61a741308c05049602a427983570aae3eda01dc03b0f9e02b201dc2c500760b7a076c08b0be62e2449483f7006e17c42fa807f01da39cc3d2824b009e1072076c92907ee00dc2e684df08ca118c04585f10be602dc03f823911d603b409e86ef02320b7c11582471c8a02b44db85210ac903b65c482c501c20b7a072c30f13220c1460740b7808e02da045c4610dce022a070c247060d022e230808a811b136437e408b811a022c24583ca811701fc045408d80fe00dc05f80e120a6185c04640e1806e1b340708617088e23a412585cb0916422430b860b0602057c170820b0b1226f43d240e1806e02fc03f808c81931ae46078b03159e2e1c63f8c5f167600fc1b3826f0fd102b660a830f1895023624581df015a326a045c48b010b24ec24f8497190501fe7ae8036809f0874113851c8087148c7d28ef68077091c185403780fe10ac03f8037007602ac1be80e11d920014019843b00862ab450c8a0b02ae0d9c0208ef50c41010e01b803b01560df42888517009e2a6201dc0370702380a01cc26304be0b7a01bc037070201fc23085c70b9a17040428039089a113c08180431d92022c09781311cd209145c4809f091639cc22b803b02b6079c5e7408b806e010c04280390206113402485c10b8e162c331813d195241e434e85130301010e04280390206113c03f844d009200dc2e085cd0b8e11942308381008604bc0988e690c1e11c42458125171217d4045803b0119022e0648245011601bc277822d09da3c4c2af87af0ff902360818a9903d60b7c4018bce8087021401c80370b9a171c02181350076010c01b85cd0b8e021401c813503b502260608eb88087021401c8103089e01fc7ba844d009200dc2e085cd0b8e11942308381027a03941ef80c9034601bc27881a91e260224021808c81cb3454147858a811b24840ba408b83460534813879e807300dc2e08461070201fc04580390916027c1cc83f708e217d40f181ed1f5e116201cc07f0116021401b85c108c20e04046848b07be0fdc090812508e22e242fa845907320efc3d78038811b01fc0458a73010a00dc2e085cd0b8e1194230838109160fdc0908127024a11c45c489290bea11641cc81f7219600e41a681af1042053c335408b810a00dc2e3843b075a32ac09c89cd0cc60392044c241047e0d62042c0370b82118403f808901520fd42458021011a0214045812b0bea14741e783f7125217342e38465070211642688f7906ae07d468a9023061620c40ed4089806e17342e3847319560222072cad316b22f842058b628153038c09682c91711020e022862300a21a943598082806f118c03f80371d920394227843701c210ec75c83df01820ea4076816b01522b045ed8bd503862bba0b5cadb18ea31a40e18b0a815320bc112819902d602a20e1c20d00e61904053416b89a6189400086210c7a1aac053820d15fd02a62698acd01522c02076cd15089a11843dd80ad0b3a1e1c2e88277081e0f14734822a8107))) (q (ReplayFast.packedGroup 6 0x116c0d1406985de397a005c463001500fe2ab8178807700fc04a40119e6615ea006c367068d002e1888374800f031c1be8438800b00340558f5d015603142c3801101aa0a444e181cf095212bc748800d00d2171c003804b01ce013401d8005006600f4311800b0c5e036c5398a690116026424f89ec81b7001401986230c5e036a06ac0110156031400680690b8e001c00580550721002e02580490b0e12a4149820b14ae1f2c3ed82b114d5001e05580c50b0e00440778291001a035408a81a50a3e142c003826b00d212ac2568d8100163b0c07f846108ce0d5c30b805f11ee2414470834314c503be00680ab1eba02ac008800d01aa045475480ef02aa00744f44007801a001c06a40e781ce066c0c78a3481cf29740c68a3c81b7001453289e704e6286a06ac0c5015600441498a570b0e082c2bf81e510890316008800d0b9629b2055c011001a01a42e58f7080d329b4008cae1001a001c006857f002201a401c80ab01aa03142e840ab8156003401c80c5971a15fc02f877503ca215a055c01114bd01a6055800d0afe00442e880390be211fc254806902a23294062805f0eea23fc48583511fad01a6008858704161444055800d0afe174401c85f1018a017c309806905c103162bf801101562e342e840ab801a171c54d849b1555004600684a9095612b42bf85cb022e17341418ca501560df44f78039145e444c01d80c5002201243b8876b141e0a6c0c48a08818b3eec2e682830b96146428581fd000a0c9425480f2815700342e682830b96145c25484ab095e12b401c9113018a23f447f8a3f01563fe40b48fbf136e2a6a062c0051b8628c2034c30110ad003600680db194a039c062806906fe280a034c58700d206a2062c0e7194a003406d80c503be3b0c034837f153d0316288800d01b6280c06a8ca501ce14642bf85d3018a142c08281fd0be2185c0b0861281cf003407380db0b0e33e46488a5709be14642858a0307a2035406281fb03c2001419284a90956226444d8895113a217c2ca89fb081a0a6429f81d305c9039e00680db0afe174c25484ab06d204b454f400d801a329467a8a0315263eec50080e70b9229b2073cc6f065a2912006c00d1406039c08185c906920cdc1a8c67114e10a0e00283250b0a12a42bf81a70506199a19bcaa7093a2a8a081c00d02050cb600284a913ce28943648a6a81cf3604006c50b0afe0d6400685f90b92039a006c00d03c2280c1a884af0afe17c419b85cf01aa0cb20aaca01000a0c942548b09144a233c448815510c9039e5338a6b01ce27f2196c005064a0cb44f88868835b188c35281ac835306a41488cf686d317c41acc1e109150d461b4848a8693016402983e88247293c7af40f3949a27c443640138026017a014c0f3024600a218cc91b063205ea061c0c3201503d62eb8f4d01e9021e04381c5083508f6615849904790cee01483f922310c462c08454861f13ac2b7426385da098a080c3d31856126461740f78c2a3664655813107ee3d3489140f581ee03d474781008617246c683817a860b045c23542fb87be30ca17cc3d90fcd078e09381e2847b1284617408385f2020c8684043847a010a168c5431a550b3e093902e85930bcc2be8d0d1b710b16253825702e20aa41778684857b0bbc2a58e5e8567049c334868e851f16c41768609027e1c92142c2ed0f3909f6879905684cb1c342f0417982f213b426c410f821e19f2131c2f3128109862ee82590b323382126c4df0add091e0b1880a846316442c789a8845b1be4800422b8552373a10bc2eb042d08962d284891c55087610e8d32843f0bf40a0421d85ce050609381410d5d01862928060827f0fb409f420d89be389a0fbc6170b9d07d62ce8f1083db20147bf413f8b3204fa0f5c2db229d079e34c871f1ded07962c281e4817b174415980bc827b260c09e41e58b0e19c482741e389121eaa0d5cbf306262f0a0d1c1a3092a06aa0cbc18d032e2e620f0c57f0b0a2ae400241df8afe161c2c282ce83bb33243cc81e107d106ae0d58be883b7031c7bd41c38b86162a0d7cc21178d025e0398096835712745f241a397d212645f1408d939a02320c0c5b10b6622aa0bac38907bd05ae2ae87f282bf0fc4219415b8fc218120abc50f0461040e554849d154903960728102829f0cd4883414d824e180a09fc2591e2904be1ed84810fcd04b64b98f7a81db202449740e181c203b2095c5310f3501be15a806e8207040c24c849b18ed039624b80e480d701ac1f04121819230d424c8c3a820731f42508c8681db322424c8c8c8193125c06440e1892e0382072c49d093e31e2070c49d1915032624e8c36816f126c24f8c50815b0bf4377408d8fa6234a045c00507360e544f6403b800a0d9c1af8a82807300e42c289bd007200ec043c5170ce232a2041c6991f3d00e601c80130106166c0648b88810700e4230801310ae122c83b4039810e00e203fc95713a23f344c74039807200ee00988568073118400988ed011602b42f8859b00761194231807f171224a41ff8247007101fe041808b015a17c42e3859b08c6004c03f83f7171232fc64d8fd312520ffc85e8513029a023418384d9174a113c6218f7718a502b601d846508c6022c2cd80b70026020c05683f7171224a4780824720520b7c01c87a507fe17d40278daf01c2) (q (ReplayFast.packedGroup 6 0xde41c0837317c22f545f78bdb0066104431e82c8803f2ee4020800900f20cdc5f381e1163600bc3318ec915de2f8400f8e9d1d1208d432a82af07ae189a00fc02f00ca100415482ad2066081c324400980ca100419b8be700062b0400481151cc62d2400f8bb9005a02ec235402d866e2f9c1ae83810f7a2fba00fc003066e2f9c0048e6316922b0408e806d06ba0e041b98bef15d206540c78b7305362e62004c009158201d408c833717ce2c6c0678131169200b408e835d06fa0dcc5f08bdb10222ba4318862d0ca618e432c80fb1ea6046c00f8aee823b0cdc5f38065080202ec182402d82622d2458d80cf00122f545608075005a01945dc811d1ece0c9c1a88041019e191c329862520660aac07d411d8c6204743298e9c82632c6c004806508020cdc5f38003022204345dc8131065a11aa098c119066e2f9c1be838106e62f845f78bdb10221fac318410d822217140e14009958201e40328401066e2f9c0018379021a2d24088846b007237b4004848b19ce0792086c33717ce0de403c8065080202ec3db8305177204341a38b990f760ccc3bb813a823b18c432382a92065043606880750ca2196c08e40c180ea3ada05dc33706222f9a03cc06500062fac240884a80cb0ac419b8be700ca000c212884e80cb2c6c06783c70c86196408e807500f20bba00fc2ad05d22ee45e782e50b9a2fba004c1f903b1000e1a28edf00122bbc0328003022a045c5dc835516360024577813316be2fb41e0800915de03040868b4900ca2f6c22187091d76195c328826904de19b43178bc716e607c479f816d02ca1fb45cc8197003e050c14e81771ac2067410284bd034602ea086cbed062e00245778bed00ca04440018bac801304345af828d00122d2409881ae80132fb4146810d16be0d141588a73163601946f68117001217142e68bef128e2f6c7da8bd506ce06240ca818f16e62e640a38f8b08de0632004c35d06e600245ed428d868a00e41a2810d16be0a344958b48851b2fb407c810d16be0d141588a731636028c24d80a917c23eec560809707520ed4246849117b623ec719835a812f3e1404b863d039e191c16f826901d1081e1468417063a2f6a086c0a3023204e4103810d040e04647878bed084a0c5e24c8be6840f2c6c067820706922d2458d80cf00ca0f1c819840104d21bcc5f68ded093612645f08be7062e044401c846a86932c6c067807906920d4632e811c86932c6c3238653078e40cc2348e9d0802117413482a908762f9c5dc8117199211aa0f8c1cf03e23dcc5604347853a3a721a2cbe7066f12645f6403b86c200ea196c0391bd90b267ca82c886572fbc1b5836717c23d445ea406580ca2fb424c849b17ce3ae45f0431796360d741be837706e22f9c5ea90f917b60c5c1da843d068a0f343564179889a05e2111c19b04450c767c48bd4862300e45e342ef95de198c56042b185622faa172c195031e2dcc3378b988593198c57742b1892e2fb214dcce9028e3e3201dc073005a00ea14cc54b02e2133206fc49b187d028606f8da8800b028400241138226381481e417f8f0e16742618add207a06340bf41ff85d607fc04f4173870e05ca061c039018507562ee85068327090443241738a82149c0da877304821a840ea83150ace064c1b5817285271a4430c876d013d09e630a8e80827f167c1f7815482470e7436a4011983a004444581230e2635e2091c87b015622341768ca119aa35648a38887091e12444418a2110fd004643c887b01562234176832b183a16cc44480110a821c9c392867f0d0e1a446e3885d04f2220c421829310ee04fc6fd8e7d055233744ff8881023203e411c8151091237c465b812312d90a4e055888d21ea0ce4440847f1e421f9a13cc3f704f221ec055888d05da0044392869111120cac183825b1e4231240ba90eb08f909e643d80ab111a0bb400887250d22371c42e87290dba22242a085b3091e1244441887f07ee288465d888710fa04643cb878d09be138443b84d5110902ae7838279110621ec43c825b183a1cfc40686151116222427b852307da387c440811902c243240558f2107be21fc2468c2e84f321e443d82e904f2183c12d8c1d2112365423f81191c3a1854445427990f621e412d832b183a0b9c78388890c2a222c2918e1f023232a4209909102ea0b84230823c84c709ec20f81fc80ef01dc131827885170ba481b428399de231a140c5910b1e274213cc94505d22532021c545008509ce6028020841f0e1435b8f08818716842e9827703a5001600280c2821f001408740bd800a02f2105c0050501071600281c483fb001479d404f800a013a0bec00502f907be002867c83cb001418e41c9800a07220f0c005041d077e00284fe83a700145c441c3800a43520d4c0051f6d069600290228103001404041a3800a0ef2071c00501c50636002827882f300141454169800a16b206fc00501bd05860028ddc81af001406b4155800a162a096c5232185044e7318318820b22e41dc88a6820715042a389de81ff148c29788d281ab379c06a40278ad64272010c021004e0e342f04029839600a2079c005022638540e140ef85da228a073cf6911e9036e69e902081ab3bdc46940c59a6635642d988ae815719a434e82e0814307bc0504099842e22e2041c54f010502562a782c88117) (ReplayFast.packedGroup 6 0x1de402a80190036015c0c3829101e2059c36d8535085a12fa024c735023a1d3408d82e7013a1de402a8053008e012402b80590e9204cc39d82dd1eb60aa409d81310e4a1a446fd8119027104ee08d883d06061dc425a801082671d2439a811d0e9a046c6e386950d3219ec3968131107a0c0c3b882bd002104c63a487811fca1dd208ec11b013a1de402a805300ae016418082db05b21e043a4873b1eb63f3c3ba411b9fe21cd204ec735023a046c04e8748823b011c0248138813b1dd408587811fca1c9430c8ed90e8a1a4439486dd0a82148c029801702560e2c39d8d890ed606c429b84d502c6137c04e90490805046e093874c82171dd441e87710216004408d874d08461d2208dc0470092278c39a410b8e6a011c024875e81ef150c86340d59c9e10c422985a90669034e30a8e70811708ec438407f81162f8c24b8be4804b3bec010c55901ee0094010840503da0c0c069915100fe26d44cd89db13aa27742ee825b0b720fb422e86c7138101fe01281ed0606034c8a88021080a01fc4d889ab136611744d0407f804a07b418180d322a2008403f80d512b626547e689d681ab00940f6830301a6454401080d5132e117438e898481ab0fb414084f681a707b41818025004210140698963136a20e441a899b13b6277c4ea89d907da05c42a584a704b617746e884b50d2a1a4c15686e90e061c542678595068213a2069c1ed06060b9c0128021080a034c08580d512b6265486f8ea28217263c4e989571f9a374425a840913a21a54154823b0dd225c480d893881ab16441f684f71161034e2ec897f129226c446089ab13b204a422e83ed02e2164416289671a2a034c2e58a110f6e060c1288b9d06262e52069c5a102e22eac069818503060954011844a804b15647b580211216008420288c3004a042c6e886990e3e2ea423f80d4821700940108ba91372261423f81191bce362c15f4025911200862ac811b004a00840858010823719341818804821708fc0854117847e0042085c5230bba15140db82eb0216178c2b6857103fe027c05186950dba1bac82b83831a6d042e0db85450bba1c6c389867b0dba33547d190572096028c1e8901281a3414c0084021804a1564085805f004207b4173859d022e15140db823f1166096c068890711f23cf40fa85b902de0a9c34440d1847e034416a82f4822f07b4181888a804322cc012855904b600842a2823f1ba207fc34a80a30dba3d2c1e889bf20ad0086012825b022e156430982e720a6042c2ee83a912ba25644af85b907da12942ca87030d26394c08c8020822f156430982e720a6009444588b3120206dc11f852107c6241c18d86950e9e1b8a08ac5a10d020552086cbc309322f02085c55901ef03dc306410986a63552083c1b503ce0aea069d00f05aa15e2068c5b7047e1c5414c8d2509fa08b2012c405004a2312067cfa70d620fea052ce7700be1752012c1ed06061014012888f002208ac451402581a2009403ec05b02d1009606880a50a4607b418184050ab2004401288bb1d321c6c36e80ce804b08fc2d08d15060600e42e385cb0ff239dc46082cd020e034c012801d01ae01f2083c591046225ec26a817104962e42069cd150b8e39dc46087f90b9600e411f85450b42148c18182e70ab2427469f871b09c219ec36e905707a20dbc16580a3026a02c410a833b0d021ed40ae829081a3148c0f68303080a156402f80bb11763a6438d86dd0022033e2d08523047e3ac482b84df07a21f442ea82b50f823b6c3ef8f4a8177016c0b040a5880a11fc5d4814a8043414c4aa80211956257204bc52507b609f475a40218bba414c052840512c61f144ac8951012e008422e85251286096c2dc86c712be45444b084a70a7e02ec101893d1262285c2b340bba0a602ec82980cf135a268c4da894b13020f6c29285b9220a43fa067d053019e25544c682eb020d033e82980cf0dee09641c4855903da0b9c068869301a6041c4c3899b163e1514862410784b20aa42dc874704c22752069c94312b216e471740d184b23c0c75a87a7128625644a88931036216e422e86c70fe2257a067c6911d6a250c4ac85b9220902ee4b4896f12ea24fc1ed8525036e0bac82b896521e60aea052c3eb07da32ec4e2409792a20f6c4b140818a860e141ea83ba80f31a54394857680e70fbc22a406da1521b74035d057002100ae040802a80cb092c0014035854e3f22014c0b505fa19940e58029069a17a2019c7a513ee109a016c46100bd007e2a082ed02e63522006c0d302f20422004c0391421000e76f80090006212a004c33717ce00240448aee801300245af833717ce000c0068b49020e00b4196400d801a2b0419b8be700122d7c1588a731636007c188837d08d60c1403583a91bda0d541638096803f00345608073066e2f9c0048b5f056229cc58d847f07a22954528840108423b3426583b117aa190c29983930c72029c052848d1a4243da006c00916be3eec76f400980ca100400f802d16920344020833717ce045c00485cd17de0cac0068305087603f432a803516e6069c39b90d915dd0036004801f066e2f9c2e68bef06fa0de41b98be117aa2f6c001866310ae2bbc1d783db1f2a003431e402d866e2f9c001810c803f0cdc5f38003003e2d246f680390215007e5dc8009066e2f9c020801f06fa)))) (q (q (ReplayFast.packedGroup 6 0x128c2b385631c260db40cc845e80e70fbc03985d701a9046e1ec85af09222a7208ac88f117a01f445d4107a0a60012067c3d30e1e0f94251400b8016378a048c6dd0d6e14941d18567012208e473740b7816e3122026c25d009900662a0801881930cf47c4824d0e0d020e30a8fa0809f148c10b82930dee127c82b40438c2a1932002c847000a2164021885b009e44d4064404f809e2154021885b0106124442640838086216c510848f10a1013e002885901921c4c650804310b644c46ac40058086001442d8011009e2134248912f1ade1ca436e854f10ae08fc08d407984b2020a027c04310b60014008854f009e44bc30387290dba215c42584292279013e021885b091e2144510804310b621540028011019e21148978d590e4e1a1c1368846800b033c422804310b600144248259009e21040da80790922123c0a3884d071221446498cab109e046401b884b05821a5436f868d10a6168c29a84c080f3013c42080051092033c422804310b60bb410d86990e5a331442b404f8a7206f403c804f10ad01e6021885b09220572027c04310b6150402781bd000a033c4228079122e181c3938687108e0c246e585aa80f3010c42d8541000a212411c8917029a01e2027c0050a7a155c42a855d109a215c021885b0b5e124430087250d221c9c34387290dba1b041ec80cf108a212412c884705ee1e9c2d584f50a0a437426483b6800b010c42d816310820b6c4239131000a09c4673847f10ae3f9439486b7020e144c2ae884d09220f6402783df0c6e17242ba8325052a212a027c539009e0f7c624410782c6210416d8847019e211412b82a90086216c89888571fca1c9c34387bf02de1ca436e8541038e041c29c90aa800b214c42b80cf108a165c0b1884105b6211c154804310b644c412b85390a423f9439487270dbe1a1c3df816f022a00140a884b709be13840f48854822b058c42082db108e033c42282570552010c42d91311fca1c9c34387bf02de1ca436e85210a8214e40e38115109a3bf41ec90db10a9058e021885b019e21144238fcf10ad05760d2884c819f010c42d88570a82033c008823f108e3f94394814d8dba046e862884a819f010c42d8857108e3f940678728822b010c42d85410aba3fcc083c84b04724312067c6b70dbe033c42081bd067211fc16e853921ea069442784071096213442983850749033e021885b1096215c2a08241218a1bd46508fe5108d03266f5884a8087010c42b40a584b60aea021c0c907ce0294420815d10b2033c008824b0086151401685cb0072213c0d5859109363e3a067c15d0192033c17380a5108221646b8884905c6211c12d8e9b020e213c23f84610241032606782e7014a21040ae8859022a15c442b805f008635c442482e30192041a021c2410022092c03f847f0f82010a08ac85700be215c052884102ba2164718871b0dba033c17382410d3e0a9c08a884f0b3e175426f85691095033e6cc80cf109e21340ae8859014a210430985130ab6215c00883d9008611fc6bb40cf909a057442c80a5108214c4751871b0dba184c2ad885705a20042052c15d10b2046c0a681c110a6376438f861d0e361b74294825d05ae0bfc0088d0505ce211c2d08857019e08fc7588855062a03dc26f82a7014a21320a6c15d10b2211442b811b108e08ac0a6411b9092057442c81630022046c42282e10b26215c29191490e361c64389871f0d6e19fc66a861d108e0ba41548ea71b120c540a88505047207e4048884b085212141d1411b837a156c0ae88591096215c2428ef70e321c4c3618cd502ca21440b38169023605820b4c84b109e400c64c885282cf0464382884682cb168420981d30232109a0b1c84910ae057442c872f0e66085c242884a82bb43f442b411580e21004423811510920ba412d861510b2148c2c884831c3e0a2c08c909110a104560388115029b35c40084115822a185442c41158a46447438d86dd0852415a00bc017022900a600b80288067005c0194147802e09ca003c017000d021e00b80868287005c132413b802e0aca09cc017029902b600b80ac80df005c03740b3802e02ca099c0170f4904c600b83fe823b005c133411b802e1a72085c0170d01027600b82868137005c3344059802e178202bc055189a1284624405589323112029c0b7188d01362d081d28097058424540498b42122c0b083f104fe10d2023c1c919f100f62a082a48077148486d401b99a2180200ccce50dea208a00bc09d0ef2012400b81910eea005c3a48049023602743bc805500a6013402b80590c2a1e047f285410e4e1a1c00c8f5b00761fdc6aa877104da1cfc40e801b013a1de400b85390092012c02380591cde42bc764855d0eae18da01dc53900a6015c002830704a2352a002c1bd03f6080411380048033012400d8017013a1de402a8019030e43d4078401b802e1d2404e877900aa01340258057056e19e473987810b921dd426a84db1fca1dac3b8872909c21b747868750802f012404e877900a6005c00d80570e76026c01d8ce702ce094c151403b8e92042c3c085b300a6005c04d873b0092046c173804d009600f402380570eea094c7f282410a4e15047e787290e4a1cb412487450ce61b74348861d09be007c2b3805b023a172c26d8771094213945ec8aed00762afa08ec5a1013a) (q (ReplayFast.packedGroup 6 0x1ec2fa85ed139a0bea03dc04d139a0f7c03d85ef00ca14e428685090a4a001464d8139024200d42e385cb091a12e4104863701ee0b9c12582210dea136465086bb02b61c3c484407b87be0212032c6150106004c076404d809a238c03288e50c2a01ec102823f0006092c33c82791126025c45c407b809a238c03288e50c2a36fc0554065809a238c4e685250a82006401488670e521c9c29c86dd0d0e415c2b1801109be019446f85570d461364453838302de16ac449833905ba11fc0484065939a14942a0804d11c600a439486dd0ac6137c2b3823920ae004435b801910ce14e42cd90db11ba12fc192806505b622e4176804d11c6006443389cd00521ca435b85250dba415c00885410ace08e42b184df0b3614e486d88dd097e0c9403282db1172135444984e304861c9434887550ea61e9c28281bb06c636b404940658a7209ac737847f073d013602688e50bbe27341ef806511b6123c30b8c8280cb177c032848b090a0134230813f1e9a037408988e5020a01a6093809a80cb0f7c242804d11ca273463e848f11b603647e983f7000a049c09288b9002e224c3d888a6809b121400287550ea6414c20280990021007e76c87130c32328400f40298a823f9401488a305da34cc0c08065009a229a032c5411fca00a445182ed0922181a014cfe5057201940148069002100a67f282b900ca1504179823f018a00a445381091cee0d4c45684df02f6229480288a88053124473a401f9fca1bdc00f80290022415c29288a480533f9401482b900ca01a6056800480cb15040c0807a80531504014841505da181c7f28491114d00a6014804d9fca0192014cfe50a8200d42d880ef1a65007e2a083d1009a007c01a85b11a8634cc83582ed122e00a4008401f9fca007c032c0ef14421504062401f9fca007c7f288a6809b00147f28541024e08740c08cab114e007e1ea88a480330064392807c8033006400f85b100ca1504095800500d2013203ec541003204ac00f85b100ca01ee026800480d3006430c86fb0a821ca436e849f1b0901962a08f190e521c9436e861900d2361200fc019003e15040328d8511563c64392861900d3127c37d4065803e01a200cc01f00ca0064034c6f51942020200cc01f00ca23e400c84df0a4e0904030814701ee00440c088ab0cf6236c17980950de205bc0734065a2121ca433d86730a4e09042d8848f007a0f440028065002240a44e6406587b60f6429382410a820bcc0d985e51d7e075a026cd3305ce0542014d0291171007e00280650032137c01487290e4a1cb433986dd0d2218740348e770eaa007c45c88a71f9e0134449406980d200a4396861d0e4a1a4439486dd0ce61dbc00f88c1115e3f3c026889a80d300a4396861d0e521b7439286910ce61ba488d801f003213842a08d8507a219ec032807b1f9e01a4008807d015a22e203ec0b5048a248c19e908502de056445f888f00fa032203dc0290e5a187439486dd0e4a1a4433986e92236007c2d7801909c2129c263807b0a8236141e8806509be149c45380a90022329c1c180290e5a187439486dd0e4a1a4433986e92236007c69488a2815302d445188ad12461ce40ac407b8a8200a439486dd1b0a0f4403282f105e6004481488a68053019400c81cf1fca034c008807b05da229c05a80b3114622bc0ac8d2d005213840cf87d904a63fbc05488ad0f0e11447ee407b9ab2034c0088fe500ca10ec03d40d38a82006426f806505e63f940628e77114d019603280110a4e090424880f71a7639d2032c005015a019445183871149019629382410a823c6439486dd01ed006629382410806006437a8ca11fca0194069800502c602b445141639a8622aa069c5270482100c37a8ca11fca006406982e7000a05460a088a281a70194293824108061bd46508fe5049235642d8807b8102001445380b3115d01962938241080601ec37a8ca100220bcc83584f902de19d42a081b3043239d42ed857319a60ecc7f28065018901ee37a8ca1002241ac2d8808080cb355c453403591ee00d406988bd11f2058c03d88aa806b034c47d861511ee00d40218004806b004411f803500c9034e0a888f680c301840a3405f85da06d483640358cf2225c02f827901a600d445e41638e26148c0b4407b85d2096c47c88fb0d0633546e887051b12371c055807b036214040dc855b02ce05b438f81630c3a23d418a85b704720a840b78165045d05b62918ed90bce447444b847f11ce0fc4019816082cf23e4291816702d3179c24288cc82cf0a9c02f82a9112e16842ea84df05d2096c38d81630dba23d43cb88cc82c71c6c36e86df11f2148c02f87610eca058c15382a9055a07d444b88f30b42163c2ea84df0ac6106425b83651b3d058e38d86dd11f2148c0b1816f1dfa0596181800482c73adc14f415d82a234140ae82fd000905760a882d31a0a17fc1864151917a054447c88ab085e23320a8c541028e1b7403081510021053644b80810e52053447c806100221b742a08151847e4314466414d81023cb439241478e5202067f288aa80c3233436e854107b636144358539037a02042ab81a511b61244030408190d614e436e8f0d09be0f6c29286c10d6e0814002854111ea436c47985a315ba345c88588db09220e14040874306c5035624283db0a4a150436886f50e26) (ReplayFast.packedGroup 6 0x406f8c328003009c5b0837d1d922b1c03a8001169e003459680cd005a1004026402d86fa009c5b08001169e3b2456380c108760732013c027087600045a7800d165a03347dd83df01122b1c1d48af70ec603f2013c031007a30947dd8ac7187e00045a7800d165a033401f802f18521234013840101d6190c31c8f8507822bda013cfb5184a0df4013830517ee00b4620831303b6000a016cbf7001a2cb40008b4f00820d9c0cd802c805f00045a7837d001a2cb4066802f008203f42658ebb0c9e10041828bf71bda0abc0ed862106ce310201fc001169e0df40068b2d019a00bc22180fd09961954200830517ee37b411181db188100c661f84971879003661f8497093230f40f08c38800330fc24c8c39093630cc1be8001022211ac2cf81ee80030004003cc39093230fa000c461089e30a4226843b187e00c424d8497186630f402a800106be00f461240018222000462085cd013a37b2000c37d008a044401f805117ee00340038b2d000606643c180010c7206bc053813515ed01460cd8045007e014418986b3178e0d2c063881b09922e8202acc3f092e30f4050859b091500c60178031165a2dfc1058cde807f0ea461f849b093230cc61c803f063e2bda026caf301d500fe61f83a9076a2064614403d8f761084673848a805b00bc31186450c42193c0888b4f019a03a45a78bf7055203ea013c37d08d5004e0098027005a00a401e8033009a273439487250e561adc37486190c36384c01f832f07ee14942588fa912020c9402a8eef02fe0cf426f84eb0e0e241a02ac45b215900fe395861b0e4a186401e8033009a384c6dd88f8807b009c019804d11de00a439486dd007e239c249803d012500fe3ae8759092210ec01f402d80662734016804c807b009c02683850a86273439487250d821b7430c83b7025a384c19e84df1c4e0512016c5430a4a243c47885911a82384c04184871f1e240c38d84df10ea1adc8528574804f004c019804d0a862734016802708b6118401e8491090a006c2b58daa807b17641c285430a4a017447d848d019e02046d584a30756242419e856d0daa137c71386eb0d821b7403e4027805a0f7c2cf8013006601344e68027007a123400288fb027e3d34048811d1006015201ec05d01020cf401e8eef11f5024602e85251142175c1278a1f041e1c6a040c3850a8614941db91010d7900f619e8343121200f438d88151aaa240a01ec59f0a86149436e856309be07da013c02d080201344e680270a4a124c2d8803d1a861ca436e812d03320e142a186c1076e0cfc02286b707421c9430c8485102a06b414a4027805a013401387650ec21244040803f99420352013c02d009a0e144e6803f08fe150c24880270d8206fc1db40278e361ca40138d7e807f0fc464d813300e500b64e6804d0066004c1ef890f0c2e1f1a009c091002600b42cf8033009a150c4e68525012e175404a86bd0d761ad437a85630f2a415c43980ab0ab6026448084e1120e135c01f8335143e385c13d81608133167c2ea857509aa0c947d4847f02be035c6ff40958122004c04b802d0b3e1754019804d0a86273404a89070e1e23e409f830b04f603d204ac59f0baa154c26c81a1012a3d340a98005023a1bca04bc525009a137c8108091002600b42cf80330a86273404b83ef027e3d3418c83df01ea398c079827f023a082204bc6f50d761be469284df11f21c5c48380958aa623e42cf8385091a0fc41db8005067a414c08f4091890a025404886f6812b013400290530127444400840918a4a4402041c52501b6384a009c033091600cc4e6808311de0f7c19780e5002630b2041c04d01061214002875d0eb2414c2028011042e22ea041c4870b221d2c030c0d1000900ce02680830b3601ec2fe85f70c2a0f7c0498543139a1494019801900521ca439386c10dba1a1c6f28cad22223c3407b80a3067a004426f8239012201842d8852b122a389c0a2886f067207ac44d88c10f1a046465b8513215e05bc2d588ae812300e4777403380f6020c1ef859b0bfa024402680830b3601ec2fe85f70c2a0f7c0498543139a149447d80330d821b74656870f2222158c19e8909041a0042019c09900f6166c04185f70c2a273402688fb012a23c41ef85fd006612745438a8b013500ce365869511e20fc447d804d07be024c4e6845b0b8e172c0be846702c20c8401988a1012e24241a185b518162ce422482a90d35025e26b8e270a2600447f68097118d026e47d859b044a057c710849d18d60d0c4848f4302c2035c5aa825504fe1114220862b114237fc2cb81f51205026603d859b010617dc30a89cd009a23ec04a88f10bfa0f7c0498a8d1522026436a84a308b608940af8e2118da10fc7a18b5681330e142a185250d6e1b0436e86eb074637940e880f6812b0e142a184810d8a36ec09189028127123424888fb012300e4072408388fe01341c28543139a1494048845b0126020c25186d50d6e1b0436e83a31bca1e543a14093812243f41ef847f00f601344e6848d092223ec244803903be3a5c2e581871142404415488b481230f7c026865f0be20402041d0fd07be11fc03d804d070a150c4e68525040a444437b86f50d6a328435d8fa900523794192808312064164187876712122e9c54a82112049020e194848911e101f6671801080f7))) (q (q (ReplayFast.packedGroup 6 0x8400b899904b616cc78c87290e4e1b7434385630ace137c11c89c9214642ca00bc003037a16840598103004216bc6ac87290e4e1b74343803b0ac6159c26f823909aa42cc456816f04b642dc4e4400980060192003c0410007005c00380190bfe000c0a6815d0011000e00c8017000a000c1ef89cd004e004c01484910e4a320c348859b03a601a445b82ed003600f46fd8ee9185d006e2d081d304be04c423f8c490fae116c08e4017800e001400180170572049c09488f701b20f7c04680930275005e00388c3002e006c2d2848911ee21c419c914f007201ca00dc00700320bb400d84910a9a35bc394872b0d82186c47b83f711a632b419e88ed217a3ca4657401b8006238200bc0190bfe000c0e7805f11a5001e00c80070046153400b801b10e20134461401b839e008c00380190036227487a88ed0a56234a00dc0190046001c6a187290d821adc00b88c305da15342d8848f0bfe000c12c80790f1a13d404c80110232122465b87a907be234c04685131bca32b43878743067a24144588ccf00fa389c154849d0b8e303200bc01900461534003859b0b62123c0028003002e0b6c0f581e308fe23b4046845d0035005e00281270032008c2a680070b62123c00188b105e21d0439487270d821a1c00b803d19ba39f401780f905fa04dc0518de511a5008e00188e1000f009c00380190b3617fc002800307b2004c04388b705b607ac0f1847f0fce022a003c0190bfe000c01380870046022c17c828f08fe0ce400340238006004c00c85ff010e009c1ec82ed091e16c46bf87250d221ca436e86c10a82122487a803d004609643d3811909ea141465b80f721ba1cf41db851309be388c4684027800600cc4644023803215042d880030f1a00f200cc0190006235c009890c8033006400183de8033001400c804300210066002840500061854719860d0cbe01c448288b10a12238446185491d2e00e401a401780a2001200ac46d0265002647b801911f5000e0028efb071202540248057002e02bc031806700ea000c0168049010a002404a85a11df612241c48f01027a0c1c885855d004617b400a81c5004e3b0c02c40239d2e014c7a08cf2802b000c2448efb012a005c03180af00ea00b40248085001204f4183910b1f1215741c490a905ce17b40e2802700f6069402c81b1023211bc011818704aa17246fa8035002a016c16186950d321b74396910910ea242478b8902804707f467c4017800601d40168049010a002404a8efb09120e2403783e90f32201c1b8910b005601dc1838017027a17b40d180b10216050c011814900d901be02480951df60e2402bcd7300ee0c1c02b4049801201d4001802d091201bc2e5804880df002403a8003005a12241c48e970a1220ac0378eb91532020c508406f8712002474b85091056000c03a802d0912248c057806f0093077c0c34017989e126462b4009800617c403a802d009202542d08efb0012174c040810f08de1df2004c00300ea00b402485f1012a168477d84890712002404b877d08de049400b8de108d6026c3cc9028813701dc1838eb90171025e08881ee812b01d4016805185b204ea001c0051df601d40168003197a162419c81311be2025c04a85ef038a092c017807f001201541838eb900a1025604a8002812f0b3c0024095808e048203ac005012a37c403a801111da022404b82f311860964757879d0b5e1f7447b4089804a243203ac269071242a410f80251be202540448075006a026648688c3050a23b204ac26907123bec0028df1013242a410f8089013601d41208193012a00d204dd02922160dc41c490a91be20b7c04480750f32361c235810c81333bec0028011047e025c04c88c7031622d204cc545047e00a439487250dba1a448628eb5116d025e1c4813b024e0b6c23c85f10061025643a812f10d1024e2f88c82812305d4072408b91da004c465408985be000200cc01910d5021e00988d70032219200ec023003a038c02c40859dde020e1a68082809301242f880c2809300e4245804902f6020c198833481070fdc6558125002d017e486887100be2382040c5a104ee055203ec5c909ad011e2e5804680f715541c481c52216009c1a78142806700cc4704075997e17b4043406d81e20a5a032c2e30001015614182f101dd014e284815680a3014c24b80b6809b4264458403f9d1600a2016c04d113a00b444a800507e200fc44f803d1e360112016c89f007a00fc4508213005a225a026c03d071200fc4508891113a00a400c852507b61ca4036885e808b177c30b804185c2000201fc89d000e00fc30a8021108900fe44e8d15000d00f64488013113900b620086e6801b2354009890a80070ce401880030086215c778806480070ce4018802d0b4e0b6418480031162234c48688c310e2371c02f90990d3223842a3872d120a3644059800c8007169c2d085f70a1200b416c833904d2383c01e807b1d4200fc86782410006361c05f80ed03e60e5a01fc01910c2218c3fa87ac807b229443288d720c222da018c24b005e000a016c5a10bee143c284833901c200b4001802f010a0224119402d8672169c16c85a1005a383c6c380bf06f61f8c401839704520552017c011022e022a016c5a10bee1424308402b87fa0c8a013c1a9005500362478034800f004c4484001800e) (ReplayFast.packedGroup 5 0x54000400d8036000c005c405000900260028003080a0ae409488b1121a44ac3928619006637ac46940078282000e001801b00160124012800c8007002c00180710065000e003800b0056000c1768009006616c424786050e521b742d0803b1e1a04bc26f803d0ba20fc40408c3e8013002c0158009000600d401980290e521b74024803b001a014c1ed801700d5002e00580030a46003c009801105d608fc2a282930cee1bdc002903f01ee00943a9804e8027041c007c5230042000c0228023002206f4007803f0052121439286191bb2233c29b824709aa069446884df02360062007c0450b42006c00085230006235c02680131bce0e240b587190e26240c3618cd50b1e003c4848a21006a326447883f1017a015445a84df014a140400e40238a4609d43bd877f009d002e45880030016243421788d28017000c1748005004a2384829800b002203fc469808d07be15442428385151a0752010c0230042010c0018107002200bc1258bba8047006c00440218012006c00482e70086000c0b28011005e092c5e180210e16027c0168255008e0432010c6990e3e125c77b86fb10e1000e4618003118e008402088b707b612142818060804301042c98591005a02ec45d4003918615040208523004210042c688b7004600d42308003022a137c2c9801c80470104242875a804322ec01080350082164402880cb118500862dd80210e2632840138cbf011e22e2010c8bb0082384c45b401d943a36d2005c01d121a22c423f803300360ee400581290dae1c9430c86fb10e2447c72c802c803b22c423f8033080a009482988c311c200440db8551014a0e9c34a83f311a5002e46188b1003a2434044864d1c6623840088905036e16dc0b885491b3a00d407c80010072002a00ec8c3116211fc1dc8032802b0b5c016400f89c21e5c69e88148007175400185ce80170094719800a8007008c02b801b0b92172c2df8037002a00740258003031a016c26a8027086a0084319800f029d000e2c480028097008c2e580570036012c01bc12105ae016402e8037004a0f7c072405d8262001202dc023056a098c07840578036008c02b83f1010200841ef80250009015e01385cb0036015c6b8824b005e01fa02cc09108f1015e021812080970054040846f00ad008e0118005080a006a001c00300950036001800c80af000c1444053800608da028c00302950136001805c8093000c42c404380060b8a020c003118900f600188ee8077000c46a40338006242a015c003121d009e001848a8047000c17081dd0043172c11e401b8006185a00cc8c90026238200bc003037a1684059810305da)) (q (ReplayFast.packedGroup 1 0x8ac00a400f8026000c0068005000e0bf400780308027000c005802b00521ca436e8005000e0bf4008823f0a8a014c782803a800f001c002400f803e) (ReplayFast.packedGroup 0 0x120034001800b000a001c17e80110062004c00788b50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23852 : (runProg 6 (evenMask 217) (s23852,get4 s23852 0) p23852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h48 h64 h78 h91 h96 h102 h109 h111 h112 h120 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u14 := (R u48 (R u32 (R u16 Z774 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s23852 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4398,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,Z6138,Z1127,Z1127⟩,⟨Z2136,(R Z7704 u64 64),Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z207 65),(R (R Z4774 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1322,Z6630,Z1322,Z1322⟩,⟨(R u48 Z2359 48),(R Z7839 u64 64),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3570⟩,⟨⟨Z523,(R (R Z4892 u14 14) u78 78),Z523,Z523⟩,⟨Z1595,(R Z7021 u64 64),Z1595,Z1595⟩,(R u53 Z2729 53),Z3835⟩,⟨⟨(R Z967 u91 91),(R Z5429 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1864 68),Z7533,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2933 121),(R (R Z4048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4567,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z6354,Z1160,Z1160⟩,⟨Z2173,(R (R Z7740 u30 30) u64 64),Z2173,Z2173⟩,Z3351⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4798 u14 14) u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1363,(R Z6678 u111 111),Z1363,Z1363⟩,(R u48 (R u16 Z2472 16) 48),Z3619⟩,⟨⟨(R u109 Z638 109),(R (R Z4991 u15 15) u102 102),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1700 65),Z7122,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2754 53),Z3880⟩,⟨⟨(R u68 Z1004 68),(R (R Z5528 u102 102) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1947,(R (R Z7596 u30 30) u64 64),Z1947,Z1947⟩,(R u124 (R u121 Z2976 121) 124),Z4134⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4733 u14 14) u15 15) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1197 32),Z6450,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2204,(R (R Z7768 u30 30) u64 64),Z2204,Z2204⟩,Z3390⟩,⟨⟨(R u68 Z367 68),(R (R Z4821 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1472 u30 30),(R Z6828 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2608,Z3684⟩,⟨⟨(R Z757 u111 111),(R Z5208 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1773,(R Z7172 u64 64),Z1773,Z1773⟩,(R u53 Z2808 53),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5703 u102 102) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2010,(R Z7647 u30 30),Z2010,Z2010⟩,(R u124 Z3092 124),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1271 121),(R Z6538 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2271 124),(R Z7805 u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3489⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6916 u64 64),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2667,Z3782⟩,⟨⟨Z903,Z5305,Z903,Z903⟩,⟨(R u4 Z1825 4),(R (R Z7361 u30 30) u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2878,(R (R Z4013 u14 14) u78 78)⟩,⟨⟨Z1108,(R Z5871 u120 120),Z1108,Z1108⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7677 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R Z3179 u64 64),Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4416,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1132,Z6162,Z1132,Z1132⟩,⟨Z2147,Z7710,Z2147,Z2147⟩,Z3237⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1329,Z6654,Z1329,Z1329⟩,⟨(R u109 Z2380 109),(R Z7845 u64 64),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3577⟩,⟨⟨(R Z543 u91 91),(R (R Z4897 u14 14) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z7035 u64 64) u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u117 Z2737 117),Z3841⟩,⟨⟨(R u4 Z973 4),(R (R Z5453 u91 91) u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z7556 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 Z2944 121),(R (R Z4076 u15 15) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4606 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1165,Z6374,Z1165,Z1165⟩,⟨Z2177,(R (R Z7753 u30 30) u64 64),Z2177,Z2177⟩,Z3357⟩,⟨⟨(R Z304 u8 8),(R (R (R Z4803 u14 14) u78 78) u91 91),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨(R u32 Z1395 32),(R Z6698 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3641⟩,⟨⟨(R u109 Z644 109),(R (R Z5043 u15 15) u120 120),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1729,(R Z7131 u30 30),Z1729,Z1729⟩,(R u53 Z2758 53),Z3884⟩,⟨⟨(R u68 Z1012 68),Z5545,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1977,(R Z7622 u64 64),Z1977,Z1977⟩,(R u121 Z2980 121),Z4170⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4737 u14 14) u15 15) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1211,Z6469,Z1211,Z1211⟩,⟨Z2214,(R Z7784 u111 111),Z2214,Z2214⟩,Z3417⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4838 u14 14) u78 78) u102 102),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1479,(R Z6862 u64 64),Z1479,Z1479⟩,Z2623,Z3719⟩,⟨⟨(R u65 Z843 65),(R Z5231 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z7237 u64 64),Z1789,Z1789⟩,(R u53 Z2818 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨(R u117 Z1065 117),(R Z5739 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z7652,Z2026,Z2026⟩,(R u124 Z3096 124),(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4758 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,(R Z6554 u30 30),Z1288,Z1288⟩,⟨(R u124 Z2284 124),(R Z7817 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3498⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R (R Z4862 u14 14) u78 78),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,⟨(R u32 Z1554 32),(R Z6970 u64 64),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2692 u60 60),Z3789⟩,⟨⟨Z914,Z5338,Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z7502 u30 30),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z2885 u64 64),(R (R Z4027 u14 14) u78 78)⟩,⟨⟨Z1115,Z5994,Z1115,Z1115⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),(R Z7682 u111 111),(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,(R Z3183 u30 30),(R Z4326 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4506 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1141,Z6198,Z1141,Z1141⟩,⟨Z2157,(R Z7720 u111 111),Z2157,Z2157⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z228,(R (R (R Z4787 u14 14) u78 78) u102 102),Z228,Z228⟩,⟨Z1336,Z6659,Z1336,Z1336⟩,(R u48 Z2409 48),Z3591⟩,⟨⟨(R u68 Z581 68),(R Z4904 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z7084,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,(R u117 Z2742 117),Z3868⟩,⟨⟨(R u4 Z982 4),(R Z5472 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1928,(R Z7568 u30 30),Z1928,Z1928⟩,(R u57 Z2952 57),(R Z4100 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4686,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,(R Z6398 u64 64),Z1178,Z1178⟩,⟨Z2184,(R Z7757 u30 30),Z2184,Z2184⟩,Z3375⟩,⟨⟨Z322,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z322,Z322⟩,⟨(R (R Z1418 u12 12) u60 60),Z6740,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,Z2560,Z3647⟩,⟨⟨Z743,Z5071,Z743,Z743⟩,⟨Z1746,Z7143,Z1746,Z1746⟩,(R u53 Z2762 53),(R (R (R Z3974 u14 14) u15 15) u78 78)⟩,⟨⟨Z1023,(R Z5555 u120 120),Z1023,Z1023⟩,⟨Z1986,Z7634,Z1986,Z1986⟩,(R u57 Z3011 57),(R Z4194 u91 91)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R Z4742 u14 14) u15 15) u78 78),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6489 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2230,(R Z7791 u111 111),Z2230,Z2230⟩,Z3424⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4844 u14 14) u78 78) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1497 u125 125),(R Z6871 u111 111),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2645,Z3758⟩,⟨⟨Z864,(R Z5256 u102 102),Z864,Z864⟩,⟨Z1805,Z7266,Z1805,Z1805⟩,(R u53 Z2822 53),(R (R (R Z4004 u14 14) u78 78) u102 102)⟩,⟨⟨Z1079,(R Z5775 u120 120),Z1079,Z1079⟩,⟨Z2030,Z7661,Z2030,Z2030⟩,(R u124 (R Z3100 u123 123) 124),Z4270⟩⟩,⟨⟨⟨Z175,(R (R (R Z4764 u14 14) u78 78) u120 120),Z175,Z175⟩,⟨Z1308,Z6582,Z1308,Z1308⟩,⟨(R u109 Z2330 109),(R Z7822 u64 64),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3530⟩,⟨⟨(R Z488 u78 78),(R (R Z4867 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 Z1560 32),Z6986,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u124 Z2707 124),Z3806⟩,⟨⟨Z935,(R Z5378 u120 120),Z935,Z935⟩,⟨(R u68 Z1851 68),Z7508,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2918 57),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z6026 u64 64),Z1119,Z1119⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7691 u30 30),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3200,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,(R Z6230 u64 64),Z1153,Z1153⟩,⟨Z2163,Z7728,Z2163,Z2163⟩,Z3331⟩,⟨⟨(R (R Z254 u8 8) u14 14),(R (R Z4793 u14 14) u78 78),(R (R Z254 u8 8) u14 14),(R (R Z254 u8 8) u14 14)⟩,⟨Z1340,(R Z6669 u64 64),Z1340,Z1340⟩,(R u48 (R u16 Z2461 16) 48),Z3596⟩,⟨⟨Z599,(R (R (R Z4962 u15 15) u91 91) u120 120),Z599,Z599⟩,⟨(R u65 Z1689 65),Z7112,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2748 117),Z3876⟩,⟨⟨(R u4 Z989 4),(R Z5501 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1939,(R Z7577 u64 64),Z1939,Z1939⟩,(R u57 Z2956 57),(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4715 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1182,Z6418,Z1182,Z1182⟩,⟨Z2188,(R (R Z7762 u30 30) u64 64),Z2188,Z2188⟩,Z3382⟩,⟨⟨Z329,(R (R Z4815 u14 14) u78 78),Z329,Z329⟩,⟨Z1447,Z6812,Z1447,Z1447⟩,Z2583,Z3677⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z5153 u120 120),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1763 u102 102),Z7152,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u117 Z2788 117),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5659 u102 102) u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2000,(R Z7642 u64 64),Z2000,Z2000⟩,(R u57 Z3015 57),Z4214⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4749 u14 14) u15 15) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z6502,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7797,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3441⟩,⟨⟨(R u65 Z422 65),(R (R Z4849 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1533,(R (R Z6882 u64 64) u111 111),Z1533,Z1533⟩,(R Z2661 u123 123),Z3763⟩,⟨⟨Z887,Z5275,Z887,Z887⟩,⟨Z1815,(R Z7282 u64 64),Z1815,Z1815⟩,(R u117 Z2846 117),(R (R Z4009 u14 14) u78 78)⟩,⟨⟨Z1103,(R Z5807 u120 120),Z1103,Z1103⟩,⟨(R u48 Z2038 48),Z7668,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u57 (R u53 Z3110 53) 57),Z4291⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1316,Z6610,Z1316,Z1316⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z7834 u111 111),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3539⟩,⟨⟨Z493,(R (R Z4874 u14 14) u78 78),Z493,Z493⟩,⟨Z1568,Z7009,Z1568,Z1568⟩,(R u53 Z2723 53),Z3828⟩,⟨⟨Z950,(R (R Z5419 u91 91) u102 102),Z950,Z950⟩,⟨(R u68 Z1859 68),Z7518,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2926 57),(R (R Z4044 u14 14) u78 78)⟩,⟨⟨Z1123,Z6118,Z1123,Z1123⟩,⟨(R u121 Z2123 121),Z7697,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3206 u125 125),(R Z4376 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4406 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1128,Z6142,Z1128,Z1128⟩,⟨Z2141,Z7706,Z2141,Z2141⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z208 65),(R (R Z4775 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1325,Z6646,Z1325,Z1325⟩,⟨(R u48 Z2360 48),(R (R Z7841 u64 64) u111 111),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3572⟩,⟨⟨Z532,(R (R Z4893 u14 14) u78 78),Z532,Z532⟩,⟨Z1599,Z7023,Z1599,Z1599⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨(R Z968 u91 91),(R Z5430 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1871,Z7540,Z1871,Z1871⟩,(R u121 Z2934 121),(R Z4054 u15 15)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,Z6358,Z1161,Z1161⟩,⟨Z2174,(R Z7742 u30 30),Z2174,Z2174⟩,Z3352⟩,⟨⟨Z281,(R (R (R Z4799 u14 14) u78 78) u91 91),Z281,Z281⟩,⟨Z1364,Z6682,Z1364,Z1364⟩,(R (R u48 Z2475 48) u64 64),Z3620⟩,⟨⟨Z639,(R (R Z5008 u15 15) u120 120),Z639,Z639⟩,⟨Z1706,Z7123,Z1706,Z1706⟩,(R u53 Z2755 53),Z3881⟩,⟨⟨(R u68 Z1006 68),(R Z5530 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1948,Z7599,Z1948,Z1948⟩,(R u121 Z2977 121),(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4734 u14 14) u15 15) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1200 32),(R Z6453 u30 30),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2207,Z7778,Z2207,Z2207⟩,Z3412⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1473,Z6833,Z1473,Z1473⟩,Z2610,Z3710⟩,⟨⟨Z811,(R Z5220 u91 91),Z811,Z811⟩,⟨Z1782,Z7182,Z1782,Z1782⟩,(R u53 Z2809 53),(R (R Z3987 u14 14) u78 78)⟩,⟨⟨(R u117 Z1059 117),(R Z5713 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2013,(R (R Z7649 u30 30) u111 111),Z2013,Z2013⟩,(R u124 Z3093 124),Z4246⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4754 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1279 121),(R Z6542 u30 30),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2276 124),(R Z7807 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3491⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6953,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2672,Z3784⟩,⟨⟨Z908,(R Z5308 u120 120),Z908,Z908⟩,⟨(R u4 Z1828 4),(R Z7387 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64),(R (R Z4014 u14 14) u78 78)⟩,⟨⟨Z1110,Z5923,Z1110,Z1110⟩,⟨(R (R Z2079 u102 102) u120 120),Z7678,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,(R (R Z3180 u30 30) u64 64),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4420,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R Z6166 u64 64),Z1135,Z1135⟩,⟨Z2149,Z7712,Z2149,Z2149⟩,Z3246⟩,⟨⟨(R u65 Z218 65),(R (R Z4782 u14 14) u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1330,Z6655,Z1330,Z1330⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R Z7847 u64 64) u111 111),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,Z3581⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1603 u96 96),(R Z7036 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2738 117),Z3854⟩,⟨⟨(R u4 Z976 4),(R (R Z5460 u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),Z7562,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z4080 u15 15)⟩⟩,⟨⟨⟨Z35,(R Z4608 u120 120),Z35,Z35⟩,⟨Z1172,Z6377,Z1172,Z1172⟩,⟨Z2178,(R Z7754 u30 30),Z2178,Z2178⟩,Z3359⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R (R (R Z4804 u14 14) u78 78) u91 91),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨Z1396,(R (R Z6706 u64 64) u111 111),Z1396,Z1396⟩,(R u121 (R u117 Z2544 117) 121),Z3642⟩,⟨⟨(R u109 Z645 109),(R (R Z5047 u15 15) u120 120),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1734,(R Z7135 u30 30),Z1734,Z1734⟩,(R u53 Z2759 53),Z3885⟩,⟨⟨(R u68 Z1013 68),(R Z5547 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1981,(R Z7624 u111 111),Z1981,Z1981⟩,(R u121 Z2981 121),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6471,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2217,(R Z7786 u64 64),Z2217,Z2217⟩,Z3418⟩,⟨⟨Z387,(R (R (R Z4839 u14 14) u78 78) u102 102),Z387,Z387⟩,⟨Z1485,Z6863,Z1485,Z1485⟩,Z2634,Z3721⟩,⟨⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z7242,Z1790,Z1790⟩,(R u53 Z2819 53),(R (R Z3994 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z5743 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2027 u111 111),Z7654,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 Z3097 124),(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4759 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1290,(R Z6562 u30 30),Z1290,Z1290⟩,⟨(R Z2290 u112 112),Z7818,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3501⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4863 u14 14) u78 78),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u32 Z1555 32),Z6976,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u124 Z2694 124),Z3799⟩,⟨⟨Z915,(R Z5352 u102 102),Z915,Z915⟩,⟨(R u4 Z1837 4),Z7503,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2914 57),(R (R Z4028 u14 14) u78 78)⟩,⟨⟨Z1116,Z5998,Z1116,Z1116⟩,⟨Z2083,(R Z7684 u64 64),Z2083,Z2083⟩,Z3197,(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4510 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1143,Z6202,Z1143,Z1143⟩,⟨Z2158,Z7721,Z2158,Z2158⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R (R Z249 u8 8) u14 14),(R (R Z4788 u14 14) u78 78),(R (R Z249 u8 8) u14 14),(R (R Z249 u8 8) u14 14)⟩,⟨Z1337,(R Z6662 u111 111),Z1337,Z1337⟩,Z2418,Z3593⟩,⟨⟨(R u68 Z586 68),(R Z4946 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z7087,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,(R u117 Z2744 117),Z3873⟩,⟨⟨(R u4 Z984 4),(R Z5476 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z7569,Z1931,Z1931⟩,(R u57 Z2953 57),(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4694 u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,Z6402,Z1179,Z1179⟩,⟨Z2185,(R (R Z7758 u30 30) u64 64),Z2185,Z2185⟩,Z3376⟩,⟨⟨Z323,(R (R (R Z4811 u14 14) u78 78) u91 91),Z323,Z323⟩,⟨(R u124 Z1435 124),Z6742,(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2576,Z3651⟩,⟨⟨Z745,(R Z5111 u120 120),Z745,Z745⟩,⟨(R Z1760 u102 102),Z7148,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2763 53),(R (R (R Z3975 u14 14) u15 15) u78 78)⟩,⟨⟨(R u53 Z1027 53),(R Z5573 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1992,Z7637,Z1992,Z1992⟩,(R u57 Z3012 57),Z4198⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4745 u14 14) u15 15) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6490 u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2236 u111 111) u123 123),Z7792,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3425⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1498 u125 125),(R Z6873 u64 64),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2649,Z3759⟩,⟨⟨Z879,(R Z5264 u120 120),Z879,Z879⟩,⟨Z1808,Z7272,Z1808,Z1808⟩,(R u117 Z2843 117),(R (R Z4005 u14 14) u78 78)⟩,⟨⟨Z1088,(R Z5779 u120 120),Z1088,Z1088⟩,⟨(R u48 Z2032 48),Z7665,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u124 (R Z3101 u123 123) 124),Z4274⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4766 u14 14) u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1310 u30 30),Z6594,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u109 Z2339 109),(R (R Z7831 u64 64) u111 111),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3531⟩,⟨⟨Z490,(R (R Z4870 u14 14) u78 78),Z490,Z490⟩,⟨(R u32 Z1562 32),(R Z6991 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R Z2715 u120 120),Z3823⟩,⟨⟨Z938,(R Z5386 u120 120),Z938,Z938⟩,⟨(R u68 Z1853 68),(R Z7511 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2920 57),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨Z1120,Z6070,Z1120,Z1120⟩,⟨(R u121 Z2117 121),(R (R Z7694 u30 30) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3203,(R (R Z4354 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R Z6254 u30 30),Z1154,Z1154⟩,⟨Z2164,(R Z7729 u64 64),Z2164,Z2164⟩,Z3337⟩,⟨⟨(R Z275 u78 78),(R (R Z4794 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1346,(R Z6670 u64 64),Z1346,Z1346⟩,(R u48 (R u16 Z2463 16) 48),Z3613⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4965 u15 15) u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),(R Z7117 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2751 117),Z3877⟩,⟨⟨(R u4 Z990 4),(R (R Z5504 u91 91) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1942,Z7582,Z1942,Z1942⟩,(R u124 (R u121 Z2973 121) 124),Z4122⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4718 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u32 Z1184 32),Z6425,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2189,(R (R Z7763 u30 30) u111 111),Z2189,Z2189⟩,Z3384⟩,⟨⟨Z330,(R (R Z4816 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1469 u30 30),(R Z6819 u30 30),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2585,Z3680⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5161 u120 120),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R Z1764 u102 102),Z7159,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R (R Z2805 u102 102) u120 120),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u53 Z1043 53),(R Z5661 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2001,(R Z7643 u30 30),Z2001,Z2001⟩,(R u124 Z3089 124),Z4218⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4750 u14 14) u15 15) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z6510,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,(R Z7800 u111 111),Z2242,Z2242⟩,Z3443⟩,⟨⟨(R u65 Z424 65),(R (R Z4850 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1535,(R Z6883 u64 64),Z1535,Z1535⟩,(R Z2663 u123 123),Z3776⟩,⟨⟨Z895,(R Z5281 u120 120),Z895,Z895⟩,⟨Z1816,(R Z7292 u64 64),Z1816,Z1816⟩,(R u117 Z2847 117),(R (R Z4010 u14 14) u78 78)⟩,⟨⟨Z1104,(R Z5812 u120 120),Z1104,Z1104⟩,⟨(R u48 Z2044 48),(R Z7672 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 (R u53 Z3116 53) 57),Z4292⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4770 u14 14) u78 78),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1317,(R Z6618 u111 111),Z1317,Z1317⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7836 u64 64),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3540⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z4875 u14 14) u78 78),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1571,Z7010,Z1571,Z1571⟩,(R u53 Z2724 53),Z3829⟩,⟨⟨Z956,(R Z5421 u91 91),Z956,Z956⟩,⟨(R u68 Z1860 68),(R Z7525 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2927 57),(R (R Z4045 u14 14) u78 78)⟩,⟨⟨Z1124,Z6122,Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z7699,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3207 u125 125),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4408 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,Z6146,Z1129,Z1129⟩,⟨Z2143,Z7707,Z2143,Z2143⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z212 65),(R (R Z4778 u14 14) u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1326,(R Z6650 u64 64),Z1326,Z1326⟩,⟨(R u48 Z2362 48),(R Z7842 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3574⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4894 u14 14) u78 78) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7026 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u53 Z2735 53),Z3839⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5450 u91 91) u102 102) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1874 53),Z7546,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2942 121),(R Z4058 u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4574 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R Z6362 u30 30),Z1163,Z1163⟩,⟨Z2175,(R (R Z7747 u30 30) u64 64),Z2175,Z2175⟩,Z3353⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨Z1367,(R Z6686 u64 64),Z1367,Z1367⟩,(R u57 (R u53 Z2512 53) 57),Z3633⟩,⟨⟨(R u109 Z640 109),(R (R Z5017 u15 15) u120 120),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1712,Z7124,Z1712,Z1712⟩,(R u53 Z2756 53),Z3882⟩,⟨⟨(R u68 Z1008 68),(R Z5531 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z7601,Z1949,Z1949⟩,(R u121 Z2978 121),Z4150⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4735 u14 14) u15 15) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1205 u8 8),(R Z6454 u30 30),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2209,Z7782,Z2209,Z2209⟩,Z3413⟩,⟨⟨(R u68 Z373 68),(R (R Z4824 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1474,(R Z6838 u64 64),Z1474,Z1474⟩,Z2611,Z3712⟩,⟨⟨(R u1 Z814 1),(R Z5221 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z7220,Z1787,Z1787⟩,(R u53 Z2810 53),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),Z5715,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u111 111),(R Z7650 u30 30),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 Z3094 124),Z4248⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4756 u14 14) u78 78) u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1280 121),(R Z6546 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2278 124),(R Z7814 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3493⟩,⟨⟨Z436,(R (R Z4858 u14 14) u78 78),Z436,Z436⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6958 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2673,Z3786⟩,⟨⟨Z911,(R Z5325 u91 91),Z911,Z911⟩,⟨(R u4 Z1831 4),(R Z7397 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64),(R (R Z4015 u14 14) u78 78)⟩,⟨⟨Z1113,Z5958,Z1113,Z1113⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z7679 u111 111),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,(R (R Z3181 u30 30) u64 64),(R Z4314 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4470 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1136,Z6178,Z1136,Z1136⟩,⟨Z2151,Z7718,Z2151,Z2151⟩,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u65 Z219 65),(R (R Z4783 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1331,Z6657,Z1331,Z1331⟩,⟨(R u48 Z2406 48),(R (R Z7850 u64 64) u111 111),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3585⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1604 u91 91) u96 96),Z7047,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u117 Z2740 117),Z3861⟩,⟨⟨(R u4 Z978 4),(R Z5462 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7565 u64 64) u111 111),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,Z2946,(R Z4082 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4614,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1176,Z6379,Z1176,Z1176⟩,⟨Z2180,(R Z7755 u30 30),Z2180,Z2180⟩,Z3372⟩,⟨⟨Z315,(R (R (R Z4807 u14 14) u78 78) u91 91),Z315,Z315⟩,⟨(R u32 Z1399 32),(R Z6710 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3644⟩,⟨⟨(R Z646 u78 78),(R (R Z5052 u15 15) u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1735,(R (R Z7136 u30 30) u64 64),Z1735,Z1735⟩,(R u53 Z2760 53),Z3886⟩,⟨⟨(R u68 Z1015 68),Z5549,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R (R Z7631 u64 64) u111 111),Z1982,Z1982⟩,(R u121 Z2982 121),Z4182⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4740 u14 14) u15 15) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1231 u120 120),Z6474,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2219,(R Z7788 u111 111),Z2219,Z2219⟩,Z3420⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1495 u125 125),(R Z6868 u64 64),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2635,Z3729⟩,⟨⟨(R u65 Z851 65),Z5234,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z7251 u30 30),Z1802,Z1802⟩,(R u53 Z2820 53),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),(R Z5748 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),(R Z7657 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u124 Z3098 124),Z4258⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4762 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1296,(R (R Z6566 u30 30) u64 64),Z1296,Z1296⟩,⟨(R u109 Z2326 109),Z7819,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R (R Z4864 u14 14) u78 78) u120 120),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,⟨(R u32 Z1557 32),Z6977,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u124 Z2701 124),Z3801⟩,⟨⟨Z916,(R (R Z5359 u102 102) u120 120),Z916,Z916⟩,⟨(R u4 Z1838 4),Z7504,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2916 57),(R (R Z4030 u14 14) u78 78)⟩,⟨⟨Z1117,Z6006,Z1117,Z1117⟩,⟨(R u57 Z2086 57),(R (R Z7686 u64 64) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3198,(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1150,Z6206,Z1150,Z1150⟩,⟨Z2161,(R Z7722 u64 64),Z2161,Z2161⟩,(R u124 Z3291 124)⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R (R Z4789 u14 14) u78 78),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1338,(R Z6663 u111 111),Z1338,Z1338⟩,(R u48 Z2455 48),Z3594⟩,⟨⟨(R u68 Z587 68),(R (R Z4948 u15 15) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z7093,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u117 Z2745 117),Z3874⟩,⟨⟨(R u4 Z986 4),(R (R Z5477 u91 91) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1935,(R Z7575 u111 111),Z1935,Z1935⟩,(R u57 Z2954 57),(R (R Z4106 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4713 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1180,Z6406,Z1180,Z1180⟩,⟨Z2186,(R Z7759 u30 30),Z2186,Z2186⟩,Z3378⟩,⟨⟨Z327,(R (R (R Z4812 u14 14) u78 78) u91 91),Z327,Z327⟩,⟨(R u124 Z1436 124),Z6758,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2581,Z3672⟩,⟨⟨Z748,(R (R Z5134 u102 102) u120 120),Z748,Z748⟩,⟨(R Z1761 u102 102),Z7150,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2784 117),(R (R (R Z3976 u14 14) u15 15) u78 78)⟩,⟨⟨(R u53 Z1032 53),(R Z5582 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R Z7640 u111 111),Z1995,Z1995⟩,(R u57 Z3013 57),(R Z4206 u102 102)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4746 u14 14) u15 15) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,(R Z6491 u64 64),Z1235,Z1235⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7793 u64 64),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4847 u14 14) u78 78) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),(R Z6877 u64 64),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2658,Z3761⟩,⟨⟨Z882,Z5266,Z882,Z882⟩,⟨Z1813,Z7278,Z1813,Z1813⟩,(R u117 Z2844 117),(R (R Z4007 u14 14) u78 78)⟩,⟨⟨(R Z1098 u30 30),(R Z5784 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2033,(R Z7666 u64 64),Z2033,Z2033⟩,(R u124 (R Z3102 u123 123) 124),Z4278⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4767 u14 14) u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1311 u30 30),Z6602,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R Z7832 u64 64),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3536⟩,⟨⟨(R Z491 u78 78),(R (R Z4871 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1564,(R Z6995 u30 30),Z1564,Z1564⟩,(R u53 Z2721 53),Z3826⟩,⟨⟨Z940,(R Z5413 u120 120),Z940,Z940⟩,⟨(R u68 Z1854 68),Z7514,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2921 57),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨Z1121,Z6077,Z1121,Z1121⟩,⟨(R u121 Z2119 121),(R Z7695 u30 30),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3204,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4554,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1157,Z6262,Z1157,Z1157⟩,⟨Z2166,(R (R Z7731 u64 64) u111 111),Z2166,Z2166⟩,Z3339⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R (R Z4795 u14 14) u78 78) u120 120),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1349,(R Z6671 u64 64),Z1349,Z1349⟩,(R u48 (R u16 Z2467 16) 48),Z3614⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R Z4975 u15 15) u120 120),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u65 Z1694 65),(R Z7118 u30 30),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u117 Z2752 117) u125 125),Z3878⟩,⟨⟨(R u68 Z999 68),(R (R Z5505 u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1945,(R Z7585 u111 111),Z1945,Z1945⟩,(R u124 (R u121 Z2974 121) 124),Z4126⟩⟩,⟨⟨⟨Z88,(R Z4720 u120 120),Z88,Z88⟩,⟨Z1186,Z6442,Z1186,Z1186⟩,⟨Z2194,(R (R Z7765 u30 30) u64 64),Z2194,Z2194⟩,Z3385⟩,⟨⟨(R u68 Z361 68),(R (R Z4817 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u30 30),Z6823,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2599,Z3682⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5188 u120 120),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1765,(R Z7162 u64 64),Z1765,Z1765⟩,Z2806,(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5676 u102 102) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2007,(R Z7644 u30 30),Z2007,Z2007⟩,(R u124 Z3090 124),Z4230⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4751 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1268 121),Z6526,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2243 48),(R Z7802 u64 64),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3445⟩,⟨⟨(R u65 Z427 65),(R (R Z4853 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1544,(R Z6900 u64 64),Z1544,Z1544⟩,(R Z2665 u123 123),Z3778⟩,⟨⟨Z899,Z5283,Z899,Z899⟩,⟨Z1818,Z7337,Z1818,Z1818⟩,(R u117 Z2848 117),(R (R Z4011 u14 14) u78 78)⟩,⟨⟨Z1105,(R Z5858 u120 120),Z1105,Z1105⟩,⟨(R u48 Z2047 48),(R Z7675 u111 111),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 (R u53 Z3123 53) 57),Z4294⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1319,Z6622,Z1319,Z1319⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R Z7837 u111 111),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3550⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4889 u14 14) u78 78),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1593,(R Z7013 u111 111),Z1593,Z1593⟩,(R u53 Z2725 53),Z3830⟩,⟨⟨(R Z964 u91 91),(R Z5425 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z7526 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z2929 57),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨Z1125,(R Z6130 u30 30),Z1125,Z1125⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7702 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z3209 u125 125),Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,(R Z6158 u111 111),Z1130,Z1130⟩,⟨Z2145,Z7708,Z2145,Z2145⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z213 65),(R (R Z4779 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1328,Z6653,Z1328,Z1328⟩,⟨Z2365,(R Z7843 u111 111),Z2365,Z2365⟩,Z3575⟩,⟨⟨Z541,(R (R Z4896 u14 14) u78 78),Z541,Z541⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7030 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2736 53),Z3840⟩,⟨⟨Z970,(R (R Z5452 u91 91) u102 102),Z970,Z970⟩,⟨(R u117 Z1909 117),Z7553,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2943 121),(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4582,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1164,Z6370,Z1164,Z1164⟩,⟨Z2176,(R Z7748 u30 30),Z2176,Z2176⟩,Z3355⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R (R (R Z4802 u14 14) u78 78) u91 91),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨Z1394,Z6694,Z1394,Z1394⟩,(R u57 (R u53 Z2518 53) 57),Z3635⟩,⟨⟨(R u109 Z641 109),(R (R Z5025 u15 15) u120 120),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1723,Z7126,Z1723,Z1723⟩,(R u53 Z2757 53),Z3883⟩,⟨⟨(R u68 Z1010 68),(R Z5538 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1950,(R Z7620 u111 111),Z1950,Z1950⟩,(R u121 Z2979 121),Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R (R Z4736 u14 14) u15 15) u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1209,Z6462,Z1209,Z1209⟩,⟨Z2210,Z7783,Z2210,Z2210⟩,Z3415⟩,⟨⟨(R u68 Z379 68),(R (R Z4825 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R (R Z6847 u30 30) u64 64),Z1476,Z1476⟩,Z2613,Z3713⟩,⟨⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z7232,Z1788,Z1788⟩,(R u53 Z2817 53),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨(R u117 Z1064 117),(R Z5721 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2025 u111 111),(R (R Z7651 u30 30) u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 Z3095 124),Z4250⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4757 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1282 u91 91),(R Z6550 u30 30),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 Z2282 124),(R (R Z7816 u64 64) u111 111),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3495⟩,⟨⟨Z440,(R (R Z4859 u14 14) u78 78),Z440,Z440⟩,⟨Z1553,Z6965,Z1553,Z1553⟩,Z2678,Z3787⟩,⟨⟨Z913,(R Z5336 u120 120),Z913,Z913⟩,⟨(R u4 Z1834 4),Z7495,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z2883 u64 64),(R (R Z4026 u14 14) u78 78)⟩,⟨⟨Z1114,(R Z5990 u30 30),Z1114,Z1114⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7681 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R Z3182 u30 30) u64 64),(R (R Z4322 u91 91) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4498 u102 102) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z6182,Z1137,Z1137⟩,⟨Z2154,Z7719,Z2154,Z2154⟩,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z225,(R (R Z4785 u14 14) u78 78),Z225,Z225⟩,⟨Z1335,Z6658,Z1335,Z1335⟩,⟨(R u48 Z2407 48),(R (R Z7852 u64 64) u111 111),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3589⟩,⟨⟨(R u68 Z580 68),(R (R Z4903 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z7083,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,(R u117 Z2741 117),Z3866⟩,⟨⟨(R u4 Z980 4),(R (R Z5469 u91 91) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z7567,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u57 Z2951 57),(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4678 u120 120),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1177,Z6394,Z1177,Z1177⟩,⟨Z2183,(R (R Z7756 u30 30) u111 111),Z2183,Z2183⟩,Z3373⟩,⟨⟨Z316,(R (R (R Z4808 u14 14) u78 78) u91 91),Z316,Z316⟩,⟨(R u32 Z1405 32),Z6725,(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3645⟩,⟨⟨Z742,(R (R Z5053 u15 15) u120 120),Z742,Z742⟩,⟨Z1736,Z7137,Z1736,Z1736⟩,(R u53 Z2761 53),(R (R (R Z3973 u14 14) u15 15) u78 78)⟩,⟨⟨(R u68 Z1016 68),Z5550,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z7632 u64 64),Z1984,Z1984⟩,(R u57 Z3010 57),Z4190⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4741 u14 14) u15 15) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6486,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2224,(R Z7790 u64 64),Z2224,Z2224⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4843 u14 14) u78 78) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1496 u125 125),Z6870,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2639,Z3756⟩,⟨⟨(R u65 Z854 65),(R Z5247 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R Z7256 u30 30) u64 64),Z1803,Z1803⟩,(R u53 Z2821 53),(R (R (R Z4002 u14 14) u78 78) u102 102)⟩,⟨⟨Z1076,(R Z5757 u120 120),Z1076,Z1076⟩,⟨(R Z2029 u111 111),(R Z7659 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 (R Z3099 u123 123) 124),(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4763 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1302,Z6570,Z1302,Z1302⟩,⟨(R u109 Z2328 109),(R Z7820 u111 111),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3527⟩,⟨⟨(R Z487 u78 78),(R (R Z4866 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1558 32),(R Z6981 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u124 Z2706 124),Z3803⟩,⟨⟨Z917,(R Z5361 u102 102),Z917,Z917⟩,⟨(R u68 Z1848 68),Z7506,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2917 57),(R (R Z4031 u14 14) u78 78)⟩,⟨⟨Z1118,Z6010,Z1118,Z1118⟩,⟨(R u121 Z2112 121),(R Z7687 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3199,(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4538 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1151,Z6226,Z1151,Z1151⟩,⟨Z2162,Z7723,Z2162,Z2162⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R Z251 u8 8),(R (R Z4790 u14 14) u78 78),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨Z1339,Z6666,Z1339,Z1339⟩,(R u48 (R u16 Z2458 16) 48),Z3595⟩,⟨⟨(R u68 Z592 68),(R (R Z4952 u15 15) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R Z7108 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2747 117),Z3875⟩,⟨⟨(R u4 Z987 4),(R (R Z5495 u91 91) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z7576,Z1937,Z1937⟩,(R u57 Z2955 57),(R (R Z4108 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4714 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1181,Z6414,Z1181,Z1181⟩,⟨Z2187,(R (R Z7760 u30 30) u111 111),Z2187,Z2187⟩,Z3380⟩,⟨⟨Z328,(R (R (R Z4814 u14 14) u78 78) u102 102),Z328,Z328⟩,⟨(R (R Z1441 u91 91) u96 96),Z6800,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2582,Z3675⟩,⟨⟨(R Z752 u80 80),(R Z5136 u102 102),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1762,(R Z7151 u64 64),Z1762,Z1762⟩,(R u117 Z2786 117),(R (R Z3977 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R Z5657 u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z7641,Z1998,Z1998⟩,(R u57 Z3014 57),Z4210⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),(R Z6494 u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2240 u111 111) u123 123),(R (R Z7795 u64 64) u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3428⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4848 u14 14) u78 78) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1531,(R Z6880 u64 64),Z1531,Z1531⟩,(R Z2660 u123 123),Z3762⟩,⟨⟨Z885,(R Z5273 u120 120),Z885,Z885⟩,⟨Z1814,Z7279,Z1814,Z1814⟩,(R u117 Z2845 117),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R Z1100 u30 30),(R Z5803 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2035 48),Z7667,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u124 (R Z3103 u123 123) 124),Z4290⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4768 u14 14) u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1315,Z6606,Z1315,Z1315⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7833,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3538⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4872 u14 14) u78 78) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1566,(R (R Z7000 u30 30) u64 64),Z1566,Z1566⟩,(R u53 Z2722 53),Z3827⟩,⟨⟨Z941,(R Z5414 u120 120),Z941,Z941⟩,⟨(R u68 Z1857 68),Z7516,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2922 57),(R (R Z4042 u14 14) u78 78)⟩,⟨⟨Z1122,(R Z6098 u64 64),Z1122,Z1122⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z7696 u30 30) u64 64),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R Z3205 u125 125),(R Z4374 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,Z6350,Z1158,Z1158⟩,⟨Z2169,(R Z7735 u30 30),Z2169,Z2169⟩,Z3341⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4797 u14 14) u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1362,Z6674,Z1362,Z1362⟩,(R u48 (R u16 Z2469 16) 48),Z3615⟩,⟨⟨Z637,(R Z4978 u15 15),Z637,Z637⟩,⟨(R u65 Z1698 65),Z7120,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2753,Z3879⟩,⟨⟨(R u68 Z1002 68),(R Z5521 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1946,Z7586,Z1946,Z1946⟩,(R u124 (R u121 Z2975 121) 124),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4730,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1191 32),(R Z6446 u64 64),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2198,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2198,Z2198⟩,Z3386⟩,⟨⟨(R u68 Z366 68),(R (R Z4820 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1471 u30 30),Z6824,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2607,Z3683⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z5206,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1770,Z7168,Z1770,Z1770⟩,(R u53 Z2807 53),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z5696 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2009,(R Z7646 u30 30),Z2009,Z2009⟩,(R u124 Z3091 124),Z4234⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4752 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1270 121),(R Z6530 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2266 u12 12) u60 60),Z7804,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3488⟩,⟨⟨(R u65 Z428 65),(R (R Z4854 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6904,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2666,Z3780⟩,⟨⟨Z901,Z5301,Z901,Z901⟩,⟨(R u4 Z1822 4),(R Z7342 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2857 u120 120),(R (R Z4012 u14 14) u78 78)⟩,⟨⟨Z1107,(R Z5864 u120 120),Z1107,Z1107⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z7676,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,Z3158,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4773 u14 14) u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1320,(R Z6626 u64 64),Z1320,Z1320⟩,⟨Z2348,Z7838,Z2348,Z2348⟩,Z3566⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4890 u14 14) u78 78) u120 120),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1594,(R Z7015 u64 64),Z1594,Z1594⟩,(R u53 Z2726 53),Z3833⟩,⟨⟨Z966,(R (R Z5427 u91 91) u120 120),Z966,Z966⟩,⟨(R u68 Z1863 68),(R (R Z7530 u30 30) u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2932 121),(R (R Z4047 u14 14) u78 78)⟩,⟨⟨Z1126,Z6134,Z1126,Z1126⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7703,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3211,Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23852 ok23852)
