import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s17237 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8456421452) (lf 548869) (lf 548869)) (lf 3959873587) (lf 7449927727) (lf 9060319286)) (node (node (lf 1187857) (lf 82472767504396) (lf 1187857) (lf 1187857)) (lf 124258103099587) (lf 7986667575) (lf 9150395803058917769260)) (node (node (lf 1319057) (lf 6494001593950499291158) (lf 1319057) (lf 1319057)) (lf 16443449541) (lf 3277089) (lf 1135002771930955822)) (node (node (lf 3959791659) (lf 11811651632) (lf 3959791659) (lf 3959791659)) (lf 62129454243941) (lf 3457383) (lf 136347495383094))) (node (node (node (lf 565253) (lf 131948912312406) (lf 565253) (lf 565253)) (lf 134152768102564) (lf 132507057856721) (lf 9060483130)) (node (node (lf 11879456909) (lf 9529622542) (lf 11879456909) (lf 11879456909)) (lf 5973286983) (lf 1121530463204868280) (lf 1080958476085575724)) (node (node (lf 125906229436579) (lf 936831192039817238) (lf 125906229436579) (lf 125906229436579)) (lf 12691792317210438467608) (lf 3424567) (lf 9150666020136072118318)) (node (node (lf 97318390292621) (lf 114361557975096) (lf 97318390292621) (lf 97318390292621)) (lf 136904835916005) (lf 3449251) (lf 138546787385398))) (node (node (node (lf 598033) (lf 1080990361923141728) (lf 598033) (lf 598033)) (lf 11511308765289616048152) (lf 2007267) (lf 138547525812310)) (node (node (lf 10201784454) (lf 108861181181966) (lf 10201784454) (lf 10201784454)) (lf 15638143177) (lf 1720444884832141422) (lf 9150611975841031946284)) (node (node (lf 127004935774371) (lf 114359947362336) (lf 127004935774371) (lf 127004935774371)) (lf 1585320401054597152) (lf 3277117) (lf 1116991671687921716)) (node (node (lf 11142328842320922066958) (lf 13960200272) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 8855486620552901755048) (lf 3473791) (lf 125351037075514))) (node (node (node (lf 7379454317793767374980) (lf 9298240003512342544486) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 68723570860077) (lf 16712114357) (lf 1135039055815114757)) (node (node (lf 14563877015) (lf 104465953128468) (lf 14563877015) (lf 14563877015)) (lf 1958031) (lf 3244301) (lf 9297969756748374245422)) (node (node (lf 3825606697) (lf 828753597075750950) (lf 3825606697) (lf 3825606697)) (lf 9003074085041039229092) (lf 3227993) (lf 8855464075059188760628)) (node (node (lf 11216124826914795094032) (lf 127557845188696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 7584194637) (lf 95666571935790) (lf 1117018059967332410)))) (node (node (node (node (lf 155659) (lf 138546787385420) (lf 155659) (lf 155659)) (lf 33538930286629) (lf 16175194287) (lf 126450682740741)) (node (node (lf 5435957263) (lf 96766418878476) (lf 5435957263) (lf 5435957263)) (lf 15369543875) (lf 66527500640313) (lf 94563100704812)) (node (node (lf 11476967587) (lf 6789194535126662774806) (lf 11476967587) (lf 11476967587)) (lf 16376332484) (lf 3309861) (lf 1135002771931103278)) (node (node (lf 11745468587) (lf 936845485690978352) (lf 11745468587) (lf 11745468587)) (lf 62129454243913) (lf 3457387) (lf 125351037075510))) (node (node (node (lf 1105927) (lf 1080990361923141718) (lf 1105927) (lf 1105927)) (lf 11437512781245968695318) (lf 1085498367919587504) (lf 138547525812282)) (node (node (lf 14027202705) (lf 87970459942926) (lf 14027202705) (lf 14027202705)) (lf 7047028805) (lf 2072701) (lf 94563771973676)) (node (node (lf 125906229502117) (lf 127553416003606) (lf 125906229502117) (lf 125906229502117)) (lf 16711884953) (lf 3178809) (lf 98959939256372)) (node (node (lf 130304007577741) (lf 1556540) (lf 130304007577741) (lf 130304007577741)) (lf 132506789404841) (lf 3219847) (lf 1135032458745249846))) (node (node (node (lf 1187975) (lf 1117024657037197408) (lf 1187975) (lf 1187975)) (lf 136901614280873) (lf 1859763) (lf 126452897726560)) (node (node (lf 1677910037) (lf 9530212366) (lf 1677910037) (lf 1677910037)) (lf 51132458688581) (lf 3162371) (lf 9298194935630231552044)) (node (node (lf 8486285992611741450374) (lf 91270471270436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1892579) (lf 3227973) (lf 1026919677798481972)) (node (node (lf 105015240155279) (lf 114362363281476) (lf 105015240155279) (lf 105015240155279)) (lf 892971) (lf 9060728837) (lf 138546787221562))) (node (node (node (lf 1155085) (lf 1117024657439916144) (lf 1155085) (lf 1155085)) (lf 1564846) (lf 2007269) (lf 1135043454599921784)) (node (node (lf 972878685320454294) (lf 12751175700) (lf 972878685320454294) (lf 972878685320454294)) (lf 62127843418185) (lf 3178773) (lf 95663954509870)) (node (node (lf 11879653543) (lf 11140562982) (lf 11879653543) (lf 11879653543)) (lf 1892455) (lf 3277149) (lf 9298194940028278063156)) (node (lf 11879702697) (lf 8389501005) (lf 1080959577141149742) (lf 1117019159478976570)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125352782102604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93091568025198314593337380) (lf 1974385) (lf 131950455947318)) (node (node (lf 3288604689) (lf 101164465455116) (lf 3288604689) (lf 3288604689)) (lf 56630687899719) (lf 13872496543862660726840) (lf 1080958476085542956)) (node (node (lf 12013887651) (lf 828744800982728726) (lf 12013887651) (lf 12013887651)) (lf 12618104419557713788998) (lf 3211569) (lf 1026916379263762478)) (node (node (lf 33538393350181) (lf 127555160834096) (lf 33538393350181) (lf 33538393350181)) (lf 66528037642341) (lf 3441009) (lf 8456339510))) (node (node (node (lf 581639) (lf 131949851967574) (lf 581639) (lf 581639)) (lf 31339772813337) (lf 974965) (lf 126452897726540)) (node (node (lf 1243006692703223812) (lf 8560081961807954444302) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 13490512069) (lf 14020088513050675216444) (lf 1026915279752052780)) (node (node (lf 8412526040113757855876) (lf 8560081971703559094304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 191323345518685) (lf 3309881) (lf 1080962874132054068)) (node (node (lf 1062946280693907596) (lf 114355383959612) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132506789388489) (lf 3441021) (lf 1135033558256894006))) (node (node (node (lf 1253509) (lf 136347898544224) (lf 1253509) (lf 1253509)) (lf 1116994424494424216) (lf 8121131109) (lf 138547525812320)) (node (node (lf 2214797333) (lf 828750296124751892) (lf 2214797333) (lf 2214797333)) (lf 51132458639373) (lf 3383707) (lf 1116987274044571692)) (node (node (lf 1384489) (lf 11006345252) (lf 1384489) (lf 1384489)) (lf 57731139018789) (lf 3260743) (lf 1135006070465986612)) (node (node (lf 8781442908838841073806) (lf 114362497499206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1958125) (lf 94567060389932) (lf 138546787303482))) (node (node (node (lf 11611021453) (lf 15234940950) (lf 11611021453) (lf 11611021453)) (lf 12416589985) (lf 8121147495) (lf 8855220876281263800364)) (node (node (lf 19193397270) (lf 13959299092) (lf 19193397270) (lf 19193397270)) (lf 62128917192777) (lf 3293461) (lf 1116988373153005614)) (node (node (lf 12416524453) (lf 118758396592166) (lf 12416524453) (lf 12416524453)) (lf 108203214782563297027211302) (lf 3490145) (lf 9298276004821570879540)) (node (lf 11879686289) (lf 16175177901) (lf 98964972601396) (lf 1135039055815114810)))) (node (node (node (node (lf 106663500628100) (lf 131949851967564) (lf 106663500628100) (lf 106663500628100)) (lf 101167217918116) (lf 13577312605488510992432) (lf 138547525812278)) (node (node (lf 10805715087) (lf 114358605185036) (lf 10805715087) (lf 10805715087)) (lf 1035937878814244998) (lf 1121531563521933496) (lf 94563771826220)) (node (node (lf 88255274378863047984037892) (lf 104463671722006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526963769431) (lf 3375413) (lf 95665968119854)) (node (node (lf 59927477723173) (lf 7674728341350577111096) (lf 59927477723173) (lf 59927477723173)) (lf 66528037642281) (lf 3252619) (lf 138546787303478))) (node (node (node (lf 1630343) (lf 1080989262411497568) (lf 1630343) (lf 1630343)) (lf 11511025036863824265240) (lf 974899) (lf 9060728908)) (node (node (lf 5838675991) (lf 78071500079118) (lf 5838675991) (lf 5838675991)) (lf 14564270277) (lf 2072820) (lf 1116987273641721900)) (node (node (lf 56628540137507) (lf 10737909792) (lf 56628540137507) (lf 56628540137507)) (lf 53332287299617) (lf 3473723) (lf 98961147248692)) (node (node (lf 26941189316623) (lf 753724) (lf 26941189316623) (lf 26941189316623)) (lf 136905372803273) (lf 3359103) (lf 1135043453861691446))) (node (node (node (lf 1646737) (lf 9150666049822886068324) (lf 1646737) (lf 1646737)) (lf 11585104750433446281258) (lf 7852564533) (lf 1135033558995271782)) (node (node (lf 5972959257) (lf 1044925280483049492) (lf 5972959257) (lf 5972959257)) (lf 1958097) (lf 3260681) (lf 810743595539005486)) (node (node (lf 7046766631) (lf 118758262374436) (lf 7046766631) (lf 7046766631)) (lf 130307766132933) (lf 3260753) (lf 1080962874132398132)) (node (node (lf 62125695688749) (lf 1044949469739319376) (lf 62125695688749) (lf 62125695688749)) (lf 130857723248810) (lf 1080958477629521964) (lf 136347495694394))) (node (node (node (lf 3154239499) (lf 15570108515) (lf 3154239499) (lf 3154239499)) (lf 12752126112) (lf 8523800663) (lf 810742496698466348)) (node (node (lf 6509830169) (lf 87970996813846) (lf 6509830169) (lf 6509830169)) (lf 16174948497) (lf 3490079) (lf 95663954542638)) (node (node (lf 15637881001) (lf 828759094633889840) (lf 15637881001) (lf 15637881001)) (lf 9076870068535266394310) (lf 3424613) (lf 6442926134)) (node (lf 16174686353) (lf 1957999) (lf 98965106982964) (lf 138546921832506))))) (node (node (node (node (node (lf 90119) (lf 125351037239372) (lf 90119) (lf 90119)) (lf 12148170915) (lf 8523735087) (lf 9060401206)) (node (node (lf 1140973581) (lf 87970325725196) (lf 1140973581) (lf 1140973581)) (lf 1613893) (lf 16712130791) (lf 9297969755648862617644)) (node (node (lf 1335331) (lf 747680005542428694) (lf 1335331) (lf 1335331)) (lf 16376332484) (lf 3195173) (lf 95665967808558)) (node (node (lf 3959808043) (lf 12752126000) (lf 3959808043) (lf 3959808043)) (lf 66527500755045) (lf 3260777) (lf 138546787074102))) (node (node (node (lf 1155205) (lf 138546787385430) (lf 1155205) (lf 1155205)) (lf 31339772796967) (lf 132507057856689) (lf 126452763508794)) (node (node (lf 14026940557) (lf 82472901722126) (lf 14026940557) (lf 14026940557)) (lf 7047028807) (lf 1024123) (lf 1116987273641410604)) (node (node (lf 99517413531813) (lf 114359276273686) (lf 99517413531813) (lf 99517413531813)) (lf 12691900403601495359512) (lf 3473719) (lf 9298239972726016966702)) (node (node (lf 95119232770189) (lf 118759604551736) (lf 95119232770189) (lf 95119232770189)) (lf 128108608659657) (lf 3473785) (lf 8456503350))) (node (node (node (lf 598041) (lf 1117019159478976608) (lf 598041) (lf 598041)) (lf 12416622761) (lf 2007219) (lf 9060728918)) (node (node (lf 10201784454) (lf 936826793993306126) (lf 10201784454) (lf 10201784454)) (lf 5167996995) (lf 210015244730486) (lf 9298185928430976794668)) (node (node (lf 127005338443943) (lf 118757993938976) (lf 127005338443943) (lf 127005338443943)) (lf 827491) (lf 3350935) (lf 1135006070465839156)) (node (node (lf 97318524510375) (lf 14497071192) (lf 97318524510375) (lf 97318524510375)) (lf 9150666052579047833768) (lf 3506559) (lf 126450682921018))) (node (node (node (lf 1006739467) (lf 1080990362862747750) (lf 1006739467) (lf 1006739467)) (lf 68723570810925) (lf 16980549861) (lf 1135039055815114759)) (node (node (lf 12416458905) (lf 101161244229652) (lf 12416458905) (lf 12416458905)) (lf 130855843971214) (lf 3260685) (lf 810743598894448686)) (node (node (lf 7046832169) (lf 8560118003799113007142) (lf 7046832169) (lf 7046832169)) (lf 8707908163813707907236) (lf 3277145) (lf 9150611980239078457396)) (node (node (lf 11216124826914660876304) (lf 15570108508) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 8389501029) (lf 95666572017710) (lf 1135032458745249850)))) (node (node (node (node (lf 286731) (lf 1035953265466703948) (lf 286731) (lf 286731)) (lf 33538930286613) (lf 1958119) (lf 131948911968261)) (node (node (lf 2214731789) (lf 7231952416195958210572) (lf 2214731789) (lf 2214731789)) (lf 15369576645) (lf 13872496543863466164312) (lf 94563771793452)) (node (node (lf 12013838499) (lf 8560081966206000955414) (lf 12013838499) (lf 12013838499)) (lf 1999044) (lf 3162407) (lf 95665967956014)) (node (node (lf 11611234467) (lf 114361021104176) (lf 11611234467) (lf 11611234467)) (lf 62129454243881) (lf 3285391) (lf 131948912148534))) (node (node (node (lf 122887) (lf 1135033558256894038) (lf 122887) (lf 122887)) (lf 11437512780695877238806) (lf 1085498367919390896) (lf 8456192005)) (node (node (lf 1543675923) (lf 90169483231246) (lf 1543675923) (lf 1543675923)) (lf 5973352521) (lf 68726792364093) (lf 1026915279751970860)) (node (node (lf 6641602578041397330052) (lf 90170691190816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 136354006106264) (lf 3211577) (lf 98961147215924)) (node (node (lf 130303739076749) (lf 13153894460) (lf 130303739076749) (lf 130303739076749)) (lf 136904835915977) (lf 3375485) (lf 125352782102582))) (node (node (node (lf 1253511) (lf 1135039055815114848) (lf 1253511) (lf 1253511)) (lf 136901614280857) (lf 135256306630834) (lf 131950455947360)) (node (node (lf 2214797335) (lf 127552879132686) (lf 2214797335) (lf 2214797335)) (lf 51132727140421) (lf 3293443) (lf 9150666019036560490540)) (node (node (lf 1035920284480454790) (lf 96768029491236) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1859779) (lf 3260741) (lf 1035926877187440692)) (node (node (lf 105015105904783) (lf 13154091076) (lf 105015105904783) (lf 105015105904783)) (lf 909355) (lf 783720902222528556) (lf 8456339514))) (node (node (node (lf 9887652990688889487364) (lf 1135039055949430896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12819308721) (lf 16443547829) (lf 138546921832453)) (node (node (lf 1319053) (lf 491540) (lf 1319053) (lf 1319053)) (lf 62128917192781) (lf 3195157) (lf 1026916379263418414)) (node (node (lf 12416524455) (lf 12752044070) (lf 12416524455) (lf 12416524455)) (lf 57731273252903) (lf 3318163) (lf 9150666023434607001652)) (node (lf 11879702673) (lf 8389500973) (lf 1135002772669693998) (lf 1135033558256894010)))) (node (node (node (node (lf 1335431) (lf 1080990361923141708) (lf 1335431) (lf 1335431)) (lf 93091568007182266614972436) (lf 62129856716849) (lf 136347495350277)) (node (node (lf 5436088337) (lf 9395732492) (lf 5436088337) (lf 5436088337)) (lf 56630687883331) (lf 136905775456473) (lf 1135001672419295276)) (node (node (lf 1351717) (lf 101165136543766) (lf 1351717) (lf 1351717)) (lf 12618104419557713788950) (lf 3244337) (lf 1080959575597514798)) (node (node (lf 26941055082509) (lf 104465953161272) (lf 26941055082509) (lf 26941055082509)) (lf 62129454227529) (lf 3457393) (lf 6443155510))) (node (node (node (lf 1171591) (lf 1135043453861691478) (lf 1171591) (lf 1171591)) (lf 66524279136309) (lf 958547) (lf 131950455947340)) (node (node (lf 10182836929063844724740) (lf 96766553096206) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 14564270279) (lf 14020088513050138345532) (lf 1135001672419557420)) (node (node (lf 1368103) (lf 96767761055776) (lf 1368103) (lf 1368103)) (lf 53332555800657) (lf 3359035) (lf 1116991671687888948)) (node (node (lf 1062946280693858444) (lf 13959299132) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 132506789388457) (lf 3473789) (lf 1117024657037197366))) (node (node (node (lf 1646725) (lf 138546921832544) (lf 1646725) (lf 1646725)) (lf 11585104750433446281258) (lf 8121131061) (lf 9060728928)) (node (node (lf 3825410069) (lf 10737680404) (lf 3825410069) (lf 3825410069)) (lf 100344827885064449117683724) (lf 3178761) (lf 1135001672554086444)) (node (node (lf 2751782949) (lf 12752027684) (lf 2751782949) (lf 2751782949)) (lf 107598678076773038304280644) (lf 3342663) (lf 98964502839348)) (node (node (lf 1450033) (lf 13288308806) (lf 1450033) (lf 1450033)) (lf 1941675) (lf 94566926254124) (lf 125351037239354))) (node (node (node (lf 94567664820356) (lf 15235153968) (lf 94567664820356) (lf 94567664820356)) (lf 104465954111648) (lf 8121147479) (lf 9297942734051098345516)) (node (node (lf 19193397262) (lf 14496235540) (lf 19193397262) (lf 19193397262)) (lf 12396644407632368042000) (lf 3326229) (lf 1135002771930923054)) (node (node (lf 15637749925) (lf 11140825126) (lf 15637749925) (lf 15637749925)) (lf 131407277777063) (lf 3514795) (lf 1116991672091082804)) (node (lf 16174686381) (lf 16980484325) (lf 98965106819124) (lf 131949851967546)))) (node (node (node (node (lf 106501) (lf 1135043453861691468) (lf 106501) (lf 106501)) (lf 134152768102578) (lf 13577312605488510795824) (lf 9060319290)) (node (node (lf 11879456911) (lf 9395994636) (lf 11879456911) (lf 11879456911)) (lf 1646665) (lf 1121531563521802424) (lf 94564442914860)) (node (node (lf 88255274414891845003001860) (lf 12751912982) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 66526426882073) (lf 3424565) (lf 8855464071760653877294)) (node (node (lf 90673421238059478307651620) (lf 882806688208945208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 108807751456828358694338600) (lf 3375481) (lf 125351037239350))) (node (node (node (lf 204807) (lf 1117018059967332448) (lf 204807) (lf 204807)) (lf 11511308765289750364184) (lf 679987) (lf 9060483158)) (node (node (lf 5838659603) (lf 9529950222) (lf 5838659603) (lf 5838659603)) (lf 15638012101) (lf 2072812) (lf 1135001672419639340)) (node (node (lf 56628540203047) (lf 12751994912) (lf 56628540203047) (lf 56628540203047)) (lf 1585320401323098192) (lf 3506491) (lf 98962489425972)) (node (node (lf 11142328842871013457958) (lf 15570108476) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 136905372803241) (lf 3383707) (lf 138546921832502))) (node (node (node (lf 1384601) (lf 9298240002412830916708) (lf 1384601) (lf 1384601)) (lf 1414197357163462698) (lf 16980582645) (lf 126452897923174)) (node (node (lf 5973155865) (lf 11006148628) (lf 5973155865) (lf 5973155865)) (lf 1712271) (lf 3293449) (lf 810743596881182766)) (node (node (lf 3288670245) (lf 6789194543922755797030) (lf 3288670245) (lf 3288670245)) (lf 130307766132901) (lf 3424599) (lf 1116991671688233012)) (node (node (lf 62125695688745) (lf 13959397456) (lf 62125695688745) (lf 62125695688745)) (lf 1941613) (lf 1135001673158066220) (lf 138546787385402))) (node (node (node (lf 9961448974183116652550) (lf 78074720927756) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12349472928) (lf 8523800631) (lf 810742497369554988)) (node (node (lf 6509830161) (lf 6789140491931134230550) (lf 6509830161) (lf 6509830161)) (lf 131955422724240) (lf 3522847) (lf 1026916379263451182)) (node (node (lf 8560118009301034123428) (lf 8560118009296671146032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9076870068535266394278) (lf 3457381) (lf 125351036928054)) (node (lf 8855234388183685070992) (lf 7584211047) (lf 1026919677798285319) (lf 131948912230476))))) (node (node (node (node (node (lf 155655) (lf 131948912312396) (lf 155655) (lf 155655)) (lf 12081062050) (lf 16175194343) (lf 6442893319)) (node (node (lf 2214731791) (lf 90169349013516) (lf 2214731791) (lf 2214731791)) (lf 11953832472922519257092) (lf 2039929) (lf 810742499382820908)) (node (node (lf 2617548835) (lf 7674593214670058078230) (lf 2617548835) (lf 2617548835)) (lf 1769668) (lf 3227941) (lf 1026916379263598638)) (node (node (lf 3154468875) (lf 107763951239216) (lf 3154468875) (lf 3154468875)) (lf 57731273498697) (lf 3309929) (lf 8456192054))) (node (node (node (lf 1351813) (lf 8456503382) (lf 1351813) (lf 1351813)) (lf 31339772698647) (lf 132506789224625) (lf 126452897726522)) (node (node (lf 11879587985) (lf 6493974567954688507918) (lf 11879587985) (lf 11879587985)) (lf 5436416069) (lf 1040507) (lf 1135001672419328044)) (node (node (lf 125905692598437) (lf 118757322850326) (lf 125905692598437) (lf 125905692598437)) (lf 12691900407449987383320) (lf 3506487) (lf 1080959576537169966)) (node (node (lf 97318390243469) (lf 127555697705016) (lf 97318390243469) (lf 97318390243469)) (lf 136905372803303) (lf 3539321) (lf 1080989262411497526))) (node (node (node (lf 598057) (lf 1135033558256894048) (lf 598057) (lf 598057)) (lf 12416622745) (lf 2023651) (lf 125353251864672)) (node (node (lf 1237126) (lf 114358739402766) (lf 1237126) (lf 1237126)) (lf 44535388921925) (lf 210015244730478) (lf 1026915281496997932)) (node (node (lf 127005338427555) (lf 10738171936) (lf 127005338427555) (lf 127005338427555)) (lf 843875) (lf 3547567) (lf 98964502691892)) (node (node (lf 105015240155303) (lf 1556572) (lf 105015240155303) (lf 105015240155303)) (lf 9150666052578913616040) (lf 3539327) (lf 131948912148538))) (node (node (node (lf 2885804043) (lf 9298276032309361573990) (lf 2885804043) (lf 2885804043)) (lf 1423171021246464044) (lf 2072821) (lf 1135039056553410672)) (node (node (lf 14563942553) (lf 1044936275599491092) (lf 14563942553) (lf 14563942553)) (lf 1712209) (lf 3162383) (lf 95661404373038)) (node (node (lf 7046897705) (lf 101166210285606) (lf 7046897705) (lf 7046897705)) (lf 9003056068993060733092) (lf 3342681) (lf 9298185932829023305780)) (node (lf 11879702701) (lf 7315693645) (lf 95666572099630) (lf 125352782102586)))) (node (node (node (node (lf 548875) (lf 1080989262411497548) (lf 548875) (lf 548875)) (lf 31339638464533) (lf 16040911023) (lf 131950321729590)) (node (node (lf 3288473613) (lf 7674674273965792755724) (lf 3288473613) (lf 3288473613)) (lf 1026930679425286276) (lf 13872496543863466164280) (lf 94564442882092)) (node (node (lf 11476983971) (lf 96767089967126) (lf 11476983971) (lf 11476983971)) (lf 48934106587159) (lf 3457325) (lf 1080959575597432878)) (node (node (lf 1417261) (lf 118759067680816) (lf 1417261) (lf 1417261)) (lf 66527500755017) (lf 3375473) (lf 136347495530550))) (node (node (node (lf 188423) (lf 1117024657037197398) (lf 188423) (lf 188423)) (lf 1515577) (lf 1085498367650955440) (lf 8456192007)) (node (node (lf 5570207763) (lf 91268994875406) (lf 5570207763) (lf 5570207763)) (lf 7047094345) (lf 14020088513050675347548) (lf 1135001672419475500)) (node (node (lf 8412490009117514285188) (lf 91270202834976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68725987057741) (lf 3227961) (lf 98962489393204)) (node (node (lf 792728653582860428) (lf 108857825738812) (lf 792728653582860428) (lf 792728653582860428)) (lf 136904835915945) (lf 3391869) (lf 1080990361923141686))) (node (node (node (lf 1384583) (lf 131949851967584) (lf 1384583) (lf 1384583)) (lf 16711622825) (lf 2007157) (lf 136348368306272)) (node (node (lf 3825410071) (lf 104463671148564) (lf 3825410071) (lf 3825410071)) (lf 44535388872717) (lf 3416479) (lf 9298239971626505338924)) (node (node (lf 1035923583082487942) (lf 855785095276462116) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1859747) (lf 3342661) (lf 1080962874132234292)) (node (node (lf 105015105872015) (lf 127556503011396) (lf 105015105872015) (lf 105015105872015)) (lf 614443) (lf 94566926090284) (lf 6443155514))) (node (node (node (lf 9887797105876965343236) (lf 1135043453995942008) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12819308705) (lf 2007221) (lf 138546921832455)) (node (node (lf 1310860) (lf 1556500) (lf 1310860) (lf 1310860)) (lf 53331750395921) (lf 3227925) (lf 1035923578652377134)) (node (node (lf 15637749927) (lf 936839988132839462) (lf 15637749927) (lf 15637749927)) (lf 108203214782563847118798918) (lf 3375457) (lf 9298239976024551850036)) (node (lf 16174686383) (lf 16175177957) (lf 95666572345390) (lf 126452293746746)))) (node (node (node (node (lf 1597575) (lf 1135033558256894028) (lf 1597575) (lf 1597575)) (lf 93091568025196665124454420) (lf 62129454063665) (lf 136347495350279)) (node (node (lf 5436219409) (lf 12751831052) (lf 5436219409) (lf 5436219409)) (lf 12027664485213765386246) (lf 136905775325369) (lf 94566456148012)) (node (node (lf 55528894341157) (lf 82469546590230) (lf 55528894341157) (lf 55528894341157)) (lf 12618104419557713690646) (lf 3260721) (lf 1116988373153349678)) (node (node (lf 33538393350157) (lf 12348522552) (lf 33538393350157) (lf 33538393350157)) (lf 66527500738633) (lf 3482023) (lf 126450683002934))) (node (node (node (lf 1237127) (lf 138546921832534) (lf 1237127) (lf 1237127)) (lf 66524279136297) (lf 958515) (lf 138546787221509)) (node (node (lf 1243022086067363844) (lf 828740402936217614) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 15638012103) (lf 16980541676) (lf 1026915279752134700)) (node (node (lf 56628003282983) (lf 101165807632416) (lf 56628003282983) (lf 56628003282983)) (lf 53332555800609) (lf 3391803) (lf 1135006070465806388)) (node (node (lf 1433647) (lf 118753430536252) (lf 1433647) (lf 1433647)) (lf 136904835899593) (lf 3506557) (lf 1135039055815114806))) (node (node (node (lf 1253521) (lf 8855473108646722584676) (lf 1253521) (lf 1253521)) (lf 1414197357230645298) (lf 8389566565) (lf 1135032459349426276)) (node (node (lf 5972893717) (lf 828752495148040212) (lf 5972893717) (lf 5972893717)) (lf 1712327) (lf 3211529) (lf 810743594062610478)) (node (node (lf 3288670247) (lf 7674728330355460833316) (lf 3288670247) (lf 3288670247)) (lf 107598678076773038304280612) (lf 3457357) (lf 1026919677798645812)) (node (node (lf 26941189365801) (lf 127556637229126) (lf 26941189365801) (lf 26941189365801)) (lf 1958115) (lf 94567060471852) (lf 126450683084858))) (node (node (node (lf 1171471) (lf 15235317828) (lf 1171471) (lf 1171471)) (lf 12752191664) (lf 8121147447) (lf 810742494550982700)) (node (node (lf 19193315342) (lf 753684) (lf 19193315342) (lf 19193315342)) (lf 12396716473473078722576) (lf 3162391) (lf 95662612365358)) (node (node (lf 12416589993) (lf 127554489745446) (lf 12416589993) (lf 12416589993)) (lf 128108608413863) (lf 3375461) (lf 1135006070600597556)) (node (lf 132503030833297) (lf 15906676909) (lf 98965106901044) (lf 1135043453861691450)))) (node (node (node (node (lf 172037) (lf 136347898544204) (lf 172037) (lf 172037)) (lf 1098979476296319140) (lf 132507192074449) (lf 9060401210)) (node (node (lf 14026940559) (lf 127552744914956) (lf 14026940559) (lf 14026940559)) (lf 4899528773) (lf 9187586568371679461560) (lf 1026915279751823404)) (node (node (lf 88255274414894044227608580) (lf 107762206408726) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 66526963769417) (lf 3359031) (lf 9298185929530488422446)) (node (node (lf 90673421238057828838834188) (lf 108863999754296) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 108807751488355205487591464) (lf 3408249) (lf 131948912312374))) (node (node (node (lf 335879) (lf 1135032458745249888) (lf 335879) (lf 335879)) (lf 94300641405253634983526424) (lf 111830139851395718072385586) (lf 126452897726550)) (node (node (lf 5838921751) (lf 12751847438) (lf 5838921751) (lf 5838921751)) (lf 14564335817) (lf 16980541676) (lf 94566456492076)) (node (node (lf 88858040197222780681601030) (lf 7674737335355692335136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1585320401323098144) (lf 3522875) (lf 1035926877187293236)) (node (node (lf 11142328842871013457934) (lf 13154893892) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 9150666052579048063176) (lf 3408255) (lf 5771984954))) (node (node (node (lf 1646745) (lf 1135032458879664228) (lf 1646745) (lf 1646745)) (lf 33539064504365) (lf 16712114405) (lf 1117024657909678192)) (node (node (lf 10805780631) (lf 11140382740) (lf 10805780631) (lf 10805780631)) (lf 1958087) (lf 3326217) (lf 8855247898978539700270)) (node (node (lf 3825541157) (lf 8560081975002093977638) (lf 3825541157) (lf 3825541157)) (lf 128108474179749) (lf 3490135) (lf 1135006070466150452)) (node (node (lf 62125695688721) (lf 127557308317776) (lf 62125695688721) (lf 62125695688721)) (lf 7584194661) (lf 810743599498428462) (lf 8456503354))) (node (node (node (lf 11745239183) (lf 9395404812) (lf 11745239183) (lf 11745239183)) (lf 4765294659) (lf 7986798679) (lf 8412526040109193527340)) (node (node (lf 1297089471455625232) (lf 738672806287671318) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 5839151171) (lf 3211553) (lf 1080959575597203502)) (node (node (lf 1400875) (lf 101166881374256) (lf 1400875) (lf 1400875)) (lf 9076870067985174806694) (lf 3359079) (lf 126450682773558)) (node (lf 3691421747) (lf 8523751535) (lf 1116991671687872519) (lf 136347495612492))))) (node (node (node (node (node (lf 548871) (lf 136347495694412) (lf 548871) (lf 548871)) (lf 1482805) (lf 1974511) (lf 9060483126)) (node (node (lf 3288473615) (lf 91268860657676) (lf 3288473615) (lf 3288473615)) (lf 11953940559313576148996) (lf 66528440295481) (lf 94561892745260)) (node (node (lf 11208532131) (lf 91269531746326) (lf 11208532131) (lf 11208532131)) (lf 1999064) (lf 3260709) (lf 1080959575597350958)) (node (node (lf 3959775243) (lf 108863462883376) (lf 3959775243) (lf 3959775243)) (lf 66528037642343) (lf 3391851) (lf 5771984950))) (node (node (node (lf 1613957) (lf 1135032458745249878) (lf 1613957) (lf 1613957)) (lf 11437512781245968695334) (lf 1085498367919587536) (lf 136348502523962)) (node (node (lf 14027071633) (lf 7674566188674247294990) (lf 14027071633) (lf 14027071633)) (lf 5973286981) (lf 1007675) (lf 94566456180780)) (node (node (lf 125906229469349) (lf 10067083286) (lf 125906229469349) (lf 125906229469349)) (lf 16711885001) (lf 3522871) (lf 9298276001523035996206)) (node (node (lf 130304007577765) (lf 12751437884) (lf 130304007577765) (lf 130304007577765)) (lf 132506789404873) (lf 3187075) (lf 1117018059967332406))) (node (node (node (lf 79791760605869320014184452) (lf 126452293746784) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 16711622837) (lf 2023603) (lf 125353386082400)) (node (node (lf 1253401) (lf 118756785979406) (lf 1253401) (lf 1253401)) (lf 51132727140427) (lf 1720444884832141422) (lf 8855473077860397006892)) (node (node (lf 783718705347707014) (lf 127554087092256) (lf 783718705347707014) (lf 783718705347707014)) (lf 1876195) (lf 3195205) (lf 98961818484788)) (node (node (lf 131403519221927) (lf 15570813032) (lf 131403519221927) (lf 131403519221927)) (lf 909421) (lf 9060139013) (lf 136347495530554))) (node (node (node (lf 5033287691) (lf 9298276037806919712880) (lf 5033287691) (lf 5033287691)) (lf 1423205656064065580) (lf 16980549813) (lf 131950456062064)) (node (node (lf 14564139161) (lf 12348489748) (lf 14564139161) (lf 14564139161)) (lf 53331750395977) (lf 3244303) (lf 95663283421230)) (node (node (lf 11342766245) (lf 91265639612454) (lf 11342766245) (lf 11342766245)) (lf 9003074083391570215076) (lf 3195229) (lf 8855473082258443518004)) (node (lf 132503030849709) (lf 7315693613) (lf 1035923580867362862) (lf 1080990361923141690)))) (node (node (node (node (lf 286739) (lf 1135032458745249868) (lf 286739) (lf 286739)) (lf 33538661720085) (lf 1958063) (lf 131948911968263)) (node (node (lf 5435957261) (lf 828739303424589836) (lf 5435957261) (lf 5435957261)) (lf 1630279) (lf 13872496543863466033208) (lf 1026915279751790636)) (node (node (lf 12013854883) (lf 828744798835245078) (lf 12013854883) (lf 12013854883)) (lf 48934106488855) (lf 3457327) (lf 1135002771931185198)) (node (node (lf 33538124898341) (lf 11811913776) (lf 33538124898341) (lf 33538124898341)) (lf 66527500754985) (lf 3408241) (lf 138546787221558))) (node (node (node (lf 319495) (lf 1135039055815114838) (lf 319495) (lf 319495)) (lf 31339772813353) (lf 1085497268139327664) (lf 9060401228)) (node (node (lf 10182836929063844724740) (lf 7674638246268285353998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7047159881) (lf 14020088513050675347516) (lf 94566456328236)) (node (node (lf 8412526037914533249156) (lf 7674638256163890004000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 191321466445900) (lf 3277113) (lf 1026919677798301748)) (node (node (lf 1062946280693907620) (lf 13288128572) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 136905372803301) (lf 3416479) (lf 1117019159478976566))) (node (node (node (lf 1646727) (lf 1135043453861691488) (lf 1646727) (lf 1646727)) (lf 16711622809) (lf 8389599349) (lf 136348502524000)) (node (node (lf 5972893719) (lf 10066509844) (lf 5972893719) (lf 5972893719)) (lf 51132727140365) (lf 3514795) (lf 9298276000423524368428)) (node (node (lf 1035923583015338118) (lf 104464610983972) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1876069) (lf 3162439) (lf 1116991671688069172)) (node (node (lf 131404458746023) (lf 936857580318883910) (lf 131404458746023) (lf 131404458746023)) (lf 109412288176133264657432618) (lf 94567060308012) (lf 131948912230458))) (node (node (node (lf 9887797121270329483268) (lf 15234875406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243169) (lf 8523817079) (lf 138547525828732)) (node (node (lf 2214780943) (lf 13288128532) (lf 2214780943) (lf 2214780943)) (lf 62127843418129) (lf 3277077) (lf 1080959575597170734)) (node (node (lf 11879653541) (lf 114360350015526) (lf 11879653541) (lf 11879653541)) (lf 108203214782563847118798886) (lf 3408225) (lf 1080962875072053300)) (node (lf 11879686313) (lf 16980517101) (lf 98959939239943) (lf 1117024657037197370)))) (node (node (node (node (lf 1597603) (lf 1117024657037197388) (lf 1597603) (lf 1597603)) (lf 101716973740197) (lf 13577312605488510992464) (lf 138546787041287)) (node (node (lf 9731956877) (lf 107761535320076) (lf 9731956877) (lf 9731956877)) (lf 12027736542807803314182) (lf 136904835801273) (lf 94563100737580)) (node (node (lf 88253503491431971867082756) (lf 10066821142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1777753) (lf 3309873) (lf 1135002771931267118)) (node (node (lf 33538124849165) (lf 12752191544) (lf 33538124849165) (lf 33538124849165)) (lf 66528037642313) (lf 3424627) (lf 131948912230454))) (node (node (node (lf 1368199) (lf 1035953265466703968) (lf 1368199) (lf 1368199)) (lf 66524279136281) (lf 974931) (lf 138546787221511)) (node (node (lf 3691192343) (lf 101164599672846) (lf 3691192343) (lf 3691192343)) (lf 14027399365) (lf 16980541676) (lf 1080958476085887020)) (node (node (lf 56628003266595) (lf 87967104729120) (lf 56628003266595) (lf 56628003266595)) (lf 53332555735073) (lf 3440955) (lf 98964502659124)) (node (node (lf 26941189349415) (lf 14496235580) (lf 26941189349415) (lf 26941189349415)) (lf 136904835899561) (lf 3539325) (lf 131949851967542))) (node (node (node (lf 1384593) (lf 9298194966416557129828) (lf 1384593) (lf 1384593)) (lf 1414197357230645290) (lf 8389566517) (lf 1135032459483644004)) (node (node (lf 3825475609) (lf 104464610787348) (lf 3825475609) (lf 3825475609)) (lf 16040730823) (lf 3227913) (lf 810743594331045934)) (node (node (lf 3825541159) (lf 114360215797796) (lf 3825541159) (lf 3825541159)) (lf 107598678076771388835266596) (lf 3244369) (lf 1035926877187604532)) (node (node (lf 26941189365777) (lf 118761215164496) (lf 26941189365777) (lf 26941189365777)) (lf 1958059) (lf 1035922481355735084) (lf 131948912312378))) (node (node (node (lf 3154255887) (lf 13959454800) (lf 3154255887) (lf 3154255887)) (lf 12752191648) (lf 8523800679) (lf 810742496027377708)) (node (node (lf 1318945) (lf 15570108436) (lf 1318945) (lf 1318945)) (lf 16174948553) (lf 3211543) (lf 95663283453998)) (node (node (lf 15637815465) (lf 7674674293757002055728) (lf 15637815465) (lf 15637815465)) (lf 135805189808295) (lf 3391845) (lf 5100748854)) (node (lf 16174686377) (lf 16980484269) (lf 98962489376773) (lf 136347898544186)))) (node (node (node (node (lf 303109) (lf 138546921832524) (lf 303109) (lf 303109)) (lf 134152566751396) (lf 132507192074417) (lf 6442926085)) (node (node (lf 10805715085) (lf 104463134261262) (lf 10805715085) (lf 10805715085)) (lf 5436416071) (lf 1121531562716496056) (lf 1035922479140782124)) (node (node (lf 125905692565667) (lf 108861718052886) (lf 125905692565667) (lf 125905692565667)) (lf 66526963769369) (lf 3408183) (lf 8855473078959908634670)) (node (node (lf 97318390292645) (lf 936849883737489464) (lf 97318390292645) (lf 97318390292645)) (lf 132506789404901) (lf 3424633) (lf 136347495694390))) (node (node (node (lf 598023) (lf 125352782102624) (lf 598023) (lf 598023)) (lf 11511308765289750265880) (lf 2023669) (lf 131950455947350)) (node (node (lf 84023517546404981246148614) (lf 107761669537806) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 15638077641) (lf 1720444884832141422) (lf 8855464070661142249516)) (node (node (lf 88859811120685952419553286) (lf 108862389141536) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1585320401323032608) (lf 3244349) (lf 1080962874132086836)) (node (node (lf 11142328842871013425166) (lf 13289111622) (lf 11142328842871013425166) (lf 11142328842871013425166)) (lf 9150666052579048063144) (lf 3441023) (lf 6443073594))) (node (node (node (lf 1646761) (lf 9150666050922397696102) (lf 1646761) (lf 1646761)) (lf 68723570860085) (lf 2040053) (lf 1117024658043895920)) (node (node (lf 12416393367) (lf 11811553300) (lf 12416393367) (lf 12416393367)) (lf 1630351) (lf 3195149) (lf 9150395804158429397038)) (node (node (lf 7046766629) (lf 96768163708966) (lf 7046766629) (lf 7046766629)) (lf 9003074085041039229124) (lf 3211609) (lf 98964503003188)) (node (node (lf 11215841098488869093392) (lf 14496268376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8389533805) (lf 95666571788334) (lf 1035953265466703930))) (node (node (node (lf 95667176464518) (lf 6124994649384040972300) (lf 95667176464518) (lf 95667176464518)) (lf 13356277955) (lf 7986798647) (lf 8855247897879028072492)) (node (node (lf 1319065) (lf 90170020102166) (lf 1319065) (lf 1319065)) (lf 5839151123) (lf 3244321) (lf 1116988373153038382)) (node (node (lf 3154485291) (lf 96763197751344) (lf 3154485291) (lf 3154485291)) (lf 1908841) (lf 3424615) (lf 131948912001078)) (node (lf 3959857203) (lf 8523735143) (lf 1135006071204577332) (lf 138546787303500))))))
set_option maxRecDepth 524288 in
private def p17237 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ae0a688650186018404086e912be26444be890d005e0e641cb8387019a18243ca8047017613542d484eb0162237a374c8650f321ba41c384150dda06e445888c48dd31ba4485c1b9119622c604c827a8dd30cac373c6e713c20c6437448658e4e20ac06180e1155a10544d0848913ad20ae415883392be25f4112890c90571e6420a89a1044a248a393c975134a089406289288de705341e188330de6031455a46f38de61c9c3dc88650276257c3ccc975082a25ba379c0550de62ab407280e1157a1ec41c3890b126203bc03f88b08de720ac37987b1070e25d40dc8ab30f620e1c3cc8ab701ca09ea415caaf105602f45588ab381ba09ea558c27b01ca2aca557c0c5156120ce0a683c301862ad44198aaf157a1ec41c38990957b2aec1c3882b017a243255dc95d12f608944854ab590c21c8c3da8ab9105d20ce0618ab50e4e20cc3dc8865157304ec05e8906956b030c55a86f30f621e641c3897503720cac55bc92913c2232c18782df13a92ad6558882b017a0cac559c84506322492558c38712ea04ec38780bd12512abe39388330f722194480c0bd02762402556c991131a12244be4aab80e603b2554c3ff06dd2a9e019803703a129c61f381150335131e2008477098d128622f8a7083eb07d4323449f893e10fc250428185660ae41404aa588be112a097c04d002604ba323c4070c8d2a8e1a2840108fe2a8a52fca5f0b592a8e09d836e9463128c5184aa181a6289254fc45f06152a7622a83e31537128c2574a6586922992290c481017a168429082288a1b16542864a9992a223ac1068994952308b410c44b1894612c24fac18313e929961d28483152128c62578a3114c92a5e102844a952b0f5c2154a8f88be2a3a549c40708512a46202837a951f009c1854a8d868e11741d7835e8af716542bd4a6d8b32135c02342f585ea29b40234a8b8af216842d84a8981be018227ac5a709e929be5378046950f157c542c5a909d52a0e12f869a8d4f1a1412f86a6950313fc07e4a7f81c2030253ec5a10a41165e22c843d8b42165c21e45618b321582272c5a709c929ee23b83ff05c60a3c2638a3706d9137e2d484de94f302245124a7781ca02940304a7582ea091c0f9812a94e703dc13d4a718652126a323c2f908551916322864700c129be26c80b10b1613ba536c4d70b32155a282c5990a0929ae04e806094d3039c0304a6783f207dc03042578302098412b4a61894e15c252dc48114b5094e129874094bb16842ad425384a628ae52687708ec702a403047338a8a14f2129c77304a61a043a783f10ed60ff451584bf0b7216ec2d58a5d14c113062ca858084a71dcc39985bb0b56060413084a707b612bc218843508aa094c3b1853d07da15143b585c507fa1302399c2610a6606043998a35894e28d2532c5b90a661294260843904a5298e4f985aa94c3129c1ed84ad09661154130876307ea1a0252fc5af0add2976196875a94b702f41154a5987de12da52bc2bb00c10dce1b9804694ab13fc296c5990a5914c62b5853094a716241e74a5187e2291a266c4cd0b592916522855a949f0c5c18344c5894a1312526c465097115c623d84c2899f133c2b84a23808e288c1204a4b865a1d3a524c465060d291e20383d8948b16842df4a43894a12b451c8a41894a11dc1ff84c0947f0d141b84a3d82da059c1b04a37946e16fa1a6c34b069a00622aac5950aa916364f3858c94770ff425f4a39946216e251bc5a10afd28ae23d87328377131c51581ba946b08041294a338306080412d44bf894a12fa518c5bb0b5528be25284c7145606fa516c5950a1d28ae28785950b8128a60a3840d0295289e01b8147081a2822512c23f008e288e29783738b1613620e3c03706e6071c0a44221804a059c083812e843308642218220944300dc0b481c5028d287e27585a909f92876083812c943711b410d4a1984c227ba50bc34706960a3250ac16902ce06ba508c0371421284e0b082389423052c00b8298941f00e415a8060941b251c20a8940941709b413889828a0716a42814a0982ce00dc083814a940f00dc0b4814c8a9f169c2a74a0587e6118c25b4a03849a093c0304a01894a11ec26349ff857e01824f9c5bb0a6527b6252820108f6096c4fd84c090c71d9c19d4855868611641f389f290270d1c1af44d193da217c43184d10a6a21823b3c9e70ad91b1e05e80f08a6b116c25c44d1894a1f9c50084d10b5627fc2de84cd0a6a280c21a844d08ae11543b388550d8e204c25983c904a51b1e13086c70252091c1104a03902612c4256826104be0f8c363876710aa091c2308129044127fe25289fe940312942dc89ff898611e441449fd88ae0fac13184ae93ef12944fe49ef894a27dc26885ab13de14d426685bd13fb130c2628431078e12ba4f7c255086a27ba4fdc5bd13f316bc29a49f7894a14cc2dc82550872130a4fac1ff04a527b64f687e693e704541ab44bd88ce12f24f8c3f7077d27b6431846f094a130c2de84cd0a6a27b44308465097a0fdc363818104b608043d649ed93da204e196881293df095c1e484ae93db218c23784a513da16ac26885b9098527b62278863094a12b41f4881293d70aec1e14587894a100c0bf84c1079e16f42d7858693d3113c1f484ae93cf16ec2dc49e5848e086a1dfc46509790ef61de805f077d) (ReplayFast.packedGroup 6 0x1edc26385bf0b42156c23e860f0c16121424f831709d60c544be898b130e02e415682df06bd03ce2e085950b02143c2dc85bb0b560f6c1e8847d08020d142518371051e0b8c03a81c102fe1a441fa87a50f161154256832d0f3900463d686ef09461edc26385c10b2a16042dc85bb0b3611f420083450c1e182c1b68aa9026a00443d9844f09160c6c187831902f5004625187ad068a1bbc3db83d108fa100426385c10b2a160453d8075155204dc09a836d0526143c307860b090a03cc4be890d037a02e405d81850022132c298823e81e7182c30787ad08fa1bbc20084a30f6e131c2e085950b020d141b68291155204d424282f507a229ec2c485b90b7616ac2ba83db036e0f3c07980570f3a025c1e0878b07ea0d6c1968691096605360ca8191110903ce251860d00c20edc3d2845506a615fc25640af8f5a1e5c23e86ef08020d143da80af0f6e29042e085c30b2a15cc2c084f901e60dc40a682dd130d053637781b909b103ce06187ad0f2e03cc0ee86ef0f6e29042e085950a1e1214200860f0c160a8c1b5814d12fa24340df816501720ba20a6c0c30f5a1e5c07981dd06d60a8c242860f0c16058c1c48057029a1b9c4b2438981861eb43cb80f303ba058c1b582a30dde1edc52085c10b2a143c24284010c1a01841c48087054612143cb860f0c160e2c4898a2501a6233a1c5c0b9144a09a44cb43898dde07040bf869107ae183c30581db142a02544b741dd8dde1edc52085c10b2a1604242847d08020d14307860b06da2aa4148813503ba25f448680b905c20d7e45982e980ee28920eec60b0c1e121437787b7068a29042e085950b0211f4554813508020db414882f50c1a06e40db85ad0f4a0edc030808103b70b8445b8613114503ce1ea87ad0f2e11f43778401068a183c30580c30f66113c3db8a410b7217042dd85950b361604079836d0916123455480db061e0c6409a817b92460ba448640f38f5a1bbc3db8a410b8615cc27c85bf0b42156c2dc85bb0b561ecc079817b029a0e220bdc7b30f5a0e0c3d2837f0a66049a079c7b30f5a0e3c1c6837f0f2e11f4099836b03ba06e41af8489062a02e407981da824f128c0bd8127024a1822057c7ad0f2e11f43778401068a1ed4307860b01860e2c05784850f6e29042e085950b022aa41b68135052218544be898b121a02e451280810112104a30ac0c30c16183c3cb84850dde1edc1a2847d148217042ca8581155204d4200836d05220bd4251860d036e16b43d283b700c20d144588a7a8c131a444fe87308b5b29042e085950b1216e42dd8575068a128c1f1845506a6290c1e7857f85921e2a17ac9dd134a264430a8928815f0e2c3d6879708fa1bbc20083450f6a128c30687b3015e113c02b85ad05ea0dbc2bf85a10b7e29043db45ad8f661e5c195879d0632263217ac7b30f5a1e5c23e86ef08020d1406181b905ea1edc26385b90b8216ec2ca859b0b02122c187836c87171ed41c585ad0dd2257c43986088dd312143cb860f0c16030c0b186e900ae02040a6896f12ca241c15686128dd31eb43cb847d0dde10041a284a30f6e131c2e085950b020dc4147807f05c51b9e4b789070c2b0254309c0b9144918260a7810d07b11326264801085d3025417445ad871618343d980af06561eb41c187a5068e16b4244853312e116b61a389650a6711a451e438b8f5a1ed4307860b018605641b5838b090a13ac4be898b121a261c06682ad05be29e445944eb8f5a1bbc25181b90f6e131c2e1857309f2136613d80f381ee03ca257c45f09310e2e3d686ef02660dfc3da84a30c1a1ecc057838302f61e9409381250e620e2c34842f580fe228a0edc4af012202544a040af87861bcc057814d018601840ed84d905ea264226cc85f0f661c84480882c85eb030c0a683c3106607763d683830f4a0d1c4af836b05ea261a0edc0c3029a076c42f87b30e422ae441641db83ba030c0a681db0dde0e2426bc7ad071a1e5c0b1808106d606e41af848909d612bc06b80b911f112be307860b008e135c26c85990b16144c29784ae89d7026419588c6895f128c0f18239071727f413185ab0b7614cc4fa877e86bf22dc16f899c83b70774061814d07860e241c5871f03b60e0c1b5891310e21c6c48f823305321b7413f846b06bd0e2e09d81b9105202f445888a287132594244832b12e10bd6234829904fe0d7a0eec14d07860774377890b12e90ba614f82f483bb05341e1872683b702f438640af829a02bc1748055018e12bc37887af0c2618540ed899107120e2c4c5807f018a22cc04484ea83b71e640ee81db0372182420a8389144a2682257c0c5095d0ba6057814d0186018404084af0de21ebc309861505d226441c4838b09d725f4275890c85d3030c25786150c261ebc04081db05d210541c489a1124613ae0668a2485d3030c30a8613010227744d28929019a2894174878c895f12bc4158aba895f1e6441589a5044a24a2057c14d09d601540578aad01ca0384499890d01de104e03f88b2815f01544328799082603140574413870e105437681b900fe2312057c155005e031c02a83df10f227744d2892908260254373831711ee02ac05786e90dd902be00e844f094611c424585a30b3a16542d785810b5a0db4257829f0416011c0578a8509a91b9e02a86e70dd306e4304c07f1195)) (q (ReplayFast.packedGroup 6 0x11f651c8a9a88c710340db444583fe097c200ca9b14c609521f9c16d07890e3e0ad82c283df0a14251804680230b243d6879d00221ecc22787b7148216f426681ee870b01fc17140118f3a00443d683270f6e29042de84cd0f1606f422b84550e621e941da8247093d0db64a1893f061e23e2162c45f064e126a0f8c4cd0b3904be06f80c0802300443d6879d0f6e29042de84cd03e20db409741f18f5a29042de84cd0b7e132423b822d0f660dbc3d281f105890dbe228838309190db6123873108ae07ba1a2c38f06f10c464a38943091224d2161c379071e0782008c7ad0f2e00443d987b707fe29042e085bf0b7a130426484cd06221ed450280c505850c460f8879c859329343da40118f3a004402d87b705921ed422d84b507e60f0416ec329093d0b263d68a410b7a133422f84a1088e1e2c0de845704361cc2161c7b30f5a1e941de845107060db20edc1eb03d20182008c79d0f2e00443d9832b0632076c3db82c3058b28143da42c38f3a1eb452085bd099a07c622781ef837a1e2a0edc7b30f5a1e941de838313c1004600881db025d078e0ff825a83b7103c3ce87ad0f6e29042de84cd0f160cb41f481bd06c211543d2834703c60f641fa81da83c706240edc2c90d2106f619683e906c504be29a87b48023004416a82db0f3a0b9437787ad01821e5c3db84c70b86133c134891b117a26fc077830f068101de0f881ef00c1019e1bc838f03c50046008812f0f6a281c3d6879701821bbc20087b7094a131c2e085bf0982132403387b306220b1425b844d08c6151c1b640678dde1edc26385bf14ba170451681d30f2e11f40608401068a182c307845b06de12dc09b813507a20f6c1f983f70f4a1e2c348817f0b0e15240de8067058601dc171853d051e0dfc1c2849f0a860c5c18a412f8022076c188812f0f650b26130877e858f060c12d412f889e281c3d6879708fa03043778401068a1edc26385c10b7e0dbc51684c109920db41c1836b0f4a111416e82990a8a005c09783f507b61a443c58a430b0e0b1c16489c8825f0d1c409812f08d605bc1ec819f0255111637789bf123e152413788c101de24fa1b6c47d06da122c1878928862305dc1e141db83b612140088a070f5a1e5c23e80c10dde10043db84c70b8216fc51684c114ba0c441bf849f062e0dbc1b58135062a02e42998545153d0c4637783d108fa10041b6828f0a920b8a0edc4850022281c0e987ad0f2e11f406086ef08021edc26385c10b7e28b452e81db06fe127c18b836f06d604dc09a8311062a0bf405c85330a8a0dfc3db84c70b8228b43cb84010c16183c22f8499088a0b741ec881302fa1e940de838500f201dc2a145338dde182c30789d1133a26fc156826f0a9224fc512808511810dbe0e9896b0a66241c13780ef1259076e37787b70f5a131c2e084c100221e5c23e8401068a0dbc1b68137026a0a4414981db0a9a01fc29e454d8f6e0d1404d853c83b71e5c06086ef0c16183c17081db1252277446580b90176022403c837c83b71834308817700c2020437784850f2e0304305860f03b601e42a182691235152e03b837c8a93074c308860d00ea026c0de806102fe07bc348454584fe0a62008c61100221eb437787b7094a131c2e08545058a0efa2a3c3830f490b163d9857b0f5a10041a283db07e60fdc1de87a50f161a44228838302fe0d4c26982c9058a27622a2c6110a6a00422a1c0b901760df61be83668a7b129453d41bb894a06ea299c403145d149e0128a74898f1294263451d894e27d212bc4a704ad146e252857086a70d0c1a9436d868a0db208cc01f0231046e00f811a822f007c08b428580420a12143c021050d01ae00d806a80db006c036406f803601ba05fc02d017d02ce00e80b280f700ac03d413d805e04f205ac01d0169047600f811c827f00bc09f40b1803a02c214bc031052d0a56018829489871294261436f868a0dba28bc5af0aed14562dd857c8a1f16ec28e450b8b16152a283c58b0a0d138e2c584e28a13162c2c144fb8b16145227cc58b0ab113b62c5855089d716642a444dd8b3213b226dc5450a4d13662a284fa89af15cc2ae44d58ae613e2269c59514a5132e2ca8592899316842cf44b38b42146a256c5a10af1128e2a1854c8827150c2b243d58a86154a1e7c56b0b090e3e2b58516871b15ac284438b8b52159a1c4c5a90a8d0df62d384c886f7169c285404789ba011a1bcc4db008d0dc626a804686cf134c02343658a7a15142e284be84b7129c12d4255894e095212cc4a704b10d8e25184ac86c3128c259435f894627a21aac34306a90d5e1a1835683eb0fc40fa428186960a021adc03514fd071e0b481c68637059c51342f5806e28a2174c1671439051e01b8146829300dc0a4414b806e052a0a7c037029d0a6601c8298825b0094096428d86920df2062c035018901fe019807e80e7008c03940c1806a03020eec34706c107061a38364837f0d241bd41b786920de2095c025025504c60128130830b009c146417b894627f2097c34706c5049e1a3836681e7009409740c387da2a32057c027142d00463da80af07b61eb43cb847d068a128c377860d01861edc26385b90b7616ac008837f01e604cc0bd87b3089e0e0c25687a507ea049c3c5869100c2161c26b82c7131505ee3d6836b02b20dfc3cb86ef0946) (ReplayFast.packedGroup 6 0x1e5e0ae887288e305e43cb436f88e20dba1acc2bf06b11c7e0b9871e945f05b4517461182a618422d1c3dd0b451bbe04186ee8c1f05bc307461581121852309c0950c2528ce2538a328e43025c390490182ce2402002c02b0009049e23581268637041c18d42e9804a0ba2558c365146914f629e8a0088fb11f45004aaf83ce167a258c7330b6e12c2556c9f304b11bb61e383c90dd929a60ba8a6895530afc212817707892a7e22e81dc80f7003403d44eb881e0b8a142c0db14d9001e01084eb14da001c1424a8d813601fa543c20d0169010e14d82fa80830f441eb81ae8017010c020800a8147009c0518061150300540c24a7f81ca029c3734a7b814601ca2c3c1770b0d12e605382fa88cf005c096405580b2015222dc4b90976116c233825289b31b1c26c85c5140129e62d9857b06ad29d651d87678ece0d02539c51b0d8e13542e14a6f87be221252bc44f085d294e0c189ec8e4f03243934a4387da0772036c2cf00c6020c03641a383460f6251ec2b300c11cc610682408de713c40d9c531048106b60d683d30365157e15d873086470c8c379855e945f0dd40a54a2d84fa0a52514c17900c1289e01382b900c128961d783ed0851287627e80fc942f0b2c142422189be0882509c0d30416284c419c83301692856168806c9423120c14c4119806209f40f7400b808a064c00581190a0a141c27084ef00d600240584a07881606fa4ffc01d14dd21be00e80d5055629ba420c27d06d60a5a3dbc023013e0182390c40f00fd016e02d805d06ea0f0a38fc2bb0e410de61bc8531047117f606a80b1150e0c82276c153020a046a000c4ed06e6000414a4587815227fa2b1c021054e0dca284c2cd011e01ba059c20b01a602ca007c00f022d0e6e107861086ef025c03f434586e61224297824081c303841b84221950a1c7a070ca850169037e1ee884081bb0adc05182fa807f0d140ef403d87fa11bc25f403b88d6161a002c02d114600c401788c1115a03841ba837701be00140978498800b00141ad88c6800b00ec1a78005005e22b43db88b700622304070837511960da401f803d09120e6c284856301ba030201dc005005e22b43db88b700622304070837511960884455835b0076231a1a8c10f0409037e01888c1005e22b4070837511960ddc002886f0886117c23487b7044222dc45580df118e1e2c45f83511141038601788ad0062230450880c081bf117c01dc4890bfa08344504005805e22b401888c1000a030406f80e1142222dc46383750912232a002c207000a00ec06080dd114228542af40dd807600fc06e80e11152231c50383248bf70ac42c24351841a0d442fd4a15950a02ca508c05d00b62842503c03111820ce416a88c48b4711442d149fd813201fa1e7c3cf09e116062c085be93eb07cc214442f88fa12fa216c42f07a210b24f4c45b14b107c61b181f10915145628a85aa93cb29b454049e18722122a4ecc20906a9144604681df00d6137c288499d897e0f2c12c4591891a13242c8497185760612498c2eb082d24be0c0825892170dfc0e984189203041c0a3484187fa11bc1c88841097d229645285c08b1f04a41fa81ae8a2f145c2c746dd8dba16fa2d1c39106a514ce29985a29163279c25f48a589961062442c45704be2a6a43cc58d097d161e1fa85869083163420b44d189a22102439c20d022d21c605580b290cb0f042c583c490bf02cc11c88338a6213c2416c29d04fa02c42518284823f005c0c2807308d2047c415c3f503b920a6001806c8f6f037c0b58250883b108420e83d88f5f016c195405580aa0caa09ec00f02791eb621f83068947128c279479981ca0caa3cbc49707851e360bc82c1092e0f123c5c30108950d661ac81848eff025c039473186ba0612393c0ab0161124e249832a8e430d741e2471f81660024035400b80860104005800f00d61c3630480b08de31bc417d46f3950a02c21c6c38d09e11bc61cf81848ddf018c03d46ed897e1ba64fd82588dcf009c52b46dd8992123221cc43904b118560438085125d184e04980891149151615885448c23041408b460f834a04b2306c4551485182e1f5836089ef02cc54284f68c13138c27745bb88de130a2dcc1fd045116be05e82288b5b11bc2a441bb880606ea2d4c11508b20d5221ec1fd0879169e12f851c8b43100c262459f831206c22cec25f0db9166608a82108b2b04a410f45938276296a2a4c54906c5162e241828c8b1304a410c446188c2091c24d4587825207722c2c46d0611160e0c0826114691606264848e8aff080452d457d845a29ca2bcc44f037915de23089e48ae7080412a457188da0c1a2b5c05505f5159e06e80c08acb2a141b8412782520fd4093455d87920d5a2adc3f70969156618580e505720caa2a9c2890aa3080c00c453d8b7a13341b143db87c611541b1401187b6004423287b480231e741ed845f00221eca1edc79d0aa21ecc2ac80118f2e0c6422785530f6e1e5c23c801108160d2429e833d018a249c07788c9098627142de8269039613341ec83db06c515462a8855989721ed22a9c32d0f1515462a9879d0aa21e2a2a9c0110906115c22a87310f4a0e8412384988aa31edc3cb84790a9b06f42a4c5ab0a8f279c2614543948a0c4a29ec56f0ada13344f38363078e12fa299c57b06a512de1bf83170915))) (q (q (ReplayFast.packedGroup 6 0x13241758a750afa123a0d7c1e50312037c0ee8a4d0eca1d4457f876d07e206bc0898a61111617041a4857b0ed20e0c582446b83120794407858f0ea10f963b286e107ca1d4221ec4c9149d037e2278475087a123423a81dd089e2c4c581825f01be12dc235832d0b9e17342b8830b062e0a2453085bf09921572246c0df162612342278475087a11d40ee844f16262c0c12f80df096e0cb4355822b8456298225bc54d0ced12361f483e30d5508ae23685c10b7e15ec264857106160c5c141822a887b2ba41e4854881bf113c0ee84750a9a037c581825f090a10f401d8129024e15c415d8219048a0caa21ec30d14a61b62186c3f5068e2b7a109c03b096e15c206fc21308da11d422780df07c615c41858317050629842e085bf05df15ec264822b86ae123c0898a9084370fa42a440df8426037c22781dd08ea080410d81bd0b56279c4f984bf0796096a10dc46d08ea15c418b8ae90796060c25f85bf0992123c116821b0892203455d87048427037c581825f089e077423a822b07c6084c3a685f10be608d458a86d8846b0fc40c48b18845715343a44213865a152206fc47503ba113c29e80df065a0f7c109846d007a16f44fc85bf0992170426583fd08ea0804529825b02fa0cbc2b8830b062e0ae4245848f06fe0e1c116821b088e1c140c2880b04fe118a109c47503ba113c29e80df007a16f44fc832d1606097c1008a5304b61d240be834707ea222c36c40df807a16fc26480df066627820eeca4d08ea080425384d3082200f42df85bd096629f426484cd045608d41198453156a2b942468229091e0dfc1cc8397019e29bc35d883d07ea11a40ee88131012044c1458213015627fc2fe808105de0c3417d8877087908d6269803d0b7a27e45268201046a2c2c11a85d28abb123c1168551043508d652684d3007a17042bd85bf08ea08d43ae846d099215c45878317107a00ec094837f092308641168490846b134c227820108ea00f42df8a7d045608d41ef85bd13f213242e084cb07fa294c12d817d090a1574236832f0ae21c4418b830b03ca123c15c822d0f3209ea2aec75515e21b6a115c02f005a08aa197c03b1216163a11ac44f0a7a00f42df84c90b8215ec1fe8475114a2b0406f85a313c22b1c04a8237046a158c2b4832e89a7134c581884504be1d642368b130d6e113c23a857106160c5c28d82830b8216fc2bd84c9091e122c116837f043200ec0898ae90aba20e2422cb1703e6008c1f88845081206245538b19869a222a422c4d31606097c227847504d22c64236857106160c5c14182b9108a12fc2e085bf0af61324247848b045a0dfc10c82730076044c091810101fe19141f1835696332c5436d4b1789a62c0c12f85d39626113c23a867b08da15c418b8b170b8216fc2bd84c9091e08b410c821b0226080c236830b0506174c2ea801915d20a241e483570d692c5e25f884587962ba2269ca4d108a212a1f2c34307ca134a458c475046608a405e882e908b293423a8b1d0d7621141a38abb15d2060c38b4845949a2c7423a86bb07e222c42e0857b03e620f458a8717031206bc4048113160a0e0c58c8844916329044588845162e1c5a58ec181163711d45744b198692222a58bc34915bd2c560c18ae8962709845814b0f89922c3a269c4a70806060c2694b1188a61232587c5a313c20a0c18b830293c311444f04b0b96161aea586c2b906152c2e0c0825a961302f43594b0785060c2a582c45107ca0d52581c475089e2bd2580c40f03a1293e527848e95ff0bac06f4af584021bb454d8af515ed069e0c481d0833f067c0d383d895fb09ec510827695f707b41344a538806294a57cc447036d16e611985b895ef1bb42174af58b560f2c4f98a3495e7080412d4ae3880a2b8a012c39100492bc61a383f5111511f61fe847c95df1a6c0bd873a95db0f7c1b14ae595ca00f2574c20115d2130a575c18115612b8e1f68ae28a7b0ff429e4ae993f6096a27cc4f905e52b9e1f784ba8aeb27cc2ba4ae58b7a27e44974ae3873e10a20d8c3d703612b861f68812947f0ffc51f4837872220da258c25f09612b7e0c4888a959706245654add936e26ec24489949163100c25f451d916216aa258c4b10a392aee2048aba90070fa4401455789ba155a2d7c4810b5d2b6e24181b6952f00dc01c828c911b005c54b488b881e0f6228bc88d0596222a012c5a30a2e105a011c025004606b22cac46b0b29267e4cf82cd111d10f623a843c95b302840394ad78996106a56ac50f0b352b4e1d081bf890606fa568c0ed01422aaa45cc8b9126e03bc48a4acf86fe044c0ee438587ae0e12566c1f308570fc421541918af6132c1aa819108312b2e20481e707e210a40d7837f02262b261f1845506a92b1e1ee83910af6132c2d182cb082d2b1654d8a6314692b0e4fc825a95830e4436ec6dd007922961fe83dd007a0e444524abf87062a8a55ec5ab07962ab255dc18907e20f6255cca9b1472146a55bc17b1472168255ac459072212322c8c5910831169e4428a630b4d24be0ff825d125d12361198475091914f61ef853c88fb0f7c23e432381aa0c8a08cc29d02310006018800090bf034c42f46f1856e1bc2249c2b909252ac623d8ab094af11bc52b4ab3840224ba543c3fd140121ce0698a8681470adc0514841855221021cdc1530735) (ReplayFast.packedGroup 6 0x1cf60138ad104f11cde22b8aec8b3311642cc442f929622240cb8980880b11e421743f7880a0fda311c2610c451c760fe83428e2b28e4576443993e6279c21c42138b82132c109441987fa10622cbc29d092300b4248421188aa06f2029c23303fa0842028c115096d009e5478051004e014c195830486870d0c2cb443f887e0c2a388c1ff04be2bda0eec2b103b90b0e20a82ad058506761f5819c8e1f0e441fe83e308de28ec2e08a57043614462bd89d888831444141844106151c1604880fc8dd30a7c1b946dd85460dca36dc0b5150a287235bc09b0d6d0e0e22883828c9f110418345118c9e21d2012c3dd004906e60aa819503721442248c0c909210a1615082848c9f0d1c1a584410c9e0612115c45507c608aa365c2bd06551ae6031806a8d6f072403f46a7805e05641b84657832e18422b2c0b500620a8c2b243498cae1fe41a487748d3f07940e8467384d209d232fc3e308aa29e41ed465d8f761cdc12f87848aeb11ac2ba892e8caf1a9c13182610e8905260b68148884b109413d4655906608e21a9c01f02ba2792115c22b06a5193e15c83068c9b0b041e0462587a60f5c214460d857a29aa238ca41146e11c219cc94513be0ce44ed4549866e0cd44eb43bb87720eec03044e7948205ea1fbc3a515b50e8656983f50742240454f43d5898627ec1634297807228f203dc7ef052e219c03d85bd13f20efc1fb86cb0302096c10087b2852f02bc32f865d00f616f4266829704be09843b586cb024e216422a81bd102d0a5e0578549065a205a03dc86914c21eca023c04714da0f54273807b052d07ee0ba81fa8a930d841f4881684af27ec12b445b886a2a6a057c7d9015e213c4f88a050d7220ec1f3845b08b224bc08a85390af60d5c14184650615116e057845b109d12361f58548843f16ac1b040af815e0fa440340af891a1f6412f875b10a2087c424879f04c21ae4236857106160ae40578abb14a61c52246c8510fb212341e5879f146a1ccc2db85c513ed123610f884910a21f64311848d0b56279c30684be891b1f640c086b903061c54442848c8c4728c431184350dd1188e25f84311461087e428879f07fa0f7c3ec847b097e17042de857b13f21334537875b08da160c35c86231076115458a87150ae20794185828305720d5c1a9818502260dfc1c0827f043e010457c88428c47193c32681268c1b11ec3cf460988f62672246c75b091a2a7441d45f182e604b22e9c91701de22ea2e6c4690b530a24185443787c618321b2c43b086e0d9416345a38dda2bdc55e8a9a8b1f22dc48980ef126915f6130825714c62a722b4c3f1155d158e1f889f4833b0984217419b833a02340cd455d8f6a008c3f8455581ae03f452a82388aa709a413c44c589f6077a21cc4c509860f2c21c44f78156032427b454d87fa13122a4c18104c22b1212ac38104a9108e23d8af484cf108c1ec421b88de1b720bdc17b0f8611943f587d508be1fa4196821b0fd905ee3e182670fce05ec34f89f10fd61f54175832d0a9a1f7c2a483da8a9b1f544f887eb065a0bac3118625024e1cf422b8549037905ee0bd8a4d0fd505ee13387e70faa1f0c17586230c4a0cb40bd873d061615242bc83db0fd21f7c2a9857682f70cb40bd85498b6a133c18383170675099e57387eb0a921f0c3ea832d04cd152657387eb0faa10240f687c3065a0fa43f6877d08f6152410d84550fd228943ef421b889e11bc10d454194be0cfa29ec6090e4d14ce15f8a288a2b11e451d438386de0e0c29944d388da087a25bcac915160f6a248c0ab13fd12360c481e70b1d11c623b8a3e88d70f9c2d443fb858211c21f7c3ef09790d36121834c87cb079413d4127824e154c2ca43cd81a227fa1a6c17304310d2612e86d2829f04340a742d382fa2b0a133c269138909561fd8416846b0f6c28a8abe84572a2c1b141dd84fe06120d7c4dd0e4d04a620382e2804711d4011818115d1037e17583e10835008e06f8a4d004604a423a8b150ce504a653085bf02521144264802301be07745268b1b030206bc1158682835f114423a8233091e0c6435941298252008c06f8a4d046a06bc58d423588ea07742e084cb0046037c5268ae907920f2c0c086cd12621ab2109c3fd082d04a609485bd13f2080412d802301be29340d7c17d03021b0c1a383ed111504a652681dd01be008c0da8b1b0b82132c2aa83c907960f340c381810d9a1b0c356839905d6106c28882d3050611a41854023831a037c0ee8a4d08ea0804011845108a604a432b87650caa15c418b8a6115d217042de83c90796060c26589f90e3a09541a6846b1576099c42d854105d6106c53a84fb082e058c07d81de825311d452680df0046114c1868a610b7e132411a803b025215c41bf83170921008e0118a61035e11d41a48213149a037c53085c107ca08ac58a871c86930f345744213949a037c23a81dd14c216fc2648233091e0c6458a870e835f008c0d785bf0992037c5268475042608d658a86e0835f16fc23a8233035d008e0c48af1004506be234843c804729840d785bf099229340ee80df0466080423a8a7d091e0c644138ab503ca008c0c488b108122a9c11a41af83122bc40d78349045711d457483c904550d260d780df149a11ac0f280df03ba293423a857108da0c5c18582b9015e298455d85bf10b6)) (q (ReplayFast.packedGroup 6 0x3044918491059a0a6c151839300c6274400588c50072255c04c817100c101be103889d11ee02344ee89e313760b3c0ca806f09c213741978664836706dc5068571040e06cc355841511e215944e8835b124603bc16f88c48d57277419b89e2836728343558415036623c2355ca0d036623da2b2c01d02c6024406885648d4f02ac05f469d85461242347c92901de232a33ec89f01de2332333c8cf01de228232ac0a70636029c22d830486370af417d40038636105400181b7134117ee01886dc836f10440db846d0cf906de208868e8367034405a8a1f0e09020606886da80070c6c10381630d3a195420a81d308da104418580030102116c13d8567036e248c112896e80070c6c333869d08da0c2c103816301a602d4278853104820e5c27784e3150a007420a841103660dcc3538031000617ec34780dd0ace06dc43f8903032a01aa2fdca1b0bf6159c0db89048bf717ec49e469d863610540e9841108da09ec478867d82020bec22d867c868b0abc1a241b3816a124427883970365199e07b86668d1f11b407680dd061519f615e83088bf700e42fd431b8636199e0e9827a8bf711b4185827f09690c6e33381b7806e040407f8a1b04322824223831b02ce06dc03082970bf5199e4d2866703a6190c10388f70caa08944ba465581a61952333c0ff0ccb0304494465b87ea1174409464b82020182322c1a515b1190e321864502c605544b146458c86256c0ac897a8c87055c0b2816112b918fe4b2815512f918ee0838a208a7b082c107894c8947128c143435381ae0d4a25ec15d0e61051e0b48146885f11e425e42cd8a7a01aa165c0d313fd064e0c982cd11360b2c44b42cd859a0b3c4e541939392226416889da829b10bc0a6819288b70adc17d41fb814207ea12cc26103020fac22d82588a67038c0538532868f06241a383f507b1188e0c086228c1327cc4f382010c11119e0c082611561009e019802685d3035406c80db11a1071e1ae84670abd067e08381c706ba067c1744323861e02ac1914633881a2b4a0a5c011046601ea087c10f029511de23d847708f21e52318c1ff03fa1de20b6c03702da018230fca410ead18360c08af28bef1ddc0fe87388397072c1ec443388661a7224ec45704be108a219c6c50d6a17dc35f83fd0a9a16f4266868f08f6008c360860d0d8629bc33e845f048e15dc10c8447040617c424e83170d6212f421981bd0d551836362868f004614d436045f78d8a17dc30f85bd13d21b0c03c867d048e183230fc6c50a361a3a306c46d1436086422382030be212622fbc6c100461a3a2f6c94f1326083447445e9887216aa2f3c20302590d8619f8a5f06c1123e1198475091d05ae0a3816b02da12622f0cad70b8115ae02e856a8bbf1c5428a434383fe0d0a2eecb0d060d175e10e8203028d172e05580b28b93006c046837280f3097c03c4587958e17022adc3f5153d0b0e0b182c28aa30afc17d454b8bee097c30f4543820203fc1dd435787c60d5a263c3af007512f605e854314010d5e22a835687370e6c107850709de0cba013c0270c190eee01383ba852f009c14b4127804e049a25dc02715a112d601385508963009c2c341db804e076a201c027155501de013807687af009c53b43bf804e299a1c0c027141d0066013801880c3009c03040678036065403341939126064c4a84365804e0af43b141138062044a142c03105090d562018364832311440c8432f819221c2149c29d1459067622b84b0832311bc56041198042046209bc027058205dc53b411381261ba203cc4cd13f207fc44283c904b100a601980390fbe00a417184eb080e102c03c864b0bd218fc26884c70b7e16f453e84cd02260efc3324113822610d42c98010822706f43194079805200e401982e308160fe41eb84eb0fbe012c024804d009e04dc03c863b0bca192423c84c70b8216f42bd84cb099a12ec32883df15360674322838106aa10640c8811303a601042ea419d87be18840ce85a70baa0cbc2fc4079806600e43ef802909d604dc1498a410b7a133425a8079097617ac5298618896b06f42f0861b14a61802149c029026e00e401982e3081618f428a85bd099a0a4c32c81bd0c610a4e014803900660b8c205863d0a2a170426584eb0bce0fe431882eb07c2106c0ec89f10bad04de014803900660b8c20587df089a10c409b86491476170c2678293096a1962149c2930c6104de21a8029007200cc27581370c76179426385bf14fa164c3034137807200cc01484eb0fbe10c451d85c3099e10d409b82930bc20f5430d429385d60cb43ec4137886228ec2de89f9089a04dc2f584bd0ab6177c2ee892f0b9504de22684b5086a10c41ea8628826b102c54b40bb924e2324077894480f312ec31440298c721f9c205865b080e199c20785ed0b92194c01980390fbe0bac3218029065a0efc3374029807200dc0148033006a24844b689cf118602e405d8137026a0a4414980790a951f9e019803905c51f7e1e882e28fb300cc01a8921118603bc19f47d584be27ba10ec46d04391f0e0138a028a67009c299428784fa0a7414347b584fa285a1b3c01b01060d9a02cc05900ae0f0a3d9c45f060d1e7e239831913c11df612e818103fe2ab42d5476b83fa08cc2cc4765804e0184534817709311d6e1f683af153d1d2601380351511) (ReplayFast.packedGroup 6 0x274a350c1f314f5084e109854c8a931a84131873e868b2c243494339867203b42a4870481b7036c1a2447788ee130a387c801017a1e42382c0dd06091bc60ff83d48ddf0be417b87c3084a127a374c7c91036008c3c745498a92100c19c45ad889e16b236ec25f04c219da36dc0ed060a1dfc0ee82e288070be4201454983e6129e13c8abb04d10c0e234828906050d0e25383428673152419c424b88be0c0a124c24b04911b160c580188a9315244a1833312811006057884b0eb21f5c402844f03fe0fa4200468f8d1e1f6a361c46f03751b0641f87d300461e6a347c68f10a51afe42687d700461e7235cc5c10af61ad658388548d4f247c494836b120d096626185bd13f2133435386b500f2096433d46b58eba24bc35d46a795de1f6a351c2c1057a10b22c0c46f08a6146c11985808d1f008c3d0467393f62902124c24900c1026e019809a897b034c25e4667853a1ed22adc0c90d4d071e0b981c6876f0edc2ad42c3812a0b0a32ac4570e211856229870e8c2724b448380ef115907460e889c08b1b02440498988840b273410289848a2f284413f843e883300e400c827f06150b4651d858d083106ae28b82cf05a22662092c125035517c623c84bf148a0c520b7c16f0ba5156e092855a8bcf0074550441b90f2106a2e9c4e50261072e0e5807e8b530234047898a8b2b05740ab894889a7174c49c44b5896a134a2c4c68f128d105604f817513c907ee10e868f078610540fd408b810a022c43d41fb83f625021a8c93511f208944964205882a27220ecc0c901a6244a0e8c415138d00360ec800c82230d44102811103a11616444889d082a22622b2c8df11ee1054478455393b6263c20a89e28137026c3b24509875a018210eca0d1265043e504810f0439139650d85e70431112625a8a1a87a3286c10c84490345017e02f87ae8353035c51141a1834206a41ec41b187a206c2270c4690b5200620d5c4691055068e0d581a289bb07bc0c243fb8d9e097c351425181ce000c128400785a2001a1a5c0e704a30cac02f8250841b110c18541ef869622320d9c7270365076604883fa801b00341fd41b3841a02d2006c0950365001e00384dd0019008601581d8801b008453684e105a2285400681ee83b3018c00d8a6d06ce13840ec806a89bb138441444bb841606da1b3c03b06cd083610688fb041e243a0afc4bb11ca057c46a44bb82ba059446c420d8416083447e43d785be261a1e0c8bd127603bc48d43978576077443240d581a603544d14393811e020c46240e1803a03821a2c16506890e1e1e080ae82eb024c1c3417182ae06da037c8990d722312023c50900d6018c45f404189d200ee27286ee800715c40238123008200ec236800301fe040402b4003808e010401d80ed00e2048c0ba846d0006177403780e704f5000e0238041007603b4038812302ea000c0b8827a8247048c121821882eb0694236821901ce015e18585dd15020182023c411008e19542b8804700ae02640ba80ff00660104001846d0efe159c46f8889072617740304393840e017c0a88243072612143cc4393836e25ec4bb8393121108f6112823c8727023c1c9409f813e277415189d0813f0ab414f89d480af011c2088655008e015c0ba857100060d6c1cb809f11bd0e5e001888882eb11b40ba85710bba00a41eb409f813e138426e8727121905d60b781750431027e459898b00da263a02bc047013e01ca023c04700ae100a023c04701d90e4e156849083f72314077892282e304bc1e1413580aa100a037c033012e0182023c77f00de000c1c983c30ae201040378393048a091c103841103f6028413581b5052e05c4023813512750e1e04288c4826b271419b89c0808f001405784bb003a04d447c88a9128e250449f80c9072e0e641c38089008d12ee33388d282e305c41b243fb8c2a184c45743c1870e20da1c9c245018104d606880b5150a13f407e8093138101be23682191436080c185812d05120e4c201404188220104037813501da15c424b82c10652162410c8173078204040b683810816219209ac46d00e215c424b82c10652162410c817300c20c2c00a897080df010423682470aee0864101830b06ba17c2020c411008215c4037878d07f61654093844702690ac6160832a8083154c208857107f61e34122817908da0c2c38f82b109a612ec0204553882201ba1f9c33713150f0e459893301de2432037c46d0aca0862001c3f3048e000c1f9841100de038c158c10102f211b42b8830b0f1a0fec14486f100521b9a020c46d061603b4144804080df01bc0e985528083111c1c986e7152e0104039406f80060fcc0bc82b105821044236830b078601ba158c00308221614158858500df000c208806e8ccb08941bc4393809212d2158c2b1077a0e4c4f542b1881a0ac21e1c447078a0f0c144866509690fce1f981d30ce51ac606688ce87e7286c1f98411000608640b984470582074c236864b0cca0f041ae830a8d5708945094665881a2a5a325c27b01ca192a2b2c71f06150fce23683f30936111c50d43f38822000c2c2871f04310e4e026828909690ac622382bb152e12d413f828907e60a320dbc0d3106609020d9c087114d05c6024840280df1c7c269400b80720ac40304003800606cc07181b701d601bc20a816311e222644d9808d032a)))) (q (q (q (ReplayFast.packedGroup 6 0x22b401a88a300de21ec0cb839b114101be4508037115a00d4451804900dd002601b88ad006a228c02488a10012022c04880630c8a22ac037c39b031a01ca004c207006a228c450832f09de142c2718a85003a032c07b806b116e00e44608037115a005400282e91196025c455821701460dc42af88bf00de00dc456815500c601ac45b80391182004c026812d0c1e063443d804700122aa424b88c6814700e4460804b053a0a8445f88c709260eb204bc207006a228c450832f09de141c00e80cb0072230401b88ad009601340028153020a195c08d811306e621ec1a788c5053a028c45f406b806e00d4451841f012e02a403588a0815302a445040979142025c054c20b1175025e01a88a301520344277809681a300e446088c5053e00dc01a841f0b8e228c4568157019a00141b9860705da1802054c037006a228c01c88c1061e231c456804b0d96121411e852b150a025e19788a080d713dc2ad4069861e231c24b86ca801305440048155116e018c15f80a90e9209ac1e040098542055c00280691152034400d83710712137c1b984ef10e627fc07088ab0012081c0b9806b031a071c09888bf00df0d3c143406380de24cc2b3890d012e261c179898f00c622cc019809901d60b6c444898b0b520a7c16788df019204bc4168491066626140a8898d01ca289a031c8df00de24cc2b3890d141625f4066898f05e6025c4c380b109de03ac271801d00de24cc2b3890d019a22240318083059a28540d1818d029a26140e3899085e701bc1798932812f01bc49982f300de24cc04b898f05be22cc46f806f1266159c48680c900da0b544c5405b84161bcc2e54017856a016c1ba801685e7159c48680ab11bd068e0b285fa825f0b3c1798557016101b6386806c812f03ac444406f81ee04bc1e182db13160f5c1c9806f131e0fcc04b80fd1112140416784f8812f04bc07b83c31306025c3908377039a257c22081531296068c0394441825e243407b83c311be02ac16d898b07ae0e4c01683cc87af0a7c1eb412f81ee04bc13d439381260b6c4c5406f81a2237a023c39300de0e4c02342f58416055c07041079412041c17a8ada884f0b041a68060883f22b411288a2882b02f41f542c5949a1e820b4c1690829074625082c5077d048e40087bd0f0e11ec0e881230d5214d43ff85830e66171426141238a6a1ffc24e81230e8d087e3768609043d048e123862f1436000c22387fb024611840f986a30c95107652084d0882b24042eb44098b7e146a0f8c44f03e110061f680a1084d0fae23a85b887b3110420e42678882099a1e9c441148d0ef62208a50839711040e541a38882068a0cfc441033d0ece220888a8763110455d43ad88821e2a1d5c44115490e6622083d88717110422543878306078a1c2c3fd07fe2182170c0230f89036611682e080d301a406c423d819a08f20a1c40d02850e0e15c84dc86db0fac311423d82ae08f2191c2a10645009e073802686cf05cc3264339809e012417d43078ab20c1a198c9e70a35099e20f82668643033406b88f8823f047c31f4311937226dc19989b286071ba440f42e982b217ea170c1d90d610aee04580d9110505261e98a9480b70dd40a4405980b60dd402c4299837e0eac2844285815e1d7c39680230e75096629e88d70412238210ec453091d083e1da828b0cb5005e00b829883f706040c18670828b0a3c0a2414189060eb40a08a068287050c1d681be83cf1cd4011877083a31ff40118786828b10340a2828c837310240f3842a83670ca419381da805700ac1b341a188da286c0cec447093106460e8898283171514185415f80c606e208fc15702c2257a06cc08b010622a202dc2b500b605b2063c1730ba502861d983b100c1027e15d816c801b07b454640018c9e29240068339013e03142b8805d136a24dc48a89a71172036413482db05be1adc0e6858d136226b44bf896701fa0aac18781550002140204fc571023e003419c87b301da25144dc80af00e21c1418383050f5a23d44ed84690506077404980a10102103c10780c70cbe027a08fc339023e15c402e800d018a22e43bf80ec823f003419c8abb14a2062c00c811f015e15c418180c702be16b43ee8719033a1d7a0afc3e31005047e20386ef1599003600680ec818f208c3ed875d10a61c5c23c86f0813f1f4c12f875480bb027c02e82631505027e3ae873b04c219ea02ec6bb04ba1f6a006c1a106720e143d980af060e11a422687ad060a15c400682590fba214c41f857d0d7900360ee80af050615c403880a108160ef40068401070e26ea006c1dd013e0b84002840f07f2129c00681d3034a057c060812f00ba031c13b8311023e28840ba80fd09fa13fc1c5856106620c842a584ab08e610540c88595073216420afc3c104d6057a006c2e1081e09ec097800c82bf0ba4188817501fa13f427f8a85071606cc19888ef11ce057c2a58284801b003410e836d1041003600680d901fa13f41c58331095607ec0c8c7d70eb2169c38940a181420b8c13d827900fe08b40e686bf0d1e1b0414683df0706064442344a793ae250c4db88f301260344040820b01fa268c27e812f150a1c9c4924385860e11a418281a1080e0e1436d425988de09621c2c07114a22aec0ee838483431c1453d86a1094d028605081a100e51c464ef8927061e) (ReplayFast.packedGroup 6 0x5c00e89b7018a245c47580ab019217f405882ab054e0abc150815909d226cc4d589bb135e0d6427a82d70ab604344b482251352265404e812709a5005e00e89b7018a245c47580ab005a0c3c4d7801710de027a00bc0c5122e23ac05580c9016213cc209801d136e0c3c4d78045064a121403b893900c2265456e816102ae26044b4801700b2070c133406182a201844dd8163033d018607180c5122e23ac05580c9024e0ad44d982df00c201b203bc0f7003a26dc0628917061e06cc4d7401d80ee26cc062891711d602ac0648093003a27f4075806d9176224c03689b8803b024c03b89b3018a245c47580ab0192007449c84d3151a018c16f80b1135e13bc089815502b625a448089508127024c07588931372031448b88eb0156032405884ef0a1601dc4d9808f01ca00b403688bb01320b7c4d7829f0f6a27fc4d58151057200da049c0771366031426980c5122e23ac49c8093036a02ac064802d016213bc54284fb09fa26a407e81c9039a018c4b48155079a0bc40f04077857a031448b88eb0156032400e802d034e03943cc80a701d600dc4498141006605440588177135e13bc2fd817300ed050615e80e50f32029c01b845f0a2e062c16b81410236050c0b541b385be134a0d3c2db018a134a0d2c0b109d2153c14941a385b626ca0cfc2711301065e4ca815d032e25420b9c0571375027e16a89b280ef265428388930036029c031808d02c2068c1b989bb053a0a844d589b701ca01dc04f817312d225440a68a990c21065e4ca815702c205944b48981033e26ea0bbc08f010605da0c2c093010a05de4d982db1175056615082a7135e09fc4d540f381ce03cc1954153882215aa086c27f05ae0d64517810d0731013e0bb804e8293120c1d284ae827b29343e840c38e06030c37b84730986054c37e80c302920fbc380813d0df1054e00181498e06030c37c86d70dee0c642c086e4827b16f426685790de904be123827b0aee111c09740c38dfe14d438087030df2030c37e854d0b7a133400186d708ae06f437a40c38dfe1be420385350e021c0c372851b0b7a133402486fb04221bd2024c3ed0eb6030c1d7828b144a0f4c08480490a4e0b7209bc563057e2b3204ec09d039504c60a481270c49025e0fc809680130024213412f80120742096c0090d8904ae0048400824f0024299411b80120a62082c0090365028600480a081e70024124400180120002070c0090891034600484b48197002427040bf8012150a054c00906c9028e0048136812f00241dd40918012049a03bc00914fd018600487b68033002400c4057801212c2027c0090dcd013600481da8097002403b404980120efa01bc00900c100ce00487c280530ff420d40098012181c0488009009e02fc3248621148216f44fc853501c200dc0198a5315e617940be840f0d3d0026004802901a100e628a841c8053013c22f80910a6a00a40258049009a0ce401c832d01521f5450c85f30b9e131c02b4039812211e401482e50146025c18b83c70195002602780bf0a6a196406880090c5100d61ee8254801314d404880350012028c30c8a73017a0cd44924009806600240488a410b86133c2de89f90b7e297423c853500520b9401c8037006a0c5c1a080f701de184c48f86a706260dac24b843b06aa096c2f5817d079206041f283d904261762068c091009e00a405f863d05b229042de89f9012214d432080370066187450c85d10c0628cc2f181e5034d013e048802900961b2c068804f0c8215c42fa87d50c39013e02780d10ca2024402580290d9615c42fc87d50c41013e079804b00521b2c0488049009e15c403486270faa19a457382fa81e7024423c80290092013c18c80f305f6024402580290d9615c457380a90b7616f44fc81050bfe078c497817d077a176a082c32d00f217ca079c09100520b9419d85470ad9038632886490baa095c52040d18052119452c83388197218c25f40bf881600e401b858a815318a430d832d0c41028e01c80350e21024604880a315ce19ba051c6390ca60cb41f480978066002401482e5006e00d44b98927138a02ec077826f01d60d84031815f1135024619c8028811713d41bd813d017d01ce3f8876d04ba1b32035c67504c21cd2034ca2b00d21b7c035807b0e82094c3b983fd06da1a04037c189076501ae3b980af0e8201a436f83b10d02098421c85ab1496182a034c0af0e821dcc2d085bd099a1d3c0de8431086a0f52023c2e1103100563be8884802716c444240099176002445480eb10f60024454806b116e00dc45680351146228403988ab008e0054079806f0025005600a804f00d20612037c08d141501a645080351146081c19784ef006e22b403988ab00d622dc0648009115200e4460800506ba232c0ac82a30b92282a023c87b001222a403588b700d2081c0238195141501a601a88a3006e22b403988ab00de03ca023c8bf006a228c43d832f09d213bc2a784e3008e00e4460827d053a00d4451806b116e00dc456804b052a210403488ca80e7065c1cd406f917e00d445180c9015600e4460834f094602c2004c0f7001203b2009c037115a0d74465815900e50026004806f115603cc0268013025600dc45681a500c6055404888a1006a228c01c88c100e6165c45f40738072230401a88a306ba1a74465406f806e)) (q (ReplayFast.packedGroup 6 0x296c539848308be0c5c114813302ae03ec19b80f903de0eac03585f104120a3408c82d50032042c4aa403582c21f2c05587c108aa04843df841106d2048c01c85df0b82132c04c803482431f143e5851b01561f040b085c10b7a170c2bd84cd09aa0f6c3df80c5024602f4363891b01ee0cdc13489231596100a055c1210f8e02ac3e28407009102ae13f812302f61f2c0b083fd07be1044055873908ae17dc01c84050b7e098c53e8697061a164c061427f82421f1c091840b0f960ff40b083df01561ce422b840504c61a5c18683a0815704843e3827f075e02aa13fc1210f8e000c3e283ed080e002c214412184fe02ac0b0827f0f96113c23d812106fe0e7c0bd8a410b7e132424583170ae104861f6827f08da290c09088130512006213fc7bf0e7209fc2df84c9043a0c64091427f8a361f2a040c799001e1a8a022c045041612ec18e808084fb0b04073803684ef061410082c880af293402b4073949a01ca13aca4d0ab909be526838484cf293418141e7949a079a12cca4d0d1d095e526834480bb293402e4255949a0fea129ca4d0691093e526883c849329343364245949a1982121ca4d10b908f6526866a8477293430b421f949a18da10bca4d0f61084e526878283f3293436741f7949a1fd20f1ca4d10950786526874283b729343b641d1949a1d720e5ca4d10a5071e52687ba838729343ed41c1949a1ee20ddca4d10d906ce52688088357293438b41a7949a20d20d2ca4d0ff1068e526882e833f2934391419d949a207a0cbca4d10d5062e52686d2830b29343f84183949a21820bfca4d0cc505de526873482e729343ba4171949a1a0a0b7ca4d0ed105b6526870882d729343c74169949a1d420b0ca4d0f91056e526881482b3293431a4151949a1ab20a3ca4d0d65050652686ba825329343524127949a1b22089ca4d101d0426526882681a729343f140d1949a215a065c68d0d16034c34886950226293423c8693080e1a1c3ea84c30cea16f426683db08660fb42e680cb073204240684113949a044c34940d3949a1a5434985150b7a13340698113865a1a22069ca4d0d261cdc06940cd805a033433240d581fe0d3406a410f87d22062086c575022a0f9c22c818104ba07fc29c85370af61434259885514e2066c2cc8215055205842f34107895a1ad2074c1ab133e266a071c4c909662c44567805281c3027c07040d5857e029c01b40d3800619d203cc0790a3e0faa05ac52b048102ce0738497056102ae00187c4814b1af4057868d00461a6a051c0a3014a1ea2051c79b01461eaa054c261002d02960528ae70f4902963d580030ef6029439789f108662b9405440a5814a1ea2054c5350f4d02963cd80a38ef61e2405184570e5e000c3d284350862029421984c3077a0b4c2de40a58f120cb413085e90c15028e0de85ab13ce10e42d0854d04c21bac3d283b10865027e1228243006d027604a808d1131026619b8a72812f080423d821e811f11bc1fe85871475020e12f8016801707e40fb800b0106025c006849e810f110c0ce4083801e07e40fb800b001a0314074404f88d2013a029c45300a501de13a800f04ed01ae18083828043021c0104059883e22da006c327065200da005c1f900660c9c22f8059049e07dc184800b001a04a202cc1f905ee00ca02bc057095201ac131825f0d0d015e349878304ba1cd2007ca4d0ace003c138826f00ae01640f6800300210166103805902d2265c48d896b019a055c11c852b150a172c4764057801e01642b3827104de074c02b81e5132e23b4105806b80d61ca202bc65d132e246c47680d9041602ac2e587290daa217c278818302ae14c4361823a809f0a2c0508ae0801f013c00780ff009a07a404e80a504e209bc02c899701a6082c02b807700d2159c48d80830b96043c27883a30a62271c0b2824080ef265c1da845d00ee0d6c15c82970106041c0e0405784e209bc4cb8059001e07a40f2804f00ae027407b816f09ca254c04f84bd0a3614ac2e18a8509aa172c078405784e209bc5028535011d013e00780ff009a07a404e80a504e209bc027809905720a5c0548059132e27044de89bf01a602ca027c0ff001e07a404e80a504e209bc0518057009e0e0402c899701aa27044de89bf0167082c05a84ef0a16199c4e2408f82de13940478068801f2934138826f132e005c007809d04e209bc071810d04161d1423d80b303a604cc48081470376254c081817f0ace1e5c48d838d0b95038e04e820b01a609bc07180b31202051c4a9810302ba159c48d85cb09de13c428385310f2e09040c680230691038e138826f0219003e04e827104de038c5268017001e04360b480b38ace020a007c20b018609bc370800f00461b8a007c261041604344a9815d097a14ac5428503001e02ca086c90102e225aa071c27104de265a04fc1e50691027613788ec8107020c48d4099932e270c24489c68127110c184408f84b217b2041c22512d501de1da849e80db0ff4237851d07b50186160816c802f005c02c81851271016600b80591176020c075889280b3005c0758893011e068a00bc01d002e0c4403080c5003a26dc48b82d5135e0c3c475806d09a6029c05580c9005a27fc02c81a5135501b600e89b705420b544d74059856e0162030c017003a0b6c188405982a2065c0718036802f) (ReplayFast.packedGroup 6 0x1ec00887cf004620c2004c00900221f3c05e87d700520314006826912320cb4090400d8fe6004428d85bd099a00a4016873f08ae06f40904009802200a4004800d0ae628cc12f8725005a1dba006c0110052002441880c5017a12040878201090a14dc29d873314fa13542db8a5b045203d4078815700ea22143b781b7005a09a433e40098012004423d820100520f54389802d093a1d62004c011040200a453089ef0b7a27e412d8009005600b40fd4009802208040148a610b7a27e412d83cb099a294c24e847b001200341088761005a1c6a006c02f005a1c1a004c3f5076e083c014801101221ecc0188a5306520034004804d00e2167a018c029093a025c3a6832d0eb100be014874d0caa1f12002c27b000a01da015c54904be098433f40298592065c0d184810052067c26185bd13f2061413b82c6805300ac014802d848e11b42b880070aee0c2c076820301ba106420784eb07a21dfa015c029034602f4240824502fe076c0fe802b030609bc52085bf0b7a29f452e89f90452296c118822f0272078c0c287b3062e2bcc26c842f062a061c07d82fd05fe0a441be402b8346076c240802b033e130c2de89f9070e0612015c0290906068c05e8481081a050c1d5802b037e18cc146828f0812297418a8317072e024a015c1db03fa04cc52d8a7d081100a613a807a803f05cc0f381e08037003c00281f30e79002e0b5819d085e048a004c59d01850016062805b04d22b64007802d0642002400b826b036a07ac0f681c50392001400f801b0016220c49688a900ae055c1038239007614a200dc2bb064203bc43d8059115a006c02b8157040e08e4035852906f6022c16a813f0522230200fc321114622044838157008600aa002c00f15b207240e281b5005a0c84004826b000a228c44089071246055c01582ad054a162448e835d018d00160078ad903920aec0e281ed036a00b4190801704d6001444188a90082172c4694005800a03bc43d8059115a231400d801100ae055c103837905e21552005c63b06a10026033802d002e003c014892b0412016c13581d3001205c43428675006211ec0508081001619fc1ef82d106fe127c135800f04d207141ad8350801300b400780291256005c104805b031e00240b9817715f6078403983fd13d90026004801704c2003c014892b0332016c35b88a90112074c129805715f615241fe85e1150d002600b8261001e00a44958199005a082400f805b04d6074c12980570bde11ec57d82690a920714168835106fe0d6c004402980b600bc02280670d6e00b4135800f03a62bec13481e9038a00140ae80170412007c06b825300ae11ec030835314da06a429f80a104ca078439f81990b5a0cdc0144061800a0184062861280c3005c02b825308f6082406b822300fe03f428d85bd13f20184306825b0cfe0f240424061802e0824030873f03320216178802880ff094c0ae820909fa13fc281852d09da090445280a10a9201ca022c6b70089019e1358218808b003c15d805b14f605d2017c6b71156019c03f8085129200bc01680d7002e236c1ad8959008a0bd2042c1c504d1020612a806880ff021435b88aa80cf03bc47f4061802e007c104815d04ca14fc296850514da0904030811d0c220a6c242839502060d3c1e28afd12e900c600b892b0412099429f850500620186104815d022d016e0f28268806318440818afd125900b6135800f018a1adc2c7401d805e00c40bd84710c59002649a894301b6251a003c00700ce01da003c101001e019c07280eb0ace018400487990d960ac4040829b0572190c1068a1b003a016c0748123005a244c05e80110172001a016c02d1221016e043807f00b6154c0c9874c80ff064c395405b80fe016a043c20b0aca052a03fc069046e001c3a6832d03b5001e2c2820500c60274003405b815e08cc142402d92c2238c447897902be02340ca88b500fe06d40aa81df035e144a004c48500c2159c07280eb0202003c033811f00c600740538087011a065400481b1023600b4467891303b2082c11080b4805b06c4031801d010e006c08f802d00b6239c4b280c902be22dc03f81b50ad20d1c1b3831b134a0b0c4d0405b832a023406c805b11ba057c11288a1047e01fc29781b50989021e443887d11021aac44840098202002400e800f00ce018408f84850ace021a053c01d001e019c030811f02020024242856701d606b40a68087810e015c05e88cf0976244a043c1470d32097c33c406181ca03ac080800f00ce03dc0308269039a073c0538009010e0eac193800d0906145c0b381ad05c60b9405b40cd82f605bc12e8126816f0c5c00e825300ba1d9c23b40a784d20404072806101d6003c3cc86cb05720acc1838017032610fc231826708da00d450481ad0db9002603380e500120682033c067014e0af4019879880cf0074066826d001e018c21689c1138e06441ad8095055a058c008891b005a003c03180b701d6019c44a40cd82f2040413e409985fe066c04c40ab8a221702050c2530046015a04cc115095a12cc23588550b3208540b282a9059501ae0ab80cc809f01541a5828101e500e607f8101009e02840928036806b1ddc0b087cb08f602ac3e0845502421efc1fe83e3006a05ec20581230a2a10142ef85bf14fa13243cf80030f8e1ce42fb87b3017a))) (q (q (ReplayFast.packedGroup 6 0x3e02c800f004e004c00a80008027000c00582eb13b6054c16d80eb00ad003e009800f00c60404001800b05d6009c2b3801513b6226c4ef892705b6021c03f80cf11920a6c4f18163004100562b380270202000c00582eb065a00c41fe8305010a275c4918101010a0a0c001800b05d60c1c23481dd11e227441878323004a0422009c0270001000e01c803b002e00a41f38003002a0b12001c03b005206040018017040e017401c801308be041c29b8a348053000c01d8017040e017401c845902821af421180ca802f004c001803b00221cb43af81d10cf601142c180090e6601342e2861e8027000c009809f0509004e064803b00060294130803907ce02bc228820703fe045400984ad096611ac02985990052121c3c98605002d004e1f38012802f04540c083e703fe16cc2d8850d01320d0a001c0170006005c0088571000e012a00bc03d002e006c064403d802e00ec01e825f003602bc3ea8064807b005c00d8284802f00ec01c8059015e005c005803d04be1d7c047806c807b00e41c8845107ba072c0e8821b015600f2022c3fd03a20184396403b80761f7406480af00720114001861505090116023803b008a012e0008041001202740c4812d04d2013c13940478f9a1de43ee80f714e5011601d87790fba00e406483e3015e113c04f805d157100ee01d87dd00720114004845f00361a6c35c804d09cd01163bc87dd0072070c0228a870b8215ec1ab8283004e092a022c779007607f43ee803903861154543847d0b7e082453e85af0f9900ee008873a8073012c05786c1008a011c02580af00aa0a14318803b00ba097c01c87790f9a08cc0008317043a166c28785ae80770a143188055007611a4057806700de1de407185b106be002a037c46f089e168a033c285015e019641287a30fba105428f89f90ae5015602a875f01061f7202ac0af050a005c318825f0ef21f34119846f147614842df404b80aa012a030c67b08ce1cea02ac059005d012e00880a3107e1d54023849d0fa5011e127804704b200440574047839601541fe804b0396070c02e804680970fd403781c303960b1423d81d103fa012c0d54059804e1eca02ac02f0191012e1ea81ca80670cb42a08578804f001c01380b30009009e02a845f064e000c013810500961254019838b00fa103c0884027804e09a403b402780aa117c1ad83270652001c24a8269004e026c1e04027849a001c1e080270321015600382510009011e0638140807f06ec0d381cb0632071c022803f02e50116048809e807f105456a821c8063072c0d38031007e0c5c3d9403f800605cc0e581a7038e02f40d2848100160bac11e824907c20114291851f0a4a132c4fc84cf09ae24bc1a0831501f603e45798a330796037c20b8163054600fa022c1a7038e02f424081a5040208a411681cb006200d602587b28063071c0dd803100060c6426d81730b4a0872018c1c70376000c20a81728017002c0ce803500620f7c00580030ea6115c2224031801600d4018801101061d4a018c00b103a113c01a8791091a1abc01887530e1e01e2018c475089e002c236857101220c5c408830b07c60a0c038870b146614e41778536805f010c024401b8012010c0448067016e025c01980810125002e00c80350016006c24e802300d200bc54385bf0b7a170c53e89f909aa1ecc09180bd0afe2bcc52980f5026605f436c8075020a2c02017c019006a002c00d849d004601a4017805b024604cc53085bf14fa15fa017c019006a002c00d849d0e960ffc2338677011a01c40a786d9027609a44b5401b803200d400587d50e550066008800308da15c402a830b0bba006c14480e08017099c0058009002205a400c802d807601640624019822600240b5802d0056011c0ad83ff003100b6004800d805a0204018804500c20032016c02f005a00cc24f804b800e001200cc02b06fe011c0ad8a010b8215ec260846b15460544050816c8017117c3d98003062e0ca419380070366048c28a85c309aa16f44fc85bf14fa05a410f815907fa05ac0fe801902b600d400585af017a15fc17e82ff045e08c42f880f101ea04e44f6829101f601941be4019890605ac0918169006a07bc4978151009609e405e801904d205142f8407b80ee002405f8278805300a454d4057818202ea026c047014e01ea01bc057009a00da05fc271017d035e01483628193096405740c795d60b12053c2d50055027e2b88011000e04d200dc46d0ae2004418385dd00aa017c076809f09ca010c1e84011848e11b40018a1b014e111c00840098036002201cc039001103165498008817f04c400440b98292002205bc137001102d60958008814f04bc00440a18372002204ec3d3001101260248008812f158c0044093884a0022046c3bd0011022e3518008811310ac0044087882212e2042c41108b5020605f800880ff10442a8407b87ee0022039cae3001101c61d8800880d72b34004406783ea0022030c6470011016e532800880b30ebc004405787520022026c3a70011011e1d28008808b10840044043880e0022020c3f1001100ee1f6800880630ee4004402f85f20022016c2f7001100ae21680088053113c22b80688023001c24d400d80660012004c00900f6004401486bf001a00ac05e832d018a249a015c00900f6011c008400d8012) (ReplayFast.packedGroup 4 0x4c026816f0ce62bca00bc0150032007a00ac00f002a12140098009002e008411d8213125e1ccc08685c50146290403982168043004c23d80210b7e130a010c00f001200842de89f9125e00b40078a5d14fa12b40fe80d308d6008c09e8a5b0266009402d817a804b0dfc116849f062e004c23d822506d60c5409e402383fa16bc09e4021801e29f425981fd002611ec0c68207140229041fc80490042089c099805b019a16640684021801e004c50083f90092290423d84b3095a07f424284a5045a08c411780210046116408a871d08d6215410a82a9015a0e741e780b08047003c05c80d08043003c0c682070172033200ac017002a16fc2de8a7d13f224bc0fb8213082a04f200bc023004a003c00980cb08f6002400b8021024d0096007801b004700940fc80130196008c0944025801e0104012800f04d201ec04e4025801e01c2010c00f0099005e06581fd002629042df8a7d04ae08a41168034802b004c28d80130b760702009c00f002600bc01f8013801e004c02080150312027200ac00f002609a403d808c8027062c00980150486005c2b8805f09c9005e0dd81c708da069423a8451045a10f429b860c802b0044009c1a70486094c00981c7031605cc0dd876b0a32143c20a4013848605cc0c581c708be041c0d285371565)) (q (ReplayFast.packedGroup 3 0x1c061800d156e16b404f8068801b003c03181d503ae0cb43fb862d0c5615e401985b10b6a0b9417384c9099e00ac05a833d06fe00dc3f2831f02f601441b7823506f10016007800900c6000408080ff01ee004400583e900060cb40218007036a02a4002800d05ca0254173802b016a0dfc01b817b003a11fc00987f70c561f940f884b7063e0e3a009c4370b5a1f82006c32d00660cfc3fb83310ad9001600880a9000e0044001800b07d20cb43c085ad0f090006000800f000a0024003808b01ce0caa003c00f0012001c006802a800f1ecc0038497000900460078009002a005c0088177003607840b88181001e) (q (ReplayFast.packedGroup 2 0xc021800b065a0fa400080f701fe0404002800d00260b9401580b506fe10cc1158211050616d4267833d062e0c12009c32d00660cfc368856f0ada13344f381bd0862130a006c00f01ee025c03582e501aa0cfc52f80d6800b0044054800f000a0634000810101fe03dc008800900160fa4001832d0086) (ReplayFast.packedGroup 0 0x3c00380090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17237 : (runProg 6 (evenMask 217) (s17237,get4 s17237 0) p17237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u109 (R u106 (R u78 Z2381 78) 106) 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u111 := (R (R (R u109 (R (R Z2342 u101 101) u105 105) 109) u110 110) u125 125)
  have u77 := (R (R (R u109 (R (R Z2346 u101 101) u105 105) 109) u110 110) u125 125)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u103 Z2429 103) 109) 111)
  have u107 := (R u111 (R u109 (R u103 Z2438 103) 109) 111)
  have u127 := (R u111 (R u109 (R u103 Z2441 103) 109) 111)
  have u13 := (R u77 Z599 77)
  have u73 := (R u109 (R u78 (R u77 Z632 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z634 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z635 77) 78) 109)
  have good : Claims4 f s17237 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5679 u102 102) u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1248 57),(R u53 Z2819 53),(R (R Z4324 u91 91) u102 102)⟩,⟨⟨Z334,(R (R Z6763 u64 64) u128 128),Z334,Z334⟩,(R (R Z1706 u101 101) u105 105),(R u57 Z3015 57),Z5085⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z7215,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R u106 Z2176 106),Z3472,(R Z5233 u93 93)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2667,Z3789,(R (R Z5428 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5798 u107 107) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R (R Z1340 u74 74) u94 94),Z2897,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1827 4),(R Z3104 u128 128),(R Z5111 u93 93)⟩,⟨⟨Z899,(R Z7279 u110 110),Z899,Z899⟩,(R Z2264 u42 42),Z3575,Z5307⟩,⟨⟨Z1105,(R (R Z7722 u64 64) u128 128),Z1105,Z1105⟩,Z2694,Z3861,(R (R Z5492 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5843 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,(R Z1420 u32 32),(R u121 Z2932 121),(R Z4616 u107 107)⟩,⟨⟨(R (R (R Z540 u73 73) u79 79) u91 91),(R (R Z7021 u64 64) u128 128),(R (R (R Z540 u73 73) u79 79) u91 91),(R (R (R Z540 u73 73) u79 79) u91 91)⟩,(R u68 Z1864 68),(R (R Z3233 u31 31) u64 64),Z5180⟩,⟨⟨Z947,(R (R Z7478 u64 64) u128 128),Z947,Z947⟩,(R (R Z2479 u47 47) u64 64),Z3602,(R Z5337 u93 93)⟩,⟨⟨(R Z1155 u31 31),(R (R (R Z7786 u31 31) u64 64) u128 128),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2715,Z3884,(R (R Z5526 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5864,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1509,(R u121 Z2976 121),Z4713⟩,⟨⟨(R u68 Z581 68),(R (R Z7119 u31 31) u74 74),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u111 (R u103 Z2023 103) 111),Z3375,Z5206⟩,⟨⟨(R u4 Z987 4),(R Z7584 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2608,Z3727,Z5404⟩,⟨⟨(R Z1207 u32 32),(R (R Z7848 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u53 Z2756 53),(R Z4208 u102 102),(R Z5574 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5691 u102 102) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1299,(R u117 Z2836 117),(R Z4349 u91 91)⟩,⟨⟨(R u4 Z341 4),(R (R Z6828 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u106 Z1746 106),Z3072,(R (R Z5090 u91 91) u102 102)⟩,⟨⟨(R u65 Z843 65),Z7227,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u106 (R (R Z2186 u74 74) u105 105) 106),Z3495,(R Z5256 u102 102)⟩,⟨⟨(R u117 Z1053 117),(R Z7674 u110 110),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2672,Z3806,(R (R Z5448 u91 91) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5807 u107 107),Z88,Z88⟩,(R Z1364 u31 31),(R Z2907 u128 128),(R Z4416 u93 93)⟩,⟨⟨(R u68 Z379 68),(R (R Z6945 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u4 Z1834 4),Z3158,(R (R Z5129 u102 102) u107 107)⟩,⟨⟨Z908,(R (R Z7292 u64 64) u128 128),Z908,Z908⟩,(R u106 Z2284 106),Z3581,(R (R Z5313 u91 91) u93 93)⟩,⟨⟨Z1118,(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),Z1118,Z1118⟩,Z2699,Z3868,(R Z5497 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5847 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1435,(R u121 Z2943 121),(R Z4656 u112 112)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1929,Z3317,Z5185⟩,⟨⟨Z966,(R (R Z7500 u64 64) u128 128),Z966,Z966⟩,(R u121 (R u117 Z2544 117) 121),Z3635,(R Z5357 u102 102)⟩,⟨⟨Z1163,(R (R Z7807 u64 64) u128 128),Z1163,Z1163⟩,(R u53 Z2725 53),(R Z3970 u127 127),(R (R Z5530 u93 93) u102 102)⟩⟩,⟨⟨⟨Z228,(R Z5870 u127 127),Z228,Z228⟩,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R u121 (R u106 Z2980 106) 121),Z4724⟩,⟨⟨(R Z595 u74 74),(R (R (R Z7128 u31 31) u74 74) u94 94),(R Z595 u74 74),(R Z595 u74 74)⟩,Z2042,Z3412,(R (R Z5215 u91 91) u112 112)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2613,Z3746,Z5410⟩,⟨(R u96 Z1213 96),(R u53 Z2761 53),Z4240,(R Z5578 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5697 u102 102) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1310,Z2859,(R Z4356 u91 91)⟩,⟨⟨(R u4 Z351 4),(R (R Z6838 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1773,(R Z3077 u64 64),(R Z5098 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z7244 u110 110),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2210 u47 47),Z3546,(R Z5292 u112 112)⟩,⟨⟨Z1087,(R (R Z7687 u64 64) u128 128),Z1087,Z1087⟩,Z2677,Z3828,(R (R (R Z5453 u91 91) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5813 u107 107) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1397,(R u57 Z2914 57),(R Z4496 u102 102)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z6980,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u68 Z1848 68),(R Z3181 u64 64),(R Z5159 u107 107)⟩,⟨⟨Z916,Z7432,Z916,Z916⟩,(R (R (R Z2371 u14 14) u42 42) u45 45),Z3586,(R Z5323 u91 91)⟩,⟨⟨(R Z1126 u94 94),(R (R Z7755 u94 94) u110 110),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2704,Z3876,(R Z5501 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5851 u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,(R Z1444 u91 91),(R u57 Z2948 57),(R Z4668 u112 112)⟩,⟨⟨(R u4 Z557 4),(R Z7071 u74 74),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1942,Z3341,(R Z5191 u127 127)⟩,⟨⟨Z970,(R (R (R Z7530 u64 64) u94 94) u128 128),Z970,Z970⟩,Z2576,Z3647,(R Z5361 u102 102)⟩,⟨⟨Z1178,(R (R Z7822 u64 64) u128 128),Z1178,Z1178⟩,(R u117 Z2737 117),(R Z4156 u107 107),(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z6230 u64 64) u128 128),(R u78 Z268 78),(R u78 Z268 78)⟩,(R u96 Z1649 96),(R u57 Z3001 57),Z5069⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R (R (R Z7162 u64 64) u74 74) u128 128),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,Z2047,Z3418,(R Z5219 u91 91)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7626 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2639,Z3762,Z5415⟩,⟨(R u96 Z1222 96),(R u117 Z2783 117),(R Z4266 u102 102),(R Z5582 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R Z5704 u102 102) u127 127),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,(R (R Z1335 u74 74) u94 94),(R Z2881 u64 64),(R Z4364 u91 91)⟩,⟨⟨(R u68 Z365 68),(R (R Z6873 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,(R Z1815 u107 107),(R Z3100 u128 128),(R (R Z5106 u93 93) u107 107)⟩,⟨⟨Z887,(R (R Z7261 u31 31) u110 110),Z887,Z887⟩,Z2248,Z3563,(R (R Z5297 u112 112) u127 127)⟩,⟨⟨Z1094,Z7706,Z1094,Z1094⟩,Z2684,Z3854,(R (R Z5479 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5839 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1415 u32 32),(R u57 Z2922 57),(R (R Z4512 u102 102) u127 127)⟩,⟨⟨(R u15 Z500 15),(R (R Z6997 u94 94) u110 110),(R u15 Z500 15),(R u15 Z500 15)⟩,(R u68 Z1859 68),(R (R (R (R Z3207 u94 94) u110 110) u125 125) u128 128),(R Z5175 u112 112)⟩,⟨⟨Z932,(R (R (R Z7452 u64 64) u94 94) u128 128),Z932,Z932⟩,Z2472,Z3594,(R (R Z5328 u93 93) u102 102)⟩,⟨⟨Z1135,(R (R (R (R Z7765 u64 64) u94 94) u110 110) u128 128),Z1135,Z1135⟩,Z2709,Z3880,(R Z5506 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5857,(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1472 u13 13),(R u57 Z2955 57),Z4704⟩,⟨⟨(R u4 Z564 4),(R Z7093 u74 74),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u111 (R u103 Z2011 103) 111),Z3355,(R Z5196 u102 102)⟩,⟨⟨(R u4 Z980 4),(R (R Z7560 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2598,Z3692,(R Z5399 u112 112)⟩,⟨⟨Z1186,(R Z7838 u110 110),Z1186,Z1186⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),Z4176,(R (R Z5569 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u15 Z295 15),(R (R Z6709 u64 64) u128 128),(R u15 Z295 15),(R u15 Z295 15)⟩,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u57 Z3011 57),(R Z5079 u107 107)⟩,⟨⟨(R u15 Z765 15),(R (R Z7201 u64 64) u128 128),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u103 Z2066 103),Z3465,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R u68 Z1016 68),(R Z7639 u110 110),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2660,Z3778,(R (R (R Z5424 u91 91) u93 93) u112 112)⟩,⟨(R u96 Z1228 96),Z2806,(R Z4288 u112 112),(R (R Z5586 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5687 u102 102) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u121 Z1270 121),(R u53 Z2821 53),(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u4 Z335 4),(R (R Z6792 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1712,(R u121 Z3027 121),Z5086⟩,⟨⟨Z811,(R Z7217 u94 94),Z811,Z811⟩,(R (R u106 (R Z2183 u105 105) 106) u110 110),Z3489,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2668,Z3797,(R (R Z5429 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5800 u107 107) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1343,Z2898,(R Z4402 u93 93)⟩,⟨⟨(R u68 Z373 68),(R (R Z6916 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u4 Z1828 4),(R u57 (R u53 Z3110 53) 57),(R Z5112 u93 93)⟩,⟨⟨Z901,(R (R Z7282 u64 64) u128 128),Z901,Z901⟩,(R Z2266 u42 42),Z3577,Z5308⟩,⟨⟨Z1108,(R (R Z7726 u64 64) u128 128),Z1108,Z1108⟩,Z2695,Z3862,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5844 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,(R u96 Z1431 96),(R u121 Z2934 121),(R (R Z4620 u107 107) u127 127)⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z7023 u110 110),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,(R u53 Z1877 53),(R (R (R Z3234 u31 31) u47 47) u64 64),Z5181⟩,⟨⟨Z950,(R (R Z7482 u64 64) u128 128),Z950,Z950⟩,(R u57 (R u53 Z2512 53) 57),Z3613,(R Z5338 u93 93)⟩,⟨⟨Z1156,(R (R (R Z7790 u31 31) u64 64) u128 128),Z1156,Z1156⟩,Z2717,Z3885,(R (R Z5527 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5865 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1518,(R u121 Z2977 121),Z4715⟩,⟨⟨(R u68 Z589 68),(R (R Z7124 u74 74) u110 110),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u103 (R Z2026 u101 101) 103),Z3376,(R Z5207 u127 127)⟩,⟨⟨(R u4 Z989 4),Z7586,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2609,Z3729,Z5405⟩,⟨⟨(R Z1208 u32 32),(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u53 Z2758 53),(R Z4220 u107 107),(R Z5575 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5693 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1300,(R u117 (R u103 Z2844 103) 117),(R Z4353 u91 91)⟩,⟨⟨(R u4 Z345 4),Z6831,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u106 Z1752 106),(R Z3073 u64 64),(R (R Z5093 u91 91) u107 107)⟩,⟨⟨(R u65 Z845 65),Z7236,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R u106 (R (R Z2187 u74 74) u105 105) 106) u110 110),Z3498,(R (R Z5257 u102 102) u127 127)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7677 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2673,Z3823,(R (R Z5450 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5809 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1367 u31 31),(R Z2909 u128 128),(R (R Z4417 u93 93) u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z6958 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u4 Z1836 4),Z3178,(R Z5132 u102 102)⟩,⟨⟨Z911,(R (R Z7410 u64 64) u128 128),Z911,Z911⟩,(R (R Z2293 u107 107) u112 112),Z3582,(R (R Z5315 u91 91) u102 102)⟩,⟨⟨Z1121,(R (R (R Z7747 u64 64) u94 94) u128 128),Z1121,Z1121⟩,Z2700,Z3873,(R (R Z5498 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5848 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,Z1436,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4660 u112 112)⟩,⟨⟨(R u4 Z551 4),(R (R Z7036 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1935,Z3325,Z5187⟩,⟨⟨(R Z967 u91 91),(R (R Z7511 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3637,(R Z5358 u102 102)⟩,⟨⟨Z1169,(R (R (R Z7814 u64 64) u110 110) u128 128),Z1169,Z1169⟩,(R u53 Z2729 53),Z4124,(R (R (R Z5531 u93 93) u102 102) u127 127)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5871 u127 127),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u96 Z1637 96),(R u121 Z2981 121),(R Z4729 u127 127)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,Z2044,Z3413,(R Z5216 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2623,Z3756,Z5412⟩,⟨(R u96 Z1216 96),(R u53 Z2762 53),Z4248,(R Z5579 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5698 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1312,Z2869,(R Z4357 u91 91)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1779,Z3086,(R Z5100 u91 91)⟩,⟨⟨Z864,(R (R Z7247 u64 64) u128 128),Z864,Z864⟩,(R Z2212 u47 47),Z3547,(R Z5294 u112 112)⟩,⟨⟨Z1088,(R (R Z7688 u31 31) u94 94),Z1088,Z1088⟩,Z2678,Z3829,(R (R (R Z5474 u91 91) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5814 u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1398,(R u57 Z2917 57),(R Z4500 u102 102)⟩,⟨⟨(R Z464 u42 42),(R (R Z6981 u64 64) u128 128),(R Z464 u42 42),(R Z464 u42 42)⟩,(R u68 Z1853 68),(R Z3182 u64 64),(R Z5163 u107 107)⟩,⟨⟨Z917,(R (R Z7433 u64 64) u128 128),Z917,Z917⟩,Z2465,Z3589,(R Z5324 u91 91)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z7758 u64 64) u94 94) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2705,Z3877,(R Z5503 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5852 u112 112) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,(R Z1469 u31 31),(R u57 Z2950 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1947,Z3351,(R Z5192 u127 127)⟩,⟨⟨(R u4 Z973 4),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2581,Z3651,(R (R Z5362 u102 102) u127 127)⟩,⟨⟨Z1182,(R (R (R Z7829 u64 64) u110 110) u128 128),Z1182,Z1182⟩,(R u117 Z2741 117),(R Z4162 u112 112),(R (R Z5566 u93 93) u112 112)⟩⟩,⟨⟨⟨(R (R Z277 u69 69) u102 102),(R (R Z6490 u64 64) u128 128),(R (R Z277 u69 69) u102 102),(R (R Z277 u69 69) u102 102)⟩,(R u96 (R Z1653 u94 94) 96),(R u57 Z3002 57),Z5071⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),(R (R (R Z7166 u64 64) u74 74) u128 128),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,(R Z2052 u39 39),Z3420,(R Z5220 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2646,Z3763,(R Z5416 u127 127)⟩,⟨(R u96 Z1223 96),(R u117 Z2784 117),(R Z4268 u102 102),(R (R Z5583 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5705 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1337 u74 74) u94 94),(R Z2883 u64 64),(R (R Z4376 u93 93) u102 102)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1818,(R Z3101 u128 128),(R (R Z5108 u93 93) u112 112)⟩,⟨⟨Z888,(R (R (R Z7264 u31 31) u64 64) u128 128),Z888,Z888⟩,Z2252,Z3566,Z5299⟩,⟨⟨Z1098,(R Z7708 u110 110),Z1098,Z1098⟩,Z2690,Z3858,(R (R Z5488 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5840 u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,(R Z1417 u32 32),(R u57 Z2928 57),(R (R Z4596 u107 107) u112 112)⟩,⟨⟨(R u15 Z506 15),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u15 Z506 15),(R u15 Z506 15)⟩,(R u68 Z1860 68),(R (R (R (R Z3208 u94 94) u110 110) u125 125) u128 128),(R Z5176 u112 112)⟩,⟨⟨Z935,(R (R (R Z7460 u31 31) u64 64) u128 128),Z935,Z935⟩,(R (R Z2475 u47 47) u64 64),Z3595,(R (R Z5333 u93 93) u112 112)⟩,⟨⟨(R Z1151 u31 31),(R (R (R Z7768 u64 64) u94 94) u128 128),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2710,Z3881,(R (R Z5508 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5858,(R u68 Z171 68),(R u68 Z171 68)⟩,(R (R Z1473 u13 13) u31 31),(R u121 Z2973 121),(R Z4708 u127 127)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u111 (R u103 Z2012 103) 111),Z3357,(R Z5201 u112 112)⟩,⟨⟨(R u4 Z982 4),Z7567,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2599,Z3719,(R Z5400 u112 112)⟩,⟨⟨Z1189,(R (R (R Z7839 u64 64) u110 110) u128 128),Z1189,Z1189⟩,Z2753,Z4184,(R (R Z5570 u93 93) u112 112)⟩⟩,⟨⟨⟨(R Z304 u39 39),(R (R Z6730 u64 64) u128 128),(R Z304 u39 39),(R Z304 u39 39)⟩,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R u57 Z3012 57),(R Z5081 u112 112)⟩,⟨⟨(R u15 Z767 15),Z7204,(R u15 Z767 15),(R u15 Z767 15)⟩,(R (R Z2082 u102 102) u112 112),Z3467,(R Z5229 u93 93)⟩,⟨⟨Z1018,Z7641,Z1018,Z1018⟩,Z2661,Z3780,(R (R Z5425 u91 91) u93 93)⟩,⟨Z1231,(R u53 Z2807 53),Z4291,(R (R Z5676 u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5689 u102 102) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1282 u73 73) u91 91) u93 93),(R u117 Z2833 117),(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R u4 Z339 4),(R (R Z6805 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1734 u42 42),Z3052,(R Z5087 u127 127)⟩,⟨⟨(R u1 Z814 1),Z7221,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),Z3491,(R Z5252 u102 102)⟩,⟨⟨(R u53 Z1039 53),(R (R Z7666 u64 64) u128 128),(R u53 Z1039 53),(R u53 Z1039 53)⟩,Z2669,Z3799,(R (R (R Z5430 u91 91) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1349,Z2904,(R Z4404 u93 93)⟩,⟨⟨(R u68 Z377 68),Z6934,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u4 Z1831 4),(R u57 (R u53 Z3116 53) 57),(R Z5113 u93 93)⟩,⟨⟨Z903,(R (R Z7286 u64 64) u128 128),Z903,Z903⟩,(R Z2268 u42 42),Z3578,(R Z5309 u127 127)⟩,⟨⟨Z1114,(R (R Z7732 u64 64) u128 128),Z1114,Z1114⟩,Z2697,Z3864,(R Z5495 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5845 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u96 Z1432 96),(R u121 Z2936 121),(R Z4650 u112 112)⟩,⟨⟨(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107),(R (R Z7026 u64 64) u128 128),(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107),(R (R (R (R Z545 u73 73) u79 79) u91 91) u107 107)⟩,Z1925,(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z5182 u127 127)⟩,⟨⟨Z956,(R (R (R Z7485 u64 64) u110 110) u128 128),Z956,Z956⟩,(R u57 (R u53 Z2518 53) 57),Z3620,(R (R Z5339 u93 93) u127 127)⟩,⟨⟨Z1160,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),Z1160,Z1160⟩,Z2718,Z3886,(R (R Z5528 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z5866,(R u1 Z187 1),(R u1 Z187 1)⟩,(R (R Z1521 u14 14) u32 32),(R u121 (R u106 Z2978 106) 121),Z4716⟩,⟨⟨(R u68 Z590 68),(R Z7126 u74 74),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2030,Z3382,(R (R Z5208 u91 91) u93 93)⟩,⟨⟨(R u4 Z990 4),(R (R Z7587 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2610,Z3732,Z5406⟩,⟨(R u96 Z1210 96),(R u53 Z2759 53),(R Z4228 u112 112),(R (R Z5576 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5694 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1302,(R u117 Z2845 117),(R Z4354 u91 91)⟩,⟨⟨(R u4 Z346 4),Z6833,(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1761 u102 102),(R Z3074 u64 64),(R (R Z5095 u91 91) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z7237 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2193,Z3531,(R Z5281 u107 107)⟩,⟨⟨Z1076,(R (R Z7681 u64 64) u128 128),Z1076,Z1076⟩,Z2674,Z3826,(R (R Z5451 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5811 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1394,(R Z2910 u128 128),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u1 Z396 1),(R (R Z6970 u64 64) u128 128),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u4 Z1837 4),(R Z3179 u64 64),(R Z5136 u102 102)⟩,⟨⟨Z913,(R (R Z7422 u64 64) u128 128),Z913,Z913⟩,Z2362,Z3583,(R (R Z5320 u91 91) u112 112)⟩,⟨⟨(R Z1123 u94 94),(R (R Z7750 u94 94) u110 110),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2701,Z3874,(R Z5499 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5849 u112 112) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u96 Z1438 96),Z2946,(R Z4662 u112 112)⟩,⟨⟨(R u4 Z554 4),(R (R Z7044 u31 31) u74 74),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1937,Z3331,Z5188⟩,⟨⟨(R Z968 u91 91),(R Z7513 u31 31),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u121 (R u117 Z2551 117) 121),Z3641,(R Z5359 u102 102)⟩,⟨⟨Z1172,(R (R Z7817 u64 64) u128 128),Z1172,Z1172⟩,(R u53 Z2735 53),(R Z4142 u102 102),(R (R (R Z5552 u93 93) u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5872 u127 127),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u96 Z1638 96),(R u121 (R u106 Z2982 106) 121),(R Z4731 u127 127)⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R (R Z7144 u31 31) u64 64) u74 74) u128 128),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,Z2045,Z3415,(R Z5217 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R Z7619 u110 110),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2634,Z3758,Z5413⟩,⟨(R u96 Z1217 96),(R u117 Z2780 117),(R Z4252 u127 127),(R (R Z5580 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5700 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1313,Z2878,(R Z4359 u91 91)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1787 u39 39),Z3088,(R (R Z5101 u91 91) u127 127)⟩,⟨⟨Z882,(R (R Z7253 u94 94) u110 110),Z882,Z882⟩,(R Z2214 u47 47),Z3548,(R Z5295 u112 112)⟩,⟨⟨Z1090,(R (R (R Z7696 u64 64) u94 94) u128 128),Z1090,Z1090⟩,Z2680,Z3830,(R (R Z5476 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5816 u107 107) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1403,(R u57 Z2918 57),(R Z4505 u102 102)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z6988 u110 110),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,(R u68 Z1854 68),(R (R (R Z3205 u110 110) u125 125) u128 128),(R Z5172 u112 112)⟩,⟨⟨Z924,(R (R Z7443 u64 64) u128 128),Z924,Z924⟩,Z2467,Z3591,(R Z5325 u91 91)⟩,⟨⟨Z1129,(R (R Z7759 u94 94) u110 110),Z1129,Z1129⟩,Z2706,Z3878,(R Z5504 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5853,(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1470 u13 13) u31 31),(R u57 Z2951 57),Z4686⟩,⟨⟨(R u4 Z561 4),(R Z7084 u74 74),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u111 (R u103 Z2008 103) 111),Z3352,(R Z5193 u91 91)⟩,⟨⟨(R u4 Z976 4),Z7540,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2582,Z3675,(R Z5397 u112 112)⟩,⟨⟨Z1183,(R (R Z7832 u64 64) u128 128),Z1183,Z1183⟩,(R u117 Z2742 117),(R Z4164 u112 112),(R (R Z5567 u93 93) u112 112)⟩⟩,⟨⟨⟨Z281,(R (R Z6626 u64 64) u128 128),Z281,Z281⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R u57 Z3003 57),(R Z5073 u91 91)⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),(R (R (R (R Z7169 u64 64) u74 74) u110 110) u128 128),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,(R Z2055 u39 39),Z3422,(R (R Z5223 u93 93) u102 102)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7632 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2649,Z3775,(R Z5417 u127 127)⟩,⟨Z1224,(R u117 Z2786 117),(R Z4280 u107 107),(R Z5584 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5706 u102 102) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R Z1338 u74 74),Z2891,(R (R Z4388 u93 93) u107 107)⟩,⟨⟨(R u68 Z367 68),(R (R Z6883 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1822 4),Z3102,(R Z5109 u93 93)⟩,⟨⟨Z890,(R (R Z7271 u64 64) u128 128),Z890,Z890⟩,Z2259,Z3572,Z5301⟩,⟨⟨Z1101,(R (R Z7717 u64 64) u128 128),Z1101,Z1101⟩,Z2691,Z3859,(R (R Z5490 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5841 u112 112),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1418,(R u57 Z2929 57),(R Z4604 u107 107)⟩,⟨⟨(R u15 Z512 15),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u68 Z1862 68),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R Z5177 u112 112) u127 127)⟩,⟨⟨Z938,Z7468,Z938,Z938⟩,(R (R Z2477 u47 47) u64 64),Z3596,(R Z5335 u93 93)⟩,⟨⟨(R Z1153 u31 31),(R (R (R Z7775 u31 31) u64 64) u128 128),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2713,Z3882,(R (R (R Z5523 u93 93) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5862 u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1505,(R u121 Z2974 121),Z4710⟩,⟨⟨(R u68 Z577 68),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,(R u111 (R u103 Z2020 103) 111),Z3359,Z5204⟩,⟨⟨(R u4 Z984 4),Z7576,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2602,Z3722,(R Z5401 u112 112)⟩,⟨⟨Z1192,(R (R Z7842 u64 64) u128 128),Z1192,Z1192⟩,(R u53 Z2754 53),Z4192,(R (R (R Z5571 u93 93) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u103 Z317 103),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u103 Z317 103),(R u103 Z317 103)⟩,(R u1 Z1663 1),(R u57 Z3013 57),Z5082⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z7205 u94 94),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u57 Z2097 57),Z3470,(R Z5231 u93 93)⟩,⟨⟨Z1023,(R (R Z7642 u64 64) u128 128),Z1023,Z1023⟩,Z2665,Z3784,(R (R Z5426 u91 91) u93 93)⟩,⟨(R u57 Z1239 57),(R u53 Z2808 53),Z4303,(R (R Z5677 u102 102) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5690 u102 102) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1288,(R u117 (R u103 Z2835 103) 117),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u4 Z340 4),(R (R Z6817 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1736 u42 42),Z3061,(R (R Z5088 u91 91) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z7226 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u106 (R (R Z2185 u74 74) u105 105) 106) u110 110),Z3493,(R Z5254 u102 102)⟩,⟨⟨(R u53 Z1043 53),(R (R Z7672 u64 64) u128 128),(R u53 Z1043 53),(R u53 Z1043 53)⟩,Z2671,Z3803,(R (R (R Z5445 u91 91) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5805 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1363 u31 31),(R Z2906 u128 128),(R Z4412 u93 93)⟩,⟨⟨(R u68 Z378 68),Z6940,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u4 Z1833 4),(R u57 (R u53 Z3123 53) 57),(R (R Z5114 u93 93) u127 127)⟩,⟨⟨Z905,(R (R (R Z7289 u64 64) u110 110) u128 128),Z905,Z905⟩,(R u106 Z2282 106),Z3579,Z5310⟩,⟨⟨Z1115,(R (R (R Z7737 u31 31) u94 94) u110 110),Z1115,Z1115⟩,Z2698,Z3866,(R Z5496 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5846 u112 112) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u96 Z1433 96),(R u121 Z2938 121),(R Z4652 u112 112)⟩,⟨⟨Z546,(R (R Z7030 u64 64) u128 128),Z546,Z546⟩,Z1926,(R (R Z3237 u31 31) u47 47),Z5183⟩,⟨⟨(R Z964 u91 91),(R (R Z7488 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3633,(R (R Z5354 u102 102) u107 107)⟩,⟨⟨Z1162,(R (R (R Z7796 u31 31) u64 64) u128 128),Z1162,Z1162⟩,(R u53 Z2721 53),(R Z3914 u91 91),(R (R Z5529 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z188 1),Z5869,(R u1 Z188 1),(R u1 Z188 1)⟩,(R (R Z1526 u14 14) u32 32),(R u121 Z2979 121),(R Z4720 u127 127)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2041,Z3385,(R (R Z5213 u91 91) u107 107)⟩,⟨⟨(R u68 Z999 68),(R (R Z7593 u94 94) u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2611,Z3743,Z5408⟩,⟨Z1212,(R u53 Z2760 53),Z4236,(R Z5577 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5696 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1305,(R u117 (R u103 Z2848 103) 117),(R Z4355 u91 91)⟩,⟨⟨(R u4 Z347 4),(R Z6835 u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1765,(R Z3075 u64 64),(R Z5096 u91 91)⟩,⟨⟨(R u65 Z851 65),(R Z7238 u94 94),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2198,Z3540,(R Z5283 u107 107)⟩,⟨⟨Z1081,(R (R (R Z7684 u64 64) u110 110) u128 128),Z1081,Z1081⟩,Z2675,Z3827,(R (R Z5452 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5812 u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1396,(R Z2911 u128 128),(R (R Z4480 u102 102) u107 107)⟩,⟨⟨(R Z461 u14 14),Z6976,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u4 Z1838 4),(R Z3180 u64 64),(R (R Z5137 u102 102) u127 127)⟩,⟨⟨Z914,Z7428,Z914,Z914⟩,(R (R (R Z2370 u14 14) u42 42) u45 45),Z3585,(R Z5321 u91 91)⟩,⟨⟨(R Z1124 u94 94),(R (R (R Z7753 u64 64) u94 94) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2703,Z3875,(R Z5500 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5850 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,(R u96 Z1439 96),(R u57 Z2947 57),(R Z4664 u112 112)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1939,Z3337,Z5190⟩,⟨⟨(R Z969 u91 91),(R (R Z7522 u31 31) u94 94),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2560,Z3642,(R Z5360 u102 102)⟩,⟨⟨Z1173,(R Z7819 u110 110),Z1173,Z1173⟩,(R u53 Z2736 53),(R Z4144 u102 102),(R (R Z5555 u93 93) u107 107)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z6098 u64 64) u128 128),(R Z254 u14 14),(R Z254 u14 14)⟩,(R u96 Z1640 96),(R u57 Z3000 57),(R Z4732 u127 127)⟩,⟨⟨(R u15 Z710 15),(R (R (R Z7157 u64 64) u74 74) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2046,Z3417,(R Z5218 u91 91)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7622 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2635,Z3759,(R Z5414 u127 127)⟩,⟨(R u96 Z1219 96),(R u117 Z2781 117),(R Z4259 u93 93),(R Z5581 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5702 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1316,(R Z2880 u64 64),(R Z4363 u91 91)⟩,⟨⟨(R u68 Z361 68),(R (R Z6862 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1788 u39 39),Z3098,(R (R Z5103 u93 93) u102 102)⟩,⟨⟨Z885,(R (R (R Z7256 u64 64) u94 94) u128 128),Z885,Z885⟩,Z2242,Z3550,(R Z5296 u112 112)⟩,⟨⟨Z1093,(R (R (R Z7704 u31 31) u64 64) u128 128),Z1093,Z1093⟩,Z2683,Z3837,(R (R Z5477 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5838 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1404,(R u57 Z2921 57),(R Z4507 u102 102)⟩,⟨⟨(R u15 Z499 15),(R (R Z6991 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,(R u68 Z1857 68),(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z5174 u112 112)⟩,⟨⟨Z930,(R (R Z7449 u94 94) u110 110),Z930,Z930⟩,Z2469,Z3593,(R (R Z5326 u91 91) u127 127)⟩,⟨⟨Z1130,(R (R (R Z7762 u64 64) u94 94) u128 128),Z1130,Z1130⟩,Z2707,Z3879,(R (R Z5505 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5855,(R u68 Z169 68),(R u68 Z169 68)⟩,(R (R Z1471 u13 13) u31 31),(R u57 Z2953 57),Z4688⟩,⟨⟨(R u4 Z563 4),(R (R Z7086 u31 31) u74 74),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u103 Z2009 103),Z3353,(R Z5194 u93 93)⟩,⟨⟨(R u4 Z978 4),(R (R Z7556 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2585,Z3691,(R Z5398 u112 112)⟩,⟨⟨Z1185,(R (R Z7836 u64 64) u128 128),Z1185,Z1185⟩,(R u117 Z2745 117),Z4172,(R (R Z5568 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R (R Z6669 u64 64) u128 128),(R u15 Z289 15),(R u15 Z289 15)⟩,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R u57 Z3010 57),(R Z5076 u102 102)⟩,⟨⟨Z758,(R (R (R Z7172 u64 64) u74 74) u128 128),Z758,Z758⟩,(R u103 Z2062 103),Z3424,(R (R Z5226 u93 93) u107 107)⟩,⟨⟨(R u68 Z1015 68),Z7637,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2659,Z3776,(R (R (R Z5419 u91 91) u93 93) u102 102)⟩,⟨(R u96 Z1226 96),(R u117 Z2788 117),(R Z4285 u112 112),(R (R Z5585 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5707 u102 102) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R (R Z1339 u74 74) u94 94),Z2892,(R (R Z4393 u93 93) u112 112)⟩,⟨⟨(R u68 Z371 68),(R (R Z6892 u31 31) u74 74),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u4 Z1825 4),(R Z3103 u128 128),(R Z5110 u93 93)⟩,⟨⟨Z897,(R (R Z7277 u64 64) u128 128),Z897,Z897⟩,Z2261,Z3574,Z5303⟩,⟨⟨Z1103,(R Z7719 u110 110),Z1103,Z1103⟩,Z2693,Z3860,(R (R Z5491 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5842 u112 112) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,(R Z1419 u32 32),(R u121 Z2930 121),(R Z4608 u107 107)⟩,⟨⟨Z517,(R (R Z7015 u64 64) u128 128),Z517,Z517⟩,(R u68 Z1863 68),(R (R Z3232 u47 47) u64 64),Z5179⟩,⟨⟨Z942,(R (R Z7473 u64 64) u128 128),Z942,Z942⟩,(R (R Z2478 u47 47) u64 64),Z3601,(R Z5336 u93 93)⟩,⟨⟨(R Z1154 u31 31),(R (R (R Z7781 u31 31) u64 64) u128 128),(R Z1154 u31 31),(R Z1154 u31 31)⟩,Z2714,Z3883,(R (R (R Z5525 u93 93) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5863,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1507,(R u121 (R u106 Z2975 106) 121),Z4712⟩,⟨⟨(R u68 Z580 68),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u111 (R u103 Z2021 103) 111),Z3373,Z5205⟩,⟨⟨(R u4 Z986 4),(R (R Z7577 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2607,Z3726,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R Z1203 u32 32),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u53 Z2755 53),(R Z4200 u93 93),(R Z5572 u93 93)⟩⟩,⟨⟨⟨(R (R Z328 u69 69) u79 79),Z6751,(R (R Z328 u69 69) u79 79),(R (R Z328 u69 69) u79 79)⟩,(R u65 Z1689 65),(R u57 Z3014 57),Z5084⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z7214 u64 64) u128 128),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,(R u57 Z2099 57),Z3471,(R Z5232 u93 93)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7648 u94 94) u110 110),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2666,Z3787,(R (R Z5427 u91 91) u93 93)⟩,⟨(R u57 Z1242 57),(R u53 Z2817 53),Z4308,(R (R Z5678 u102 102) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17237 ok17237)
